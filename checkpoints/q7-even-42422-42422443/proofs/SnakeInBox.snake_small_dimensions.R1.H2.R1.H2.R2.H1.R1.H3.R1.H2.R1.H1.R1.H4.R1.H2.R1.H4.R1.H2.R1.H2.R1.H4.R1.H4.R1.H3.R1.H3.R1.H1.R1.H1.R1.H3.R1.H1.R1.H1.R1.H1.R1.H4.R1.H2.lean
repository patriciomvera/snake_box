import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s35268 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 846777896021721124) (lf 90117)) (node (lf 12013854883) (lf 10603937820) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 7822347324439237607470) (lf 13624729795) (lf 13624729795)) (node (lf 135255904026790) (lf 138546787582064) (lf 135255904026790) (lf 135255904026790))) (node (node (lf 1384601) (lf 3473779) (lf 140750643232836) (lf 1384601)) (node (lf 11611234467) (lf 1135024762163740700) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 963869282344288308) (lf 13758980235) (lf 13758980235)) (node (lf 62129856913457) (lf 7674638245168773726220) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456911) (lf 10604118023) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 954875281792467020) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151171) (lf 139654889193596) (lf 5839151171) (lf 5839151171)) (node (lf 2072827) (lf 5903633724897170210836) (lf 2072827) (lf 2072827))) (node (node (lf 10268893333) (lf 954865384510095418) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 139649520484396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12691900403601361141784) (lf 112158240014412) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293463) (lf 140747555454998) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 3375445) (lf 140748629196838) (lf 1204359)) (node (lf 125905692598437) (lf 12080021532) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 963865985822670894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893027) (lf 140749300326448) (lf 893027) (lf 893027))) (node (node (lf 11476885643) (lf 3441021) (lf 8560181070686570725444) (lf 11476885643)) (node (lf 11068532857727317475340) (lf 783720903766032428) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980237) (lf 125356808634426) (lf 13758980237) (lf 13758980237)) (node (lf 811059) (lf 7969876222341210996748) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 1135001673023848492) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409704) (lf 1026937273877037140) (lf 97318457409704) (lf 97318457409704)) (node (lf 12544308434414017740820) (lf 7896161328929044070458) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902529118) (lf 846764700808249364) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10404224881745549475850) (lf 954876379626373198) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 105016045559963) (lf 927836088755142700) (lf 105016045559963) (lf 105016045559963)) (node (lf 2072781) (lf 9298122896727891165262) (lf 2072781) (lf 2072781)) (node (lf 3195173) (lf 936852086921494554) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1351813) (lf 3473755) (lf 1153025970023153712) (lf 1351813)) (node (lf 1384489) (lf 918836583665713180) (lf 1384489) (lf 1384489)) (node (lf 14430101703) (lf 112162266251316) (lf 14430101703) (lf 14430101703)) (node (lf 1663147) (lf 6124985642184786214924) (lf 1663147) (lf 1663147))) (node (node (lf 112711552868493) (lf 95666437472284) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 12080889908) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929465414) (lf 13825163342) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121131061) (lf 6125039686479826386958) (lf 8121131061) (lf 8121131061))) (node (node (lf 83418980840614172431630340) (lf 954862082686615559) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 125354929750116) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1135009369000984634) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 8560117993903508357140) (lf 3260675) (lf 3260675))) (node (node (lf 88521357615255) (lf 116556286296071) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916332548268) (lf 1135001672419770412) (lf 103916332548268) (lf 103916332548268)) (node (lf 14564335777) (lf 116555749474388) (lf 14564335777) (lf 14564335777)) (node (lf 3506477) (lf 7674638256163890004000) (lf 3506477) (lf 3506477)))) (node (node (node (lf 598033) (lf 3260777) (lf 936852088934760504) (lf 598033)) (node (lf 12416524453) (lf 954876376337989660) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 918833286070501428) (lf 15638012103) (lf 15638012103)) (node (lf 16980484269) (lf 693631314737446924) (lf 16980484269) (lf 16980484269))) (node (node (lf 6420178585566483398790) (lf 125353251864604) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155307) (lf 15302115428) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843434573) (lf 138552827412566) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800663) (lf 846777894545326094) (lf 8523800663) (lf 8523800663))) (node (node (lf 118208171532435) (lf 1089626) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025317) (lf 9297942734051098345516) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 9371873843126332932172) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326221) (lf 7305604289999667413014) (lf 3326221) (lf 3326221))) (node (node (lf 2214830105) (lf 8053800965) (lf 2214830105) (lf 2214830105)) (node (lf 139650796044446) (lf 138550143057966) (lf 139650796044446) (lf 139650796044446)) (node (lf 134705812644005) (lf 1144031961552732246) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473723) (lf 140750106132512) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548871) (lf 3375437) (lf 1153025969217847332) (lf 548871)) (node (lf 55528894308389) (lf 918828887084204060) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 927837188266770478) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 828743701940862996) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3375481) (lf 114361826525264) (lf 1006739467)) (node (lf 12550791339) (lf 8053800988) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 98963563429940) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992432) (lf 7674674273965792755724) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940557) (lf 138549069389948) (lf 14026940557) (lf 14026940557)) (node (lf 62125695688749) (lf 1135019266887614540) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916739) (lf 8412634134196832010298) (lf 14295916739) (lf 14295916739)) (node (lf 1711436586065756268) (lf 6125012668180596998164) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805780629) (lf 102263507845178) (lf 10805780629) (lf 10805780629)) (node (lf 101716906541208) (lf 837764096207568940) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564368585) (lf 1144026463994839116) (lf 14564368585) (lf 14564368585)) (node (lf 3244315) (lf 6789122479731647971354) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3490133) (lf 7969822198936891752496) (lf 1597579)) (node (lf 8412490009117514285188) (lf 1144013269854748700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 95665028546606) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 140754334187576) (lf 909387) (lf 909387))) (node (node (lf 42333143932939) (lf 3359103) (lf 1153035867104346182) (lf 42333143932939)) (node (lf 95119232770189) (lf 918828892587393068) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432077) (lf 139650460008506) (lf 14027432077) (lf 14027432077)) (node (lf 2007251) (lf 1153040261258608652) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 927837189676056622) (lf 12013723795) (lf 12013723795)) (node (lf 97318323159184) (lf 1144030864188883028) (lf 97318323159184) (lf 97318323159184)) (node (lf 14295916741) (lf 954865383637680186) (lf 14295916741) (lf 14295916741)) (node (lf 115457101795695841518534718) (lf 720657310548230164) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 837756402512576650) (lf 1026933973664432206) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276699) (lf 954857685043019820) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 113257751461966) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326245) (lf 140750106083354) (lf 3326245) (lf 3326245)))) (node (node (node (lf 319495) (lf 3211615) (lf 1153029268558086192) (lf 319495)) (node (lf 7046766631) (lf 102260621656092) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 12080332852) (lf 5436416071) (lf 5436416071)) (node (lf 7584194637) (lf 7231790286609372577804) (lf 7584194637) (lf 7584194637))) (node (node (lf 918828891447050372) (lf 1089564) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 963869286907691060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858300559) (lf 138552290541646) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852564565) (lf 7674566188674247294990) (lf 7852564565) (lf 7852564565))) (node (node (lf 117110136316053) (lf 98964972961844) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716797751741530148) (lf 138549069316216) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 48934106488855) (lf 9371972912422530613306) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 972880883537870868) (lf 3547567) (lf 3547567))) (node (node (lf 105014166282391) (lf 117656670388310) (lf 105014166282391) (lf 105014166282391)) (node (lf 138551150149804) (lf 98967723868206) (lf 138551150149804) (lf 138551150149804)) (node (lf 827491) (lf 1026937270790029396) (lf 827491) (lf 827491)) (node (lf 3162419) (lf 1153018272367902752) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760605869320014184452) (lf 3539307) (lf 140750106329144) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 1135020364117164060) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 7822347327737772490804) (lf 14564335817) (lf 14564335817)) (node (lf 7584211023) (lf 6789122472035066576908) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973581) (lf 1294469) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155279) (lf 17046945918) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226540220488) (lf 983130) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 66528440295513) (lf 1153022669206519822) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 963857191877664902) (lf 1089648) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 6936804533563976614036) (lf 810742498443296812) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 954875279242330188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260687) (lf 7305658333195195957270) (lf 3260687) (lf 3260687))) (node (node (lf 10805829777) (lf 139646433181703) (lf 10805829777) (lf 10805829777)) (node (lf 4228259873) (lf 7822257252446690033710) (lf 4228259873) (lf 4228259873)) (node (lf 1099008067021611204) (lf 1144031961552912470) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3375425) (lf 8560172043696106668064) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286739) (lf 3539277) (lf 846773498109362214) (lf 286739)) (node (lf 88255274414891845003001860) (lf 94565516541980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042054213) (lf 954858784554647598) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 140754333990944) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812062219) (lf 3473785) (lf 17181409374) (lf 1812062219)) (node (lf 1417261) (lf 125352379449372) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386436) (lf 9371972909123995729972) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974965) (lf 972880883000999948) (lf 974965) (lf 974965))) (node (node (lf 7674638256168252850316) (lf 783720902088310828) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3288703017) (lf 113260301598798) (lf 3288703017) (lf 3288703017)) (node (lf 963886882651390098) (lf 9371864826031473524794) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1711436586065756268) (lf 7674539170375017906196) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563942553) (lf 963882479369502796) (lf 14563942553) (lf 14563942553)) (node (lf 32439015923739) (lf 7822338316140471222316) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 954876378217087054) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522845) (lf 720660609083113498) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 855787295105073200) (lf 7158066364012550996100)) (node (lf 1368103) (lf 14227767324) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 1026916380605972526) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 614443) (lf 17181925470) (lf 614443) (lf 614443))) (node (node (lf 42334217707533) (lf 3473791) (lf 972891875030270032) (lf 42334217707533)) (node (lf 130304007577765) (lf 94568603926572) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 13690945612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056403) (lf 7674512145478718750734) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 95666437832750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 1135024764445753430) (lf 3959840787) (lf 3959840787)) (node (lf 14564368533) (lf 8412679170193105797178) (lf 14564368533) (lf 14564368533)) (node (lf 1153061709118619838) (lf 1153011674492731412) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 102264984453258) (lf 1135020364721520718) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150620029082) (lf 963864884297777196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1576329145188270158) (lf 9371972923417646891086) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3309863) (lf 140747823890458) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3342687) (lf 8560226095687728234544) (lf 1368199)) (node (lf 3825606697) (lf 1144016568389681180) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 139650057355316) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 1153002877862707212) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961593089371192508422) (lf 112155286536197) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 26941189316623) (lf 98966650683444) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813078204559) (lf 14227996756) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549845) (lf 6494001589552452780046) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087049461892) (lf 12482723847) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740197) (lf 95669054717996) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 1144016568390189114) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 7674701299961603538964) (lf 3227913) (lf 3227913))) (node (node (lf 105014032031887) (lf 117655797940229) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341871) (lf 112161863598126) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971941) (lf 1135023662652325972) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375413) (lf 1153022670414479392) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646727) (lf 3441009) (lf 1153035866164822072) (lf 1646727)) (node (lf 3959791659) (lf 116555749425180) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 927840487338524724) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 720652912501719052) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731789) (lf 116558836432901) (lf 2214731789) (lf 2214731789)) (node (lf 105015105904783) (lf 963872585442574394) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396716465226405969936) (lf 15301804132) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13872496543863466164312) (lf 1153025967741452302) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825410071) (lf 983047) (lf 3825410071) (lf 3825410071)) (node (lf 9002857884217955877012) (lf 113261241024556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882133) (lf 9298122895628379537484) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227925) (lf 891816090379272214) (lf 3227925) (lf 3227925))) (node (node (lf 2885984291) (lf 1144039658604183652) (lf 2885984291) (lf 2885984291)) (node (lf 175926021586976) (lf 9297996778346138517550) (lf 175926021586976) (lf 175926021586976)) (node (lf 1099008066820014244) (lf 125352379449434) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424579) (lf 1153035864554209312) (lf 3424579) (lf 3424579))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 8560118003799113007142) (lf 1138821)) (node (lf 99517413499043) (lf 11677319196) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681115941660810297348) (lf 9371900848231422787630) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757233557544) (lf 103365904982064) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11476770955) (lf 3219847) (lf 1153035866567475262) (lf 11476770955)) (node (lf 59926403915789) (lf 139646433361948) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124496039062568972) (lf 113262180548666) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974947) (lf 7674701295563557027852) (lf 974947) (lf 974947))) (node (node (lf 3422724115) (lf 94566926204972) (lf 3422724115) (lf 3422724115)) (node (lf 91882494582086001678942224) (lf 1135020366399242318) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972254741) (lf 927843785336537146) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549821) (lf 6051252713483388846100) (lf 16980549821) (lf 16980549821))) (node (node (lf 50029725442067) (lf 1026932874152804428) (lf 50029725442067) (lf 50029725442067)) (node (lf 11585104749883086422042) (lf 9371864818334892130348) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696388194831515674) (lf 963883575995449422) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277089) (lf 1153018271965249562) (lf 3277089) (lf 3277089)))) (node (node (node (lf 303109) (lf 3342681) (lf 972880885416919088) (lf 303109)) (node (lf 96218610196643) (lf 917532) (lf 96218610196643) (lf 96218610196643)) (node (lf 14430052551) (lf 1144009971320356910) (lf 14430052551) (lf 14430052551)) (node (lf 1941675) (lf 7674485122781442850828) (lf 1941675) (lf 1941675))) (node (node (lf 81000834017446539126980612) (lf 8926216199) (lf 140751984640088) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 11678236718) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 138552156323916) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007157) (lf 675618015739559950) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 1135002772535476270) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 10604183642) (lf 12148170899) (lf 12148170899)) (node (lf 14295802005) (lf 9371909862027747311674) (lf 14295802005) (lf 14295802005)) (node (lf 17249059068) (lf 7674638249566820237332) (lf 17249059068) (lf 17249059068))) (node (node (lf 18143888187405) (lf 1026937272199315540) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399665325) (lf 94565516918828) (lf 103916399665325) (lf 103916399665325)) (node (lf 2105553) (lf 8412679184486756958292) (lf 2105553) (lf 2105553)) (node (lf 3375405) (lf 6789149504627947126816) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598023) (lf 3424613) (lf 140749300285488) (lf 598023)) (node (lf 11879653543) (lf 112157702848540) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 837768494790950964) (lf 7047159881) (lf 7047159881)) (node (lf 16980484325) (lf 6789095450437302304780) (lf 16980484325) (lf 16980484325))) (node (node (lf 113811198713999) (lf 117653515763717) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943850287122169894) (lf 13825720398) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074416656526) (lf 14362034262) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16443416757) (lf 846773496498749454) (lf 16443416757) (lf 16443416757))) (node (node (lf 10256777027746147745798) (lf 14228168788) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 99517816152213) (lf 7895990184446622285868) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 8412643151291691417676) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178765) (lf 1153035863748902932) (lf 3178765) (lf 3178765))) (node (node (lf 855771900802187406) (lf 125353251864666) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 140200551866527) (lf 11677679662) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076771388835266596) (lf 1026938369496268886) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309881) (lf 936852087324147744) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646725) (lf 3539313) (lf 882809993186279486) (lf 1646725)) (node (lf 3959775267) (lf 117653784674332) (lf 3959775267) (lf 3959775267)) (node (lf 6107553867) (lf 8412670159695316156468) (lf 6107553867) (lf 6107553867)) (node (lf 17114718415) (lf 846767998806310924) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436088337) (lf 117658348478550) (lf 5436088337) (lf 5436088337)) (node (lf 7010555477762724118670) (lf 102265185566778) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 941365585509941392) (lf 16912449648) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1024123) (lf 972855591146553358) (lf 1024123) (lf 1024123))) (node (node (lf 5972893717) (lf 17046683655) (lf 5972893717) (lf 5972893717)) (node (lf 8120639541) (lf 125355869110316) (lf 8120639541) (lf 8120639541)) (node (lf 12691760790363645214744) (lf 1144026463994593356) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162391) (lf 1153025968278323222) (lf 3162391) (lf 3162391))) (node (node (lf 87650737709102135901454371) (lf 139646433427463) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 97322144410151951708749891) (lf 918829987535618094) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16577798311) (lf 139646433427546) (lf 16577798311) (lf 16577798311)) (node (lf 3260741) (lf 7674593222366639472676) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 1153022670682914852) (lf 548869)) (node (lf 12013887651) (lf 139648580960284) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 7896134300734210031662) (lf 14161600707) (lf 14161600707)) (node (lf 130857454583974) (lf 139646433427568) (lf 130857454583974) (lf 130857454583974))) (node (node (lf 1646745) (lf 3506547) (lf 972886383780364358) (lf 1646745)) (node (lf 12550774955) (lf 1144031961552699420) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 963869283820683316) (lf 13893198019) (lf 13893198019)) (node (lf 62129856716849) (lf 1153018271025725452) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940559) (lf 10604306544) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959233624260750) (lf 112160789971020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107586627) (lf 7822338323837052616762) (lf 6107586627) (lf 6107586627)) (node (lf 2089211) (lf 6789077440436839301140) (lf 2089211) (lf 2089211))) (node (node (lf 10805780631) (lf 1026922978548154426) (lf 10805780631) (lf 10805780631)) (node (lf 101716906541208) (lf 7527109346167288709164) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384981) (lf 1135019264605814860) (lf 14564384981) (lf 14564384981)) (node (lf 3326231) (lf 1153049058022850582) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3391829) (lf 846777896827027504) (lf 1597575)) (node (lf 125906229469349) (lf 954862082686615580) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 9298122879135705120814) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 893003) (lf 140754334122032) (lf 893003) (lf 893003))) (node (node (lf 13624369291) (lf 3473789) (lf 1153040265016705092) (lf 13624369291)) (node (lf 97318390292645) (lf 810742501530304556) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432133) (lf 12483166266) (lf 14027432133) (lf 14027432133)) (node (lf 679987) (lf 8560172032700990390284) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 11678031918) (lf 12013707411) (lf 12013707411)) (node (lf 797232803100295312) (lf 116558836662356) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564368595) (lf 954865381624414266) (lf 14564368595) (lf 14564368595)) (node (lf 14093884496544902529086) (lf 7231844334202947633172) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10404368996933625331722) (lf 963883579015348302) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 103916399648939) (lf 927836089292013612) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980287693) (lf 9371909873022863589454) (lf 16980287693) (lf 16980287693)) (node (lf 3227941) (lf 972880883940524058) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1613957) (lf 3490139) (lf 7674728336952530599984) (lf 1613957)) (node (lf 2751782949) (lf 927843783054671900) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 113261777895476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1126030764565676202) (lf 6493920523659648335884) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 774698310208405636) (lf 95666571690012) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 918833290633904180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364581849158054887438) (lf 125358150811726) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389566565) (lf 6493974567954688507918) (lf 8389566565) (lf 8389566565))) (node (node (lf 83418980840616371656237060) (lf 1026919680013271092) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638579237) (lf 1144039660281905252) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232775721031) (lf 1144016568389943354) (lf 52232775721031) (lf 52232775721031)) (node (lf 3416479) (lf 1153022669609173012) (lf 3416479) (lf 3416479))) (node (node (lf 88521357615247) (lf 1135023663256404052) (lf 88521357615247) (lf 88521357615247)) (node (lf 1135011022429913260) (lf 1144008871808729132) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 17248755873) (lf 116556286345300) (lf 17248755873) (lf 17248755873)) (node (lf 3522861) (lf 7969786161343779700768) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335897) (lf 3359083) (lf 972880885953790008) (lf 335897)) (node (lf 15637749925) (lf 963883575726948380) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 8412634130898297126964) (lf 14027399365) (lf 14027399365)) (node (lf 15906480301) (lf 1153006176397639692) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600770206283894702214) (lf 8926396444) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524510351) (lf 1294448) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434513) (lf 139652339056726) (lf 62127843434513) (lf 62127843434513)) (node (lf 2089207) (lf 7010591488410552565774) (lf 2089207) (lf 2089207))) (node (node (lf 711652314142883974) (lf 737287) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 134702591025301) (lf 9371729710346070769708) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068102) (lf 7896161338824648720460) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3162383) (lf 1153006177068728342) (lf 3162383) (lf 3162383))) (node (node (lf 2214830097) (lf 8926462042) (lf 2214830097) (lf 2214830097)) (node (lf 1144019321196232862) (lf 139649654702126) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108474179749) (lf 9371972927815693402198) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506491) (lf 7674701306558673305632) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3440973) (lf 1153035864822644772) (lf 155659)) (node (lf 55528894341157) (lf 954857684640038940) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734143692867) (lf 9298086850338686091310) (lf 46734143692867) (lf 46734143692867)) (node (lf 66528037642341) (lf 103364025933844) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812045835) (lf 3408249) (lf 140751448539216) (lf 1812045835)) (node (lf 11745452171) (lf 138546787336220) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921925) (lf 98964100300852) (lf 44535388921925) (lf 44535388921925)) (node (lf 111225344864161882050265136) (lf 1153022669072302092) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 11879587985) (lf 138549069406332) (lf 11879587985) (lf 11879587985)) (node (lf 62125695688745) (lf 1144026466142371916) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916691) (lf 918836586081779770) (lf 14295916691) (lf 14295916691)) (node (lf 1711436586065756268) (lf 6493947549655459119124) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416393365) (lf 102262634921991) (lf 12416393365) (lf 12416393365)) (node (lf 12416516248) (lf 837764096744439852) (lf 12416516248) (lf 12416516248)) (node (lf 14564368537) (lf 7896161339924160348238) (lf 14564368537) (lf 14564368537)) (node (lf 3277083) (lf 846764701210902554) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3539285) (lf 828759094768107568) (lf 1335443)) (node (lf 8412526037914533249156) (lf 12482723868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 47834057990211) (lf 95665565417518) (lf 47834057990211) (lf 47834057990211)) (node (lf 909355) (lf 17181925564) (lf 909355) (lf 909355))) (node (node (lf 42334217674763) (lf 3383707) (lf 972886377472131142) (lf 42334217674763)) (node (lf 103915460059277) (lf 927836091842150444) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 113263388508236) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007219) (lf 140746884366348) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 954858787440328750) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 117658348109910) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 9298113878533520130106) (lf 14295916693) (lf 14295916693)) (node (lf 141304358953151) (lf 1153009475469443092) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 86871821664394) (lf 113258624057422) (lf 86871821664394) (lf 86871821664394)) (node (lf 105015911211163) (lf 954857686519414828) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 1135020364117262414) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 1153025968546758682) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3244383) (lf 891809489551409200) (lf 581639)) (node (lf 3288670245) (lf 102262098051100) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 12080513076) (lf 5973286983) (lf 5973286983)) (node (lf 7584194605) (lf 7674512144379207122956) (lf 7584194605) (lf 7584194605))) (node (node (lf 918828891648401540) (lf 229383) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1433647) (lf 98966650437684) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 139651802185806) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852564533) (lf 1153009475066789902) (lf 7852564533) (lf 7852564533))) (node (node (lf 810731505810817156) (lf 98964099989511) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11363716797751741530132) (lf 139648580960376) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 52232641372183) (lf 1135009369001164858) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 103364025892884) (lf 3383707) (lf 3383707))) (node (node (lf 105014166282383) (lf 1026938371710943318) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 810743597954924590) (lf 1564735) (lf 1564735)) (node (lf 811075) (lf 1026937271326900308) (lf 811075) (lf 811075)) (node (lf 3227955) (lf 846777895753285664) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1187975) (lf 3285391) (lf 1153025970560024632) (lf 1187975)) (node (lf 8560118009301034123428) (lf 1144027563506122780) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638077641) (lf 7896134304032744914996) (lf 15638077641) (lf 15638077641)) (node (lf 7584210991) (lf 846764700271378444) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731791) (lf 1294471) (lf 2214731791) (lf 2214731791)) (node (lf 131404458762415) (lf 918836589168787514) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396576851988690042896) (lf 16912449626) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 66528440295481) (lf 972880883135217678) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1253401) (lf 1106032) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 9371756731943835041836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270018969750) (lf 9371900864724097204300) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3326223) (lf 846773497035620374) (lf 3326223) (lf 3326223))) (node (node (lf 88521290481808) (lf 125353251962980) (lf 88521290481808) (lf 88521290481808)) (node (lf 3825606689) (lf 7896044228741662457902) (lf 3825606689) (lf 3825606689)) (node (lf 1099008067021611172) (lf 1135024762164019286) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3408193) (lf 1153029267484344352) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548883) (lf 3457359) (lf 8560081975002093977638) (lf 548883)) (node (lf 88255274414894044227608580) (lf 94566053412892) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55531042086981) (lf 954858786031042606) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738601) (lf 936838889090973732) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2885902347) (lf 3506553) (lf 140753059151976) (lf 2885902347)) (node (lf 26941055131685) (lf 1144039658134208540) (lf 26941055131685) (lf 26941055131685)) (node (lf 12248998395249496195084) (lf 1144013269855240244) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 958563) (lf 103363489021964) (lf 958563) (lf 958563))) (node (node (lf 1204243) (lf 810742499852582956) (lf 1204243) (lf 1204243)) (node (lf 7583703085) (lf 1026933975342153806) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 7822347331036307374138) (lf 1744981) (lf 1744981)) (node (lf 17249050869) (lf 7969687075554907602964) (lf 17249050869) (lf 17249050869))) (node (node (lf 14564139161) (lf 112156226453509) (lf 14564139161) (lf 14564139161)) (node (lf 11585104751532957909034) (lf 7896125292435443646508) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844703002698) (lf 954876378753957966) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178785) (lf 1153009475872096282) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1089541) (lf 3227993) (lf 882808892869345328) (lf 1089541)) (node (lf 10846892702916925472774) (lf 14362001436) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12027664488512367419398) (lf 9298185929530488422446) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 109412288176133264657432618) (lf 5903597691702104670220) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 42334217805837) (lf 3506559) (lf 1153040265822011472) (lf 42334217805837)) (node (lf 103915728511117) (lf 94568604106796) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 125358016593996) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 1153002877996924942) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 95665028186117) (lf 1220629) (lf 1220629)) (node (lf 11289668610479358230546) (lf 1144031963700510806) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 134704738771141) (lf 963872582355566650) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153061709118554302) (lf 846767999343181844) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 18143888236565) (lf 1135020364117164039) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150619963546) (lf 963864885774172204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777873) (lf 1144027563506401358) (lf 1777873) (lf 1777873)) (node (lf 3326247) (lf 1153049058291286042) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 3514795) (lf 1153035865627951152) (lf 1630343)) (node (lf 7046832169) (lf 927853678659469340) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 7527109350565335220276) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 846759202713157644) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593105863934074886) (lf 112155286536199) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 34637904994319) (lf 1144013272002838580) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532684431) (lf 14228062292) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549813) (lf 846767998940528654) (lf 16980549813) (lf 16980549813))) (node (node (lf 954862087250813060) (lf 13691297868) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973740181) (lf 7527055302971760164908) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511405016791359471638) (lf 7822347340931912024140) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260681) (lf 1153025968144105492) (lf 3260681) (lf 3260681))) (node (node (lf 105014031999119) (lf 117656670634070) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705583) (lf 113261375242286) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 1144030862041284692) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 855787294031331360) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187973) (lf 3457393) (lf 1153040264211398712) (lf 1187973)) (node (lf 3154468899) (lf 116556286296092) (lf 3154468899) (lf 3154468899)) (node (lf 5302231115) (lf 9371873829932193398836) (lf 5302231115) (lf 5302231115)) (node (lf 2089199) (lf 1153009474932572172) (lf 2089199) (lf 2089199))) (node (node (lf 3288473613) (lf 116558836834388) (lf 3288473613) (lf 3288473613)) (node (lf 131404458746023) (lf 102265185321018) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448525) (lf 138553766936676) (lf 14027448525) (lf 14027448525)) (node (lf 13872496543863466164280) (lf 1153029266276384782) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5972893719) (lf 16912523388) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424645268) (lf 116559775957036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426865737) (lf 9371909871923351961676) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277077) (lf 972880883672088598) (lf 3277077) (lf 3277077))) (node (node (lf 3422855203) (lf 1144039658738401380) (lf 3422855203) (lf 3422855203)) (node (lf 175925618933792) (lf 9371783754641110941742) (lf 175925618933792) (lf 175925618933792)) (node (lf 16040927431) (lf 1144039658134208602) (lf 16040927431) (lf 16040927431)) (node (lf 3178821) (lf 1153040262600785952) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 140750106181670) (lf 1204357)) (node (lf 125905692565667) (lf 954858784151683100) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115943860034904068) (lf 963865983809404974) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638241449) (lf 103365905178672) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624254603) (lf 3375485) (lf 1153040264614051902) (lf 13624254603)) (node (lf 11068532859376786292772) (lf 138546787581980) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12249124497688531337228) (lf 116560715481146) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974931) (lf 855760901323079692) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 1026915281966759980) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526761) (lf 1144027565653999694) (lf 97318524526761) (lf 97318524526761)) (node (lf 64327403610133) (lf 927843785873408058) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980484285) (lf 6125039689778361270292) (lf 16980484285) (lf 16980484285))) (node (node (lf 32437539397643) (lf 112159112429644) (lf 32437539397643) (lf 32437539397643)) (node (lf 94905178124557991190806554) (lf 7822347323339725979692) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825607806998102042) (lf 8412679181188222074958) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326241) (lf 846777895350632474) (lf 3326241) (lf 3326241)))) (node (node (node (lf 565253) (lf 3359067) (lf 103365904941104) (lf 565253)) (node (lf 11342766243) (lf 983068) (lf 11342766243) (lf 11342766243)) (node (lf 118211393151171) (lf 1135002771931463726) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958091) (lf 639588119208902668) (lf 1958091) (lf 1958091))) (node (node (lf 81000834017453136398098436) (lf 8926461959) (lf 140753058463838) (lf 81000834017453136398098436)) (node (lf 130303739076749) (lf 963865988372807726) (lf 130303739076749) (lf 130303739076749)) (node (lf 61029271347279) (lf 139651667968076) (lf 61029271347279) (lf 61029271347279)) (node (lf 8389599349) (lf 1153003977508569102) (lf 8389599349) (lf 8389599349))) (node (node (lf 46732801187861) (lf 12080685108) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 138549069316186) (lf 12550824099) (lf 12550824099)) (node (lf 16443416725) (lf 1026922976333479994) (lf 16443416725) (lf 16443416725)) (node (lf 3162371) (lf 1153018271562596372) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305635348) (lf 1026937269984591879) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 139100906021045) (lf 94566053789740) (lf 139100906021045) (lf 139100906021045)) (node (lf 1712289) (lf 963886876006727764) (lf 1712289) (lf 1712289)) (node (lf 3391789) (lf 846768000148488224) (lf 3391789) (lf 3391789)))) (node (node (node (lf 335877) (lf 3457381) (lf 1153049059767681072) (lf 335877)) (node (lf 12416524455) (lf 112158239719452) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 9371783757939645825076) (lf 13490512069) (lf 13490512069)) (node (lf 15906676941) (lf 846761401736445964) (lf 15906676941) (lf 15906676941))) (node (node (lf 113810124955787) (lf 117656670355484) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957880799342247591950) (lf 14228373588) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071971074416623758) (lf 125358687682646) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023543) (lf 7674638246268285353998) (lf 2023543) (lf 2023543))) (node (node (lf 87421443301523) (lf 14362001413) (lf 87421443301523) (lf 87421443301523)) (node (lf 103916265447589) (lf 783720899202629676) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 927853680941187148) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195149) (lf 1153040261795479572) (lf 3195149) (lf 3195149))) (node (node (lf 855771900802154638) (lf 8926396506) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 140200551768223) (lf 125356003328046) (lf 140200551768223) (lf 140200551768223)) (node (lf 130307766132933) (lf 117655261102166) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359035) (lf 972880884343177248) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253521) (lf 3359091) (lf 140750240579646) (lf 1253521)) (node (lf 3959775243) (lf 1026938369496236060) (lf 3959775243) (lf 3959775243)) (node (lf 6107521091) (lf 954862084565925940) (lf 6107521091) (lf 6107521091)) (node (lf 17114718383) (lf 6789194529629104635916) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 10604306522) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 1135009371282964538) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 17046683760) (lf 5839167571) (lf 5839167571)) (node (lf 1040507) (lf 1153040261392826382) (lf 1040507) (lf 1040507))) (node (node (lf 3825475609) (lf 918836583665713157) (lf 3825475609) (lf 3825475609)) (node (lf 66524279119913) (lf 11543642156) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900403601495457816) (lf 1026932872743518284) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3211543) (lf 891795195900248086) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 1294364) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 918829989012013102) (lf 13356277955) (lf 13356277955)) (node (lf 15637995687) (lf 1144052852273938522) (lf 15637995687) (lf 15637995687)) (node (lf 3342661) (lf 846773497975144484) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 140750106165284) (lf 90119)) (node (lf 801734203301724323) (lf 11543085084) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 14161633475) (lf 927837186790375470) (lf 14161633475) (lf 14161633475)) (node (lf 135255501095078) (lf 792710506875322380) (lf 135255501095078) (lf 135255501095078))) (node (node (lf 1646761) (lf 3539315) (lf 108864268386374) (lf 1646761)) (node (lf 11611234443) (lf 125351037190172) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 963869284357554228) (lf 13893197963) (lf 13893197963)) (node (lf 62129454063665) (lf 846777894411108364) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715085) (lf 10604290168) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 112160790151244) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 7896125300132025040954) (lf 6107586579) (lf 6107586579)) (node (lf 2056379) (lf 846759203250028564) (lf 2056379) (lf 2056379))) (node (node (lf 12416393367) (lf 102263507779642) (lf 12416393367) (lf 12416393367)) (node (lf 12416614568) (lf 7822257251347178405932) (lf 12416614568) (lf 12416614568)) (node (lf 14564384969) (lf 1144026463994773580) (lf 14564384969) (lf 14564384969)) (node (lf 3162395) (lf 6125039693076896153626) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3424597) (lf 7231952435987167510576) (lf 1204363)) (node (lf 125906229502117) (lf 98962086723612) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 9371909855430677545006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 892971) (lf 972878681226281016) (lf 892971) (lf 892971))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 140750642462788) (lf 7453250302387237781643)) (node (lf 103915728511147) (lf 11544018988) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724033677) (lf 12483231802) (lf 114912724033677) (lf 114912724033677)) (node (lf 111830139851395718072385586) (lf 1153029266142167052) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161191059) (lf 837765192095219719) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409680) (lf 116558836727892) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307530437) (lf 8412670162993851039802) (lf 119311307530437) (lf 119311307530437)) (node (lf 14093884496544902398014) (lf 7674566191972782178324) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 102815008776339) (lf 113255738097669) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399648923) (lf 9371873825534146887724) (lf 103916399648923) (lf 103916399648923)) (node (lf 16913170636) (lf 1026933971449757774) (lf 16913170636) (lf 16913170636)) (node (lf 3260709) (lf 103364428546074) (lf 3260709) (lf 3260709)))) (node (node (node (lf 122887) (lf 3539291) (lf 7969876242132420296752) (lf 122887)) (node (lf 3288670247) (lf 954865381221548060) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 116560312827956) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 6789068428839538032652) (lf 7584194661) (lf 7584194661))) (node (node (lf 918813498284261508) (lf 98959536390151) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486540) (lf 927840489888661556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465358) (lf 13825343566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566549) (lf 6789122473134578204686) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516071190675) (lf 1026919677798285319) (lf 99516071190675) (lf 99516071190675)) (node (lf 29140480991253) (lf 138549069316208) (lf 29140480991253) (lf 29140480991253)) (node (lf 65427317923927) (lf 1026922977138868282) (lf 65427317923927) (lf 65427317923927)) (node (lf 3449251) (lf 855787293226024980) (lf 3449251) (lf 3449251))) (node (node (lf 105014166282395) (lf 1144030862511161428) (lf 105014166282395) (lf 105014166282395)) (node (lf 138551150198964) (lf 1135001672419835948) (lf 138551150198964) (lf 138551150198964)) (node (lf 17248690337) (lf 1135023662652145748) (lf 17248690337) (lf 17248690337)) (node (lf 3457327) (lf 792721501656055840) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598041) (lf 3391851) (lf 103366441812024) (lf 598041)) (node (lf 12416589993) (lf 113255738097692) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 918833288083767348) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 6125039685380314759180) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 8926461980) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155303) (lf 1294456) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418185) (lf 15301640282) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114783959) (lf 7674674275065304383502) (lf 17114783959) (lf 17114783959))) (node (node (lf 7895918115861830975622) (lf 15301910628) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 7600869300864496861228) (lf 103915996881045) (lf 103915996881045)) (node (lf 972895731106496662) (lf 954875277229064268) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211535) (lf 6789122477532624715798) (lf 3211535) (lf 3211535))) (node (node (lf 1297054836503805968) (lf 8053800967) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 4228325425) (lf 7527109347266800336942) (lf 4228325425) (lf 4228325425)) (node (lf 130307497435301) (lf 117655798153302) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522875) (lf 1153025968949411872) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 1153049058962374692) (lf 286731)) (node (lf 88253503491431971867082756) (lf 963864884028997660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 46734412161093) (lf 9371873826633658515502) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454227529) (lf 140754333892628) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2885787659) (lf 3424633) (lf 118759873036376) (lf 2885787659)) (node (lf 12550758563) (lf 139646433181724) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921869) (lf 1144013269855060020) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488510795824) (lf 855787292689154060) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027071633) (lf 139648581017726) (lf 14027071633) (lf 14027071633)) (node (lf 7583703087) (lf 954876381304094798) (lf 7583703087) (lf 7583703087)) (node (lf 14430134467) (lf 918836586618650682) (lf 14430134467) (lf 14430134467)) (node (lf 208915598884980) (lf 6789095454835348815892) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14563877013) (lf 1135009369605242938) (lf 14563877013) (lf 14563877013)) (node (lf 101716906541208) (lf 9371783753541599313964) (lf 101716906541208) (lf 101716906541208)) (node (lf 977398781112287384) (lf 954876376740692046) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3375389) (lf 7674566195271317061658) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3424599) (lf 8560118009296671146032) (lf 1597587)) (node (lf 8412526040113556504708) (lf 13690830876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 1144009971320176686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 140751447810128) (lf 811083) (lf 811083))) (node (node (lf 24740957921293) (lf 3408255) (lf 140750776680518) (lf 24740957921293)) (node (lf 103915728511141) (lf 954857689606422572) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758931085) (lf 116561923440716) (lf 13758931085) (lf 13758931085)) (node (lf 2023635) (lf 1153049057351761932) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 963865986695086126) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 117658348290134) (lf 3959857203) (lf 3959857203)) (node (lf 14564368581) (lf 9371900854828492554298) (lf 14564368581) (lf 14564368581)) (node (lf 141304358887615) (lf 846766899831537684) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102265185853586) (lf 113258624122958) (lf 102265185853586) (lf 102265185853586)) (node (lf 102816351084699) (lf 954857687056285740) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364418639) (lf 1144027563506221134) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227943) (lf 1153035864151556122) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171591) (lf 3277151) (lf 1153030368069730352) (lf 1171591)) (node (lf 3825541157) (lf 102262634922012) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 12080578612) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 7969660049559096819724) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 1105948) (lf 1171471) (lf 1171471)) (node (lf 26941189349391) (lf 1026919681690992692) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858267791) (lf 14227816532) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852433461) (lf 7674584203072756809742) (lf 7852433461) (lf 7852433461))) (node (node (lf 954846693886673028) (lf 1135006071070359604) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11363716796102272647188) (lf 1144052854421438588) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 65427317907479) (lf 1144016568390123578) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178761) (lf 1044938477575929876) (lf 3178761) (lf 3178761))) (node (node (lf 87421577519247) (lf 117656670568534) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341807) (lf 9371756733043346669614) (lf 4228341807) (lf 4228341807)) (node (lf 811043) (lf 9371972926716181774420) (lf 811043) (lf 811043)) (node (lf 3277107) (lf 7969822190140798730272) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1253511) (lf 3375473) (lf 1153029269094957112) (lf 1253511)) (node (lf 1400875) (lf 116554273030172) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 927840485325258804) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 7674566187574735667212) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473615) (lf 112160790339660) (lf 3288473615) (lf 3288473615)) (node (lf 131403519221903) (lf 927843788423544890) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716465226540220432) (lf 17046683738) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 66528440164409) (lf 140750105985038) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1677910037) (lf 983045) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424759956) (lf 102266124582956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 963882476483821644) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178773) (lf 1153018271696814102) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 125352379449351) (lf 1335331) (lf 1335331)) (node (lf 175926021652528) (lf 837765194242801710) (lf 175926021652528) (lf 175926021652528)) (node (lf 1062977070777794724) (lf 1144031961552978006) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3522881) (lf 1153030366995988512) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548899) (lf 3490127) (lf 1153018272770555942) (lf 548899)) (node (lf 95119098552483) (lf 1135001672419213340) (lf 95119098552483) (lf 95119098552483)) (node (lf 97926090784102505085681668) (lf 954858786567913518) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642313) (lf 936838890701586468) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 3539321) (lf 882809986878046270) (lf 9597722763)) (node (lf 24741897609229) (lf 8053981212) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827885064449117683724) (lf 1144013269855305780) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 958547) (lf 1044938477039058956) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 11543814188) (lf 1543675923) (lf 1543675923)) (node (lf 7583703081) (lf 113260301779022) (lf 7583703081) (lf 7583703081)) (node (lf 48933972369477) (lf 7896134307331279798330) (lf 48933972369477) (lf 48933972369477)) (node (lf 17249050861) (lf 693635712783958036) (lf 17249050861) (lf 17249050861))) (node (node (lf 1269787) (lf 112159112249420) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 918828888023990316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844703002650) (lf 9298113889528636407886) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211553) (lf 1153011674895384602) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106501) (lf 3277145) (lf 891816092124102704) (lf 106501)) (node (lf 1324080283297005574) (lf 737308) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 118211393167559) (lf 9371972905825460846638) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958125) (lf 6493893502061884063756) (lf 1958125) (lf 1958125))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 140751447769168) (lf 80999653353768227677749252)) (node (lf 130304812916909) (lf 94568604172332) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535523139599) (lf 13691125836) (lf 44535523139599) (lf 44535523139599)) (node (lf 1728691) (lf 6124994650483552600078) (lf 1728691) (lf 1728691))) (node (node (lf 46731190509587) (lf 95666438012974) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550840499) (lf 125354929586266) (lf 12550840499) (lf 12550840499)) (node (lf 134704738771093) (lf 963872582892437562) (lf 134704738771093) (lf 134704738771093)) (node (lf 1148555360443678910) (lf 6789194534027151147028) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 18143888236557) (lf 1144027563506122757) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224218816401005428890) (lf 963864886311043116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2105561) (lf 1144027563506466894) (lf 2105561) (lf 2105561)) (node (lf 3162411) (lf 846766900636844064) (lf 3162411) (lf 3162411)))) (node (node (node (lf 204807) (lf 3375461) (lf 972874282844225584) (lf 204807)) (node (lf 7046897705) (lf 963882476215304220) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 7822257255745224917044) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 6125012663782550487052) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961593105863866925062) (lf 116553869918213) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34637770743823) (lf 12483543098) (lf 34637770743823) (lf 34637770743823)) (node (lf 1071971074416656582) (lf 138552693194836) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16443547861) (lf 1153012773601722382) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237015) (lf 13825515598) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 7600842279266732589100) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748167) (lf 7896134317226884448332) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293449) (lf 8560172037099036901396) (lf 3293449) (lf 3293449))) (node (node (lf 720663361889681550) (lf 117655797940231) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 105015911243935) (lf 116559910174766) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280644) (lf 1135023662652391508) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473717) (lf 882808891795603488) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253509) (lf 3482023) (lf 140749837156408) (lf 1253509)) (node (lf 3959808043) (lf 1135023662652096540) (lf 3959808043) (lf 3959808043)) (node (lf 5167996995) (lf 7896161325630509187124) (lf 5167996995) (lf 5167996995)) (node (lf 1958095) (lf 7231862344203410636812) (lf 1958095) (lf 1958095))) (node (node (lf 5435957261) (lf 116558836432903) (lf 5435957261) (lf 5435957261)) (node (lf 131403384938639) (lf 1026922980225876026) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448521) (lf 139653278580836) (lf 14027448521) (lf 14027448521)) (node (lf 13872496543863466033208) (lf 1153030365788028942) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214797333) (lf 17046683653) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 117659287601196) (lf 1515577) (lf 1515577)) (node (lf 66526426865689) (lf 112157702963276) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293461) (lf 103364160110614) (lf 3293461) (lf 3293461))) (node (node (lf 3422871587) (lf 138547391594608) (lf 3422871587) (lf 3422871587)) (node (lf 1597507) (lf 7822338317239982850094) (lf 1597507) (lf 1597507)) (node (lf 16040927399) (lf 138546787516506) (lf 16040927399) (lf 16040927399)) (node (lf 3195205) (lf 140748226543648) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 1153025969352065062) (lf 1335429)) (node (lf 125906229436579) (lf 963865983540641820) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 8412679163596036030510) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108407095464) (lf 138001327194160) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10403045515) (lf 3391869) (lf 140750239809598) (lf 10403045515)) (node (lf 90673421184014633310388236) (lf 139646433427484) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724082829) (lf 117660227125306) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 1153025967607234572) (lf 974899) (lf 974899))) (node (node (lf 3422773267) (lf 94566926385196) (lf 3422773267) (lf 3422773267)) (node (lf 97318524526737) (lf 963886879093735508) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544308436063486623812) (lf 9298086856935755857978) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9445872513900345131196) (lf 6493974571253223391252) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 50029725442059) (lf 112159112495180) (lf 50029725442059) (lf 50029725442059)) (node (lf 105016045559987) (lf 7896134299634698403884) (lf 105016045559987) (lf 105016045559987)) (node (lf 1745101) (lf 963883577471844430) (lf 1745101) (lf 1745101)) (node (lf 3457315) (lf 1153022670011826202) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1155205) (lf 3391835) (lf 1044938479454978096) (lf 1155205)) (node (lf 11745419427) (lf 16912449564) (lf 11745419427) (lf 11745419427)) (node (lf 13893165251) (lf 1144009971320422446) (lf 13893165251) (lf 13893165251)) (node (lf 1958059) (lf 1152999579327774732) (lf 1958059) (lf 1958059))) (node (node (lf 95117487743115) (lf 10603429895) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812884109) (lf 95668115554350) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232238784527) (lf 116562057658446) (lf 52232238784527) (lf 52232238784527)) (node (lf 8121131109) (lf 846761401870663694) (lf 8121131109) (lf 8121131109))) (node (node (lf 83417800140907063963435012) (lf 837768495663366196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 139648580960346) (lf 12550824083) (lf 12550824083)) (node (lf 134704470204565) (lf 102262098313274) (lf 134704470204565) (lf 134704470204565)) (node (lf 3195139) (lf 846777894947979284) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635340) (lf 116557158940756) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 139100906021037) (lf 1144008871808548908) (lf 139100906021037) (lf 139100906021037)) (node (lf 2105505) (lf 963886876543598676) (lf 2105505) (lf 2105505)) (node (lf 3440941) (lf 6789194540624220913696) (lf 3440941) (lf 3440941)))) (node (node (node (lf 204817) (lf 3506533) (lf 855787295641944120) (lf 204817)) (node (lf 15637749927) (lf 1135019264605519900) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 7600977391653600460852) (lf 14027399367) (lf 14027399367)) (node (lf 15906676909) (lf 7674539165976971395084) (lf 15906676909) (lf 15906676909))) (node (node (lf 113811198697611) (lf 117653515763719) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957943850287122169870) (lf 14362591318) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071970524325265550) (lf 14362214486) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523817079) (lf 792711606051405838) (lf 8523817079) (lf 8523817079))) (node (node (lf 118207768879251) (lf 14362386518) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447573) (lf 783720900679024684) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 927853681478058060) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244301) (lf 140747421237268) (lf 3244301) (lf 3244301))) (node (node (lf 855771350710796430) (lf 7516930055) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015844126878) (lf 11677859886) (lf 105015844126878) (lf 105015844126878)) (node (lf 130307766132901) (lf 117655797973078) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391803) (lf 103364831199264) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384593) (lf 3391859) (lf 972885284268736580) (lf 1384593)) (node (lf 90067113590792198824411146) (lf 117655261069340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893214411) (lf 954862085102796852) (lf 13893214411) (lf 13893214411)) (node (lf 16040714415) (lf 846773496364531724) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 10604118021) (lf 9731956877) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 1144016570537721914) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107603027) (lf 16912449656) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 140747018584078) (lf 1007707) (lf 1007707))) (node (node (lf 5972959257) (lf 918836583665713159) (lf 5972959257) (lf 5972959257)) (node (lf 8120639529) (lf 11543707692) (lf 8120639529) (lf 8120639529)) (node (lf 103972048106303450790821912) (lf 1026932873280389196) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3227927) (lf 936831192174034966) (lf 3227927) (lf 3227927))) (node (node (lf 11476967587) (lf 112160789856284) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 9298077843139431333934) (lf 13624713411) (lf 13624713411)) (node (lf 16577519783) (lf 1144039658134306916) (lf 16577519783) (lf 16577519783)) (node (lf 3162439) (lf 7674638258362913259556) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 7674701308757696561188) (lf 155655)) (node (lf 1351717) (lf 837764092583575580) (lf 1351717) (lf 1351717)) (node (lf 945866985711370435) (lf 8412643134799017001006) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 135255903748262) (lf 140754333843470) (lf 135255903748262) (lf 135255903748262))) (node (node (lf 7379454317793767374980) (lf 3252619) (lf 140750777450566) (lf 7379454317793767374980)) (node (lf 11745452195) (lf 7516930076) (lf 11745452195) (lf 11745452195)) (node (lf 927853687049044106) (lf 9371909858729212428340) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13577312605488510992464) (lf 7231952416195958210572) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456909) (lf 10604306552) (lf 11879456909) (lf 11879456909)) (node (lf 3288719405) (lf 112160790216780) (lf 3288719405) (lf 3288719405)) (node (lf 14430150867) (lf 918836584605384762) (lf 14430150867) (lf 14430150867)) (node (lf 2072701) (lf 7305586274501646270484) (lf 2072701) (lf 2072701))) (node (node (lf 14563877015) (lf 102262634921989) (lf 14563877015) (lf 14563877015)) (node (lf 12416614552) (lf 837764094731173932) (lf 12416614552) (lf 12416614552)) (node (lf 14564384921) (lf 1135019264605880396) (lf 14564384921) (lf 14564384921)) (node (lf 3195163) (lf 6493974574551758274586) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3473749) (lf 7674674293757002055728) (lf 1335435)) (node (lf 6641602578041397330052) (lf 1026919677798285340) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172896167501956) (lf 1026916379263713326) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 909411) (lf 972878682836893752) (lf 909411) (lf 909411))) (node (node (lf 1155085) (lf 3539325) (lf 1153049061109858372) (lf 1155085)) (node (lf 97318390292621) (lf 837764099294576684) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906513101) (lf 138550948364346) (lf 15906513101) (lf 15906513101)) (node (lf 2023669) (lf 1153035863212032012) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 918829990421299246) (lf 10403111059) (lf 10403111059)) (node (lf 97318457376912) (lf 1135023664934125652) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311307530389) (lf 954865383100809274) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544365527102) (lf 7969714097152671875092) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 102815008776331) (lf 113255738097671) (lf 102815008776331) (lf 102815008776331)) (node (lf 103916399583387) (lf 7896161321232462676012) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909938767) (lf 113257214591054) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309861) (lf 1044938477978583066) (lf 3309861) (lf 3309861)))) (node (node (node (lf 188423) (lf 3162463) (lf 8560172052492199690288) (lf 188423)) (node (lf 3825541159) (lf 963872580610506780) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 117659824472116) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 846758103201513484) (lf 8389533805) (lf 8389533805))) (node (node (lf 7527046280383705464964) (lf 229381) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 954862087652933684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858300615) (lf 13825409102) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389566517) (lf 846764700405596174) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283283) (lf 98964972896308) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638464533) (lf 139648580960368) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775720983) (lf 1026922977675739194) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 936852086518841364) (lf 3514795) (lf 3514795))) (node (node (lf 88521357582479) (lf 1144030862645379156) (lf 88521357582479) (lf 88521357582479)) (node (lf 138551150198956) (lf 1144008871808794668) (lf 138551150198956) (lf 138551150198956)) (node (lf 140751985574048) (lf 1144030862041104468) (lf 140751985574048) (lf 140751985574048)) (node (lf 3309873) (lf 8560081971703559094304) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598057) (lf 3457387) (lf 1044938479991849016) (lf 598057)) (node (lf 15637815465) (lf 113257214492700) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 9371864822732938641460) (lf 15638012101) (lf 15638012101)) (node (lf 8523751535) (lf 6493974566855176880140) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187857) (lf 139646432673799) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 16912728188) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843418129) (lf 917594) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023639) (lf 8560117990604973473806) (lf 2023639) (lf 2023639))) (node (node (lf 963853893275631750) (lf 15301640199) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 134702322458773) (lf 810742496966901804) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068054) (lf 954875278705459276) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3244303) (lf 7305631311597431685142) (lf 3244303) (lf 3244303))) (node (node (lf 10805829785) (lf 138547391594586) (lf 10805829785) (lf 10805829785)) (node (lf 4228325409) (lf 7600896323561772761134) (lf 4228325409) (lf 4228325409)) (node (lf 134705543946405) (lf 1135024762163953750) (lf 134705543946405) (lf 134705543946405)) (node (lf 3350935) (lf 7674728328156437577760) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 6789194543922755797030) (lf 548875)) (node (lf 88255274378863047984037892) (lf 94564040146972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530505183301) (lf 7896161322331974303790) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227497) (lf 140754333941786) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5033271307) (lf 3449251) (lf 140751985410136) (lf 5033271307)) (node (lf 12550758539) (lf 125351842578460) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 1026919679140855860) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312604388730732592) (lf 936852085981970444) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14027202705) (lf 139648581034110) (lf 14027202705) (lf 14027202705)) (node (lf 62125695688721) (lf 963883580558852174) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134419) (lf 9298077849736501100602) (lf 14430134419) (lf 14430134419)) (node (lf 208915598884972) (lf 846761402273316884) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12416458905) (lf 927853682350473292) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 7600977387255553949740) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 8412670173988967317582) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490077) (lf 7969714100451206758426) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3178841) (lf 1153022671488221232) (lf 1597603)) (node (lf 8412526040113757855876) (lf 13825064988) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027628456416746422278) (lf 1026916380069101614) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 811051) (lf 140754334384208) (lf 811051) (lf 811051))) (node (node (lf 42333143965709) (lf 3441023) (lf 1153049061244076102) (lf 42333143965709)) (node (lf 97318390243469) (lf 963864888861179948) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480269) (lf 117661435084876) (lf 15906480269) (lf 15906480269)) (node (lf 2023603) (lf 846758103335731214) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 963865986829303854) (lf 14161240211) (lf 14161240211)) (node (lf 3959840803) (lf 117658348355670) (lf 3959840803) (lf 3959840803)) (node (lf 16443449557) (lf 963872580879171642) (lf 16443449557) (lf 16443449557)) (node (lf 1153061709118619886) (lf 7231862348601457147924) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 102265185853578) (lf 113257751363591) (lf 102265185853578) (lf 102265185853578)) (node (lf 9224227824150620029098) (lf 9371900847131911159852) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1576312102422495310) (lf 1026933972255146062) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3260711) (lf 1153040262198132762) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3318163) (lf 936845485825196080) (lf 1237127)) (node (lf 7046766629) (lf 1135009369000722460) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 138550545711156) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 666609716973174796) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961448974183116652550) (lf 102263507337244) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34637904994343) (lf 98966650617908) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967695) (lf 125358553464916) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980549861) (lf 1153011674090078222) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822230218758660702340) (lf 12483338298) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447603) (lf 6641611587432091074604) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151174) (lf 1135009369001230394) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 140750106034196) (lf 3211529) (lf 3211529))) (node (node (lf 105014032031895) (lf 117656804786262) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341883) (lf 102266258800686) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 116556286525524) (lf 1876069) (lf 1876069)) (node (lf 3309875) (lf 8560118000500578123808) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1384583) (lf 3408241) (lf 1153030368606601272) (lf 1384583)) (node (lf 3154485291) (lf 1026937269984591900) (lf 3154485291) (lf 3154485291)) (node (lf 8560262142083443769540) (lf 927840486801653812) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735087) (lf 7969714092754625363980) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 113260301967438) (lf 5435957263) (lf 5435957263)) (node (lf 105015105904807) (lf 954865386187817018) (lf 105015105904807) (lf 105015105904807)) (node (lf 12396716465226540187664) (lf 15301738596) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 66527500640313) (lf 7231979438893234110478) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214797335) (lf 1089656) (lf 2214797335) (lf 2214797335)) (node (lf 9002839869819446395028) (lf 112161729380396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 963882478497087564) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 1153022669743390742) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 1135032459349426276) (lf 2617548835) (lf 2617548835)) (node (lf 175926021652512) (lf 837765195719196718) (lf 175926021652512) (lf 175926021652512)) (node (lf 1099005867796758692) (lf 125351842578522) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3547567) (lf 8560226086891635212320) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 846777896155938854) (lf 77978150488493595035746308)) (node (lf 99517145063587) (lf 1144008871808172060) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926681079912863791333380) (lf 9298113871936450363438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642281) (lf 936839988602601510) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3187075) (lf 1153029269497610302) (lf 10403029131)) (node (lf 26941055082509) (lf 138546787516444) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386380) (lf 112162668904506) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958515) (lf 140750105968652) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 954857684640038919) (lf 1812111379) (lf 1812111379)) (node (lf 7583703057) (lf 113260301844558) (lf 7583703057) (lf 7583703057)) (node (lf 48933972369429) (lf 927843783860142138) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249050813) (lf 1153006176934510612) (lf 17249050813) (lf 17249050813))) (node (node (lf 32437539397651) (lf 112156226453511) (lf 32437539397651) (lf 32437539397651)) (node (lf 11585104751532957843482) (lf 918828889500385324) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696389844702937114) (lf 9371900865823608832078) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244321) (lf 846773497304055834) (lf 3244321) (lf 3244321)))) (node (node (node (lf 172037) (lf 3293529) (lf 936852088397889584) (lf 172037)) (node (lf 1324083581899038726) (lf 15301640220) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 13893181639) (lf 1135002771931398190) (lf 13893181639) (lf 13893181639)) (node (lf 1941707) (lf 7010402336126691033100) (lf 1941707) (lf 1941707))) (node (node (lf 81000833945388945089052676) (lf 98964972404743) (lf 1153049061915164752) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 1144008873956327468) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232238784583) (lf 13691191372) (lf 52232238784583) (lf 52232238784583)) (node (lf 1126035163149123762) (lf 846759202847375374) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 46732801122323) (lf 95666438078510) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170915) (lf 10604118106) (lf 12148170915) (lf 12148170915)) (node (lf 16443416773) (lf 9298122885732774887482) (lf 16443416773) (lf 16443416773)) (node (lf 17249067261) (lf 846773496901402644) (lf 17249067261) (lf 17249067261))) (node (node (lf 15944730714125) (lf 1144027563506122759) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 9371909854331165917228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777825) (lf 963886874530332756) (lf 1777825) (lf 1777825)) (node (lf 3244331) (lf 1153011675298037792) (lf 3244331) (lf 3244331)))) (node (node (node (lf 335879) (lf 3391845) (lf 1153040263674527792) (lf 335879)) (node (lf 11342766245) (lf 112156226453532) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 837768492777685044) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 6493947545257412608012) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124972175) (lf 116553869918215) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637770711055) (lf 13691502668) (lf 34637770711055) (lf 34637770711055)) (node (lf 936862535504150670) (lf 139652204838996) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16443547829) (lf 6789194530728616263694) (lf 16443547829) (lf 16443547829))) (node (node (lf 1252013892092182534) (lf 13825531982) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103915996995733) (lf 7822203208151649861676) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748119) (lf 927853679464792140) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326217) (lf 1153029266679037972) (lf 3326217) (lf 3326217))) (node (node (lf 855771900802187414) (lf 1135024762163740679) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 140200551866543) (lf 117659421818926) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 1144030862041350228) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 891816091050360864) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384581) (lf 3506545) (lf 1153049060304551992) (lf 1384581)) (node (lf 3154468875) (lf 1144030862041055260) (lf 3154468875) (lf 3154468875)) (node (lf 6107537483) (lf 954862083089530932) (lf 6107537483) (lf 6107537483)) (node (lf 1958063) (lf 1153011673955860492) (lf 1958063) (lf 1958063))) (node (node (lf 3288604689) (lf 116558836850772) (lf 3288604689) (lf 3288604689)) (node (lf 131404458745999) (lf 102265185501242) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448465) (lf 983152) (lf 14027448465) (lf 14027448465)) (node (lf 13872496542763149099064) (lf 1153035863346249742) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3825410069) (lf 17046741118) (lf 3825410069) (lf 3825410069)) (node (lf 3825639465) (lf 11543461932) (lf 3825639465) (lf 3825639465)) (node (lf 12691900403601495457864) (lf 112158239834188) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3326229) (lf 140750106050582) (lf 3326229) (lf 3326229))) (node (node (lf 3422904355) (lf 138547391594616) (lf 3422904355) (lf 3422904355)) (node (lf 4765294659) (lf 7896125293534955274286) (lf 4765294659) (lf 4765294659)) (node (lf 16577798343) (lf 139646433362010) (lf 16577798343) (lf 16577798343)) (node (lf 3227973) (lf 1153049058693939232) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 1153035864956862502) (lf 1138823)) (node (lf 99517413531813) (lf 95663551791132) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 963865985285799982) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909421) (lf 936845486160740400) (lf 909421) (lf 909421))) (node (node (lf 13624270987) (lf 3416479) (lf 1153049060707205182) (lf 13624270987)) (node (lf 11068532859376786292748) (lf 1144052852273938460) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 112713566560397) (lf 12482986042) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 7674728317161321299980) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 94566926450732) (lf 10134659219) (lf 10134659219)) (node (lf 797232803100295312) (lf 116558836482132) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486623764) (lf 9371873833230728282170) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2089087) (lf 6789122476433113088020) (lf 2089087) (lf 2089087))) (node (node (lf 50031738724379) (lf 1135019265209892940) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559979) (lf 927836087278747692) (lf 105016045559979) (lf 105016045559979)) (node (lf 2072789) (lf 963883578008715342) (lf 2072789) (lf 2072789)) (node (lf 3178789) (lf 855787293628678170) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1220741) (lf 3440987) (lf 140750106263600) (lf 1220741)) (node (lf 783718705347707014) (lf 17046683676) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14430036163) (lf 102266661453876) (lf 14430036163) (lf 14430036163)) (node (lf 2056395) (lf 6051198665889813790732) (lf 2056395) (lf 2056395))) (node (node (lf 112711552835723) (lf 94560953008135) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 95668115734574) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232104501263) (lf 117661569302606) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121131093) (lf 1153006176531857422) (lf 8121131093) (lf 8121131093))) (node (node (lf 83418980732527781374738436) (lf 918833288956182580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 837768498751226002) (lf 125354929684580) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9002984002601856041108) (lf 102262635184186) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 7969822183543728963604) (lf 3227907) (lf 3227907))) (node (node (lf 1279038238836817932) (lf 116557159006292) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 139100905971885) (lf 9371972904725949218860) (lf 139100905971885) (lf 139100905971885)) (node (lf 17248755921) (lf 9371909876321398472788) (lf 17248755921) (lf 17248755921)) (node (lf 3457325) (lf 846773497706709024) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335889) (lf 3539301) (lf 882808893406216248) (lf 335889)) (node (lf 11879653541) (lf 1144026463994478620) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 7896125296833490157620) (lf 14564270279) (lf 14564270279)) (node (lf 16980484301) (lf 7969687071156861091852) (lf 16980484301) (lf 16980484301))) (node (node (lf 113811198828687) (lf 117656804573212) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122137102) (lf 1294426) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 14362280022) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 1153018271159943182) (lf 8121147479) (lf 8121147479))) (node (node (lf 118208171548823) (lf 737285) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973625493) (lf 783720901215895596) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 9298086866831360507980) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260685) (lf 1153049057888632852) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 9060614234) (lf 1318945) (lf 1318945)) (node (lf 139650796044462) (lf 11677925422) (lf 139650796044462) (lf 139650796044462)) (node (lf 134705812644037) (lf 1135024762163773526) (lf 134705812644037) (lf 134705812644037)) (node (lf 3440955) (lf 1044938478381236256) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646737) (lf 3424627) (lf 107764756758596) (lf 1646737)) (node (lf 11745468587) (lf 117655797940252) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 9371900851529957670964) (lf 13758980291) (lf 13758980291)) (node (lf 62129856913489) (lf 7231916387398939181068) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805715087) (lf 10604290160) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715651726) (lf 927853684028194892) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 17046683768) (lf 6107619411) (lf 6107619411)) (node (lf 1007675) (lf 1153049057485979662) (lf 1007675) (lf 1007675))) (node (node (lf 5973155865) (lf 927843783054671879) (lf 5973155865) (lf 5973155865)) (node (lf 8120639513) (lf 138550008840236) (lf 8120639513) (lf 8120639513)) (node (lf 12691900403601495359512) (lf 9298185946023162839116) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3277079) (lf 1153035863883120662) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 117658348077084) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 9371864819434403758126) (lf 14161584323) (lf 14161584323)) (node (lf 135255904026822) (lf 1144039658134372452) (lf 135255904026822) (lf 135255904026822)) (node (lf 3211591) (lf 1153018272636338212) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p35268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47862d487209cb7396c73581b71f15396e0d981b91cb5440688087daa3bf229c42dc74907d915562aa86b68f7b082c3de4349865a0d223eac34910b621d43ea47bd8d961724328830704de175c14d8859111e1ef28ecc30723b147763e287e0a1eb43d435251c7a38e01a205dc069238e02ea8edd0f10fd1476613782d88ec721d442d40d1808a225c3b180d0a3af01140684751910e1d44034479b903e07943f3879aa35b13bc8d68068a3ab1b0c32685c906de081c2eb870b23a7216444788a0a3a3156c0ed51cf905e1de644b8778a39b063c8db487d913e21f43524dab83ca36ac3be51cb90621dbe44c876ea39311442c051c7a3761d3a714ce291c460fac70851c5822a0562893c18702c51d6e893875aa3871b2c43fc88f10fe1a92419c887106547063c991bf912e1d8a6efc8331b57221c3cb4da19b5636846ef4dab8b5216b46d551bd879e329a8ddc8990eb546e60c891b78216021a8dac10d010d46ce3ad88990ef51d4e0348753106946c61ae83c4a35b46b43a851af906646b6443881a93e7013418147a3910e1e8a4f8c9f113e6021a8d5d0c707d9210e0c98086835f1b842d484ff0b2a210c42987e311660e5c3158728835b06bc01281ac9b4316ac6d051a982e205fc2a84709a1961b143118708a34f0e5c3f2859aa34b195438751a3867a0cec8ba47e58fca1fbc42250ed879e43b41ca482d911e20b2432c6670b521b8443250ff8dfe067c87f51a18fde1f928cfc30705b922a645487db0e471bec391869d07254676878889aa3371c1438e86ab075d4666132838ca32f02cc2098498a32b0c1c1f8519388ce021a3c2c8970f0946463a980688fb3213c3ec518f89fe154241dc5831075463638283d70e651d2e3a587b88e23199c388483d907a1c828c5c6670e41219e4338632913b1b9439747438e86227289cc4e10d1920f637e88a9115a1d2c3a1889b107a44e4311870ea2ab1bf423b865322a9461e382828907ae19ec39a86af076d459e06f84d88e231bf48c3871122cd20ee28385668e2320ec390874b0d221c428c4c8ab1075459e37e85970b2a18a48b347278df61c9a8c3c6f9115222b43a58743113620f42cb85950c461a5438445098a12142c01843258e0a0f6439a4321864a01f4190456b84720c0a2b2c56b0d5a15928c2c485090600c28c1c67508821b9c303518188fa455a8bfc25d04ae17aa432c8650e41218e3a588630c651f0640788530f811d1e3a38842a2fb194c8bdc5ab0df645e4384889b0e9620ec45487eca2f316ac23c866d0df61a4434a872121de164a8bbc89f107945d6240847f006145ce39090efa1de20f28b8c02d035545be35b8405814610140978030a2db0ef433082c0a2d70b94193516986261a228b3c69b0e41459637085ad0e41203643a880ca2c7192c270847322c302cc24b515f89be13628aec68922b7227444f886ea2b3431443651578cc6446a8aac8ad0e8620f4454874b11361c2434a8592a2a7199c8a8c6fb0e45453e189868ca29b1b3c32c85eaa2973f947a981b91d39452606f828907aa0bfa8a3c28905fd451632e911aa28744bc454514184ea0b6289fc26f06120b621c3c3870c6544f60838326a27718cc420887510cd44e637e85930d2a1c32390c6fb0e4144de2c98497226744cc41d5135915244ce4558808a26320ec897c8ab11351f1643a87c4a25b014433b823e8ea721ac3a943738082095c0fd822a86d30da43558372a257014412c82e5047d030e01e82b3018544a63b7912791321e52892c12502461ada02dc05f00b6022c05a5123866a0eba890c45d099613e27e7c6af0d6a158a7e3cfcf1f7a09547e34fcf84a2094c7e7511f807e062c043511d83f608a27f7c36d0db2177c2114fe980a6100423e84429fcf3f9c7f4844f1fdd3f9e22b84531fcd446e38282830c85446633a847d0c85443e13f910e8003003c000851908290aee01e82bb0956031a88bc05104b6021a88ac1210295444e1ee867b07c144460c781eaa21f19dc17e510d80a61184043510b9fee1a147f851098e061b8c35b510782420d7c0a55105a206031433182c083530e840d45103807a030a3d0c8990f411ff644b87fca2031d2c388c89b0e2143fe1cc86a30b3143f614182c705820ed404b8107018943ee10582a0a1f31c0432c86cf0e3943de23580868c431884388889b0e961f6c43d83930c5e1a92310c6210c4a1a941c990f590fe223c3ef4745823e0542150c4130d9202cc2e485d910b21d143de880b054218c424c50f38cfa1372878c8ab0fb543be3a188aca1db1a7439150eb887600c2150c657054143562e486cb0ca24352874c33506e1439e41d84fd08261d2c410851ca1cb075c17481d4a1c71df444387668fdb1bec33684790e421a6c2c947498e921fb2870c70f0c4a0e4a86fc22521bb10742f850d98df64362869c3950d2e434a86cd0d90e96226c38686910d2e1c941ca90db915a1f7644f87dca1b31bec3ed88a9072a1a7439242a181660a8286bc32d0725435610585d8a1a70e5c312870aa1a31bec41d883d0e961d0c44d88ad0e12187c39050cf8ec6225c40b48658c6622b41c3c89f10c90e161c380810709433636083790de9432e37e84fd0b254326183866f07a20fb439190c78fd2431645588a8a1871d1c45950c1816639aa85fc0b3037942f603d80810651) (ReplayFast.packedGroup 6 0x49863c781bca4bf137c92ec44109a90ffe1ff841ea4b71b8c339872ea4b31aec868d0d10b26188c31492538e16450c39047098d8a1c248688593115a494a92bc7ef10354956862859324a718a439052518c1210a42ff52498bfe181431a867722fe492411f524f8c1215bc378524da2861c2a925c13b0a421c2c41488a4a49307ec2f5524787f6110a922c80d104d48c635e84ff0ae248c2921c6730dc6181c2ff825d0c39490612e823ea47f062c1c1523d8a323d7291dd1770b2548e620a87fb00d148de2b8854ea46b1af42ea523385120c0a90bc659242d48c620990fea45f0274070522d8e86222a915c127245306140b1522789ee171a912c289075d488e892814aa3fb47f482c50e18c9e438287fd0ff11554886112836aa43f22b48bb88aaa43b19543854709a2ee1d0c384521b8e7a1d9290cc1590ef21d0290bc6cf0bd1485604e80e2a42713cc23e84d4913b19ec44e52118cf61cca907c5d5241b1474905c82910b94756329870a883b196c36a841d0bd1469613a91a4a39b1aec8e2c653225e469e898870aa34b1c2c89fd19d072d44de33c889ca25f13fc883c4770b2508be12f822ea20b11e42c950ff8a3a43f6412883ea1db049c0b150e188261752869c6790e5d4326137884e89af18ec26b4fef8a5a163239dc73b0e813c6e2b886f0915711dc86540bb806a02ea44fc6f923a9226637f90ec912f1bfc8d348658df62192447c6fd226d22360218fee910f1c1487e46218df21882442c6f921c1220e23b90fe835f1bfc0d747098df21c22440c03d220921ee37c90d290eb1bec86442a18cae0a823f6c5ab0fd921ce37f8f1a90d7011c8e2486984ca4732433c6fb225d218637c91a490b306141c148578cd644fa2b5c2870ad50006228800090a7062c88341a9812e06a21cbc6ff072d17562e485d4827b00dc09e420f8072083a108c0390421083601c820c882f00ec20b44158076105220cc03b083102e601a80b8816b00d405a40b7806a02da0acc04702b1055e0238156828300dc0a040cf808a033a06ac04501a9034e02280d2846b012411a4233809208ca0a1c0370285106e01d841a842700e41094237809208da09fc037027d10be025842e8863012c218442d809610b2219c04b08651c9637d87248f77227c3dd4823913e208a428c89f10ad1ede45587b6802f21ac00b47f990d61fe23d7c86b0f5d1e9643587a48ebf21ac3af481d90d621823b4c86b0ed1200e435881c900321ac4014757910e1d5a39fc8870e7d1fde44387f68f5b221c3d6477d910e1df23b8c8870ee11fbe44388008faf1fbc3eb47c38fde1f0a3c8c7ef0f2120a64298828901f214c407478f90a61e3a427c87510cd07e643a81f8908f21d443943f9911e0fe241cc88f11191f4e44787d2904b223c412481f911e21623f3c7e710a11fee3f387fa900f1f9c41c47f58fce207a3f8c7e7100d1e76427879c8f8f213c3e347b1909e1ec23d3c84f0f4d1cf644c873c8f9f22643fa478791321e1a3dac8970f6909f644b827c8e77225c39d47cd912e211a3d5c8970f551a9644286a48f97220c35247c991021a923dbc87b0d4918ce434863287f31fc41fc43338f9a0cca3dac7c906651e763e783328eaf1f2c199427d8f6a09f23aac7b704f907e63ce81f880d31d5c034474f8eaa01a23a6c74f00d11d063a68068802f1d0400b473f8e7e005a39ec73d002d4826209864f0d92126405382c7040e17621c9c6ff07250e6e37f839a872b1bfc1ca43998dfe0e62387c6f90e1d1ca637d87288b2f1bf42cb459b8dfa166a2c9c6fd0b25165637e85948b331bf42cc45d78b92175a2ecc5c90bb143ee32b90fa813f013404f5127809e449a8c6c67b23192276381889ca40f095c89640c3820e030a8b6c28322d9452633e9148a2cb19b48b251238e0a448a88ec2572239445601f91148577042415d423f80a208fa221c05308851cc638187308e671c0c399472f8e061cba39ac7030e6908a60208228876f1c141db40c9807a0322062c03d0189054601f8150829b00fc0a6414b807e052a072c04d01c91d1601f874482cb013c0b24167809e059a0b4c04f02d1038602680e081c7013407140c7807a031a065c03d0195053e01f814e82c7013c0b14153807e054a113c041044d08be020822e84570104115422d808208b2210c0430841107e021841e884b010c21244238086108a213c043084d0ebe38283ae87631c141d843b38e0a0eca1dac70507691c76380871c9bf71be46fd473b8e76005a5e0d05b20ae1bbc8174b6197820c341898b60978330dc1838bc0a40b30ec1868e00a4070a3c14686b7218714342878030902b3f8483483eb207d131637d866d098a1ca48618814813f027c0715201809a014417e4dfb8dfa1bec6fd51ff80a615928fed07507d63fd28fdc1cb0b8d47e677882d1203947de7cc81b51d0547d67a181b31f3947ce283853ea3e3121406d80a4a3df064c1c151ed88fa13628f5c01f004206aa880c6f9220122a686288548fb71be4454474b8e961f6a8f4c6c30c9a1c2e37c870a8f7f21d43df50d7a00a3d3c1a390689f0f11e48654f1d9f0e3c740db8e669f0b431c1f7470d8df21c3278dc27521ad39967c28e65036e3c6a8f3cf2b036e39ca8f2c2a50c85478e7958e73036e3e4a897c4ff0b521652454c70b225e22a2409c8751025)) (q (ReplayFast.packedGroup 6 0x48b691686f0a24f1104969942b0ada181c893825d285b00ac11f542b888250a63738562a3c31b848f05427a49a459291ec60b0de14296852923d2171509645788390de1508e8d088b522a1437636a90dca7d74fac37854218cf21352a0fc031283b10f426a541ba2a218ac1c954198fa620e443f834b0a2e1bd2a0bc6f3107221c2a0ac6310c46504e189829aa8230de41a4540f8dce17fa8b4c64b22d150360f385870b8d502e377851ca813218c3dc47c9909e1f22a03d31722a1489e0f49226a80b1d8c4205403901e2172a00c467084d4ffe33383cf26a5476e8ed83ec90ef203c43b53fd86260fb29fdc27107254fe630483050d114f8e33386dd0c164f8c8a850df8cc6437a9f3d3e711614fde19a90e906d6062c0a653f58c8e1c3a9f9c5e30a7d2146428886ea6734ce445753f18c16175c9f7d3eb0de54fb630585d4a7d7214444552d58ec64b529f4d0c522a14f9e4238688a7cb22a42eb529f8cba4a7a95bc705256d4f8e8ac8686a7c31b1438553df805600940ae931ea7bb44949dd52ff88863fa497f53db82ce4f6609581290d6d4f5e04a80fd220603149ab80e127ab11f433e939a8027004c00584b923ae10b49e9c7f10ed54f4607780b70eba1fbc25c842ca79f19dc17d53cd8056071c93d53cb81fe070c0f553c98a624eea9e3d3b30e814f1628c93c3822a05029e0c6350c7612c29dfc4af0942190a3cdc0f90f3613aa9dec33b051a0ed29ccc44707ee04fc9cc8414a77706240a653b98cba17aa9dbc79703c9050e078803502ea050c3b9875f2322001405b53b5830a096c1c447b3846610cc3f887b2a7671de40ab53b1806a03d43a053af8056009c0d853ad831e03fc8c953ab837204fa9d4c117036604fa9d3c35f029d4e9636b85f0a7471fc43c153a18a320fdc20a44db80f6031226bc4d709b51f1e339873486331d3c3e38318a6ff0f441e68ca88f3f4dfc3cf52ef81024bba9cfc157002208ca8f6c67923d94e7633d83db0e654e6e33192bea7331fec3bb53978fd20fba9cac19307154e4e3bc886a81a302440685391824e449a9c7c64722b94e3622687508e77021419342778c8e4a9a139c4570d0a0b6416f827304ee03bc39d538b8c6e190416044ab893a12ac321538982f204549c3c54902b114ce02e805f0dde0e02292c5250a661ada9c2c4cd01c94e0e0968097074a06c29c0c33907114dfe3d58232a6fb178c211537b825a1ada9bcc115027d4dde27b8442a6eb07fc115537384c600ac892836726e31784115536f84ae08fa9b6c5e30c394dae2ad8166a6d304840a65367822e06dc09f5365812e03129b1c5df0c394d8604491d7016e4d7e8dd8764a6bb04f49808158a6b714c40a653598bbe14cc2115357812a03f40714723a18a43c439153558fd61fa43ee90c50e454d4e37f9351109e1f844588722a6a31a64350934fa2a24d3686d8392a69702649a4c109018943ae861931f0ac60584875515da2ba1c2a9a3d18525fd4d161308228a68705bc995811b0ece4d063be8158a327010c8c9533f88aa03e48d6533d8bc6109a99dc3df01be0f82411c51d1046222a99cc8390de54cde2d492588a23144435b53358d921b2c35e8c7ca667187c8a853318f6e2222997c69d07254cb607680eb1f814cae04891d69d8703e40778ec2a08b1154227904489db00dc01d80391e5d13a6274806109d94ca6041808507154c6e03e931aa64f01f403d838ca64b13fc27d8dc6a64706141c55321a64232543668dd6a6431afc3608c7ea63f430c2b3524b8d8e492a98ec6af0d6a159a98dc07b07154c6613a82dca62f20e4457531583de0832986c283261a4b8a989c18d02a54c4614183b2a61f374c6c28c931bfa43ec5e1530d8d560ed2985d1430e1d4c2619e83b4a60f450c3865305820a032a981c18302d14c063b7877aa5ff19d432152fd812e06aa97dc09d03554be636983bb066a1c7431c83b4a5ef04ec1a552f5849e4642979c6bb0e194aee32792baa5e30cb41ca52ef80f60c9a201c4030a214bb623b8498a5d704ec29052e9a3121e32973c6dd0e494b9619583b4a5c719841de871ca5c308c416f52df8ca61c3a0b2c12702c94b7631e83b6a5b71b6435b52d980f6053296bc0b309314b5610385d6a5a719d437384410bfd4b46236861ca59f04ec54c52cd84161b2c2eb52cb8c620e6a964c6c50e194b1e369871ca58b09fc16252c384fe0bfa960c6d70d6d4afe13f8642a57b19ec1eb8734a577104c2ec52b9844a0dc295bc3352406448a910c6d724414ad638591430e494ace90183b4a56313cc957c47d0cea4972956c65b0dae17a2955c62d0b2506be0cf81aea5531aec38552a78d8e1c2a2a8c5710aa14a962b8851ca547195414d52a18302058a94fc2250bd54a7619a83b0a19319c4864529b851e0eca94cc6090c01437e36a90dea52f1b1c386529590721bd26e7c6bb0d8a373a949c69f109d4a463a88766a51f1aec8ea528d8c820b12945c4ff09fa36ea944c18702d145be396872b22de446a943d1310b2d4a1636c836ca507063c1c5528187720b1293fc33506d949f61d081aca4f7060c0b1523789f648da93cc76f0e9949de11292758cba17c2939c6230e1549c61968398a4df09c41cb526d85060eba935c3350d6d49a63a388b30e49496636e9258a4cf0a0c89152658132440a931c4fd0e11) (ReplayFast.packedGroup 6 0x206c40b87f7237e105400791d6a9a7533c7df85830b1605d40b78f371ed6047c0b3490fa1c64caa486c90f121a021aa68c6790e65533e2e1903ea99b113c27554cb801e02daa64c2470486408c1af8ffaa98f04849ad538d80964e32a62c01b0042021a0ffc1ff067d530e00c801f010d0d86892814c86a30d841a886b6a983112425b84eaa97f0ff421054bd895a14b6296841ea473012c1fb9238a97742f413f92ee829f053c1a983630d6d52e633a8600a75305d49d454b78132026c32154b58bc61082a59c4bd23ad4df6233937ca8a3095ca2854b18972475aa3cc03728f152be01b817908aa51e2a56c1c727ad52ae1fb842ea45f074491754a9830e0592a53c0fd2205133e01e8105010d132626484cf0c85529633c8734a9470f3443954a187b608faa4fc3cf04e21c8a176c4d109a6190a171c2e305da190aa4ec44500fe1fcc9d084890189526e08b834702794db6233936c9bbf07946ef8578a93317841b952f5807205cc023845925e9525e0b7811b1b56055aa4ad461027d4d6e0c6935aa927090c0f78210a92301ec03f858ca2530794894813ea1ef043c87b548f807611448c8548d88c6128ca45c539083d522604880cea90f1b4c367822aa90b0b0416381070189520e1ea81aaa68703ac9a15481809a01ac1818326a8ff0f3c56a547d8a620602a3dc16d022a055aa3cd1910ee604faa3bd3930e8151d6020803d058d51ce04580b48303060408f814ca8e30f6c39a405987ee0162a37c103012a51b625480c4a8d7007c03580c4a8d309941c55467812a0392a32c7510912206c275545b86e20e12a29c0fd012a168406253e38efe05629b5c08326d54ed632293e2a6d702141c6529f830607240f5525794e6370c0cf8d28a41f06240a951b782e6151c77fc159239e15e202cc54300b13bce090815080ab060402a475b8eb60792767d0f10fa13aee01280c493f305bc0ac49ed8ff21dfa4e0c6310b3126ee13182c29187193c209920e9183230446180869297062c0a94945915a1f741ca475384d20e0a2f3c531262514f642291a10729149633386dd22a110e636b929e800f011c0038eba86cf1d4c2bc405988aa12dc216925709d5015e22583f70a3210c42be88011069001e70380491daa012c77a85fd06ce4f6400389411df5001e29285cf000e012476a93b51dd2381c0258ef50bfa0d9c9ec85fb1dfe016402b86ef0c32207441a84390bce059a292c00700923b549da8ee91c0e012c77a85fd06ce4f642fd8eff06e63b3c2928efb0dde252ca29834702963aca292c0491daa381c0258ef50bfa0d9c9ec894086cf012c77a80491daa17ec77f85fd000e0d9c70386ab0daa4ed41b98ee91d9e14f477d85250a6a3bcc4a28eb2935f19742f4453d8daa27b43778ef3129614f41a38eb29283061c9b54149805a059a02ac11f0295001e0258ef5000e012476a855b1df63bf42fd844124b63bfc02a825b1dd21bbc4d789f90b56279202ac04b1dea012476a85fb1dfe001c02a855b1df60e2c77486ef12e10156703804b1dea0d9c36c80070abe060ca2d8eca800f012476a804b1dea001c4a08185030e3ba477d85fb0dde3bfa003c3670682144c0038055128205242f38eb310621dbc0a0494186ce1b640248ed500963bd470391b68bcf0d9c289805500b2061c2c08efa88730d9c289804b1dea015402c85410ab615f477d4403830e156ca2e43678806012c77a89bb0ab63bec21c83671d66250477983fb28be1b5c2ef85e71dfd25061b38eb300963bd44dd855b1df615040248ed50a3251944a089c10b9e0dcc7678347276a3ba2a32c5190a82001c02a80590682518e0a094618eee201c2bc43678872012c77a89bb0ab63bec20180491daa1d141b383630dae3b3c774945f1de627b42fd8efe93db1bbc2e989eca8bf0fec211443980963bd421c89ba9383002402a80590af210643fc88349377012476a804b1dea17ec77f945f1df626ec041808508b6059c779811f1d6614644e086ef07163ba24ddd45f1df6012c77a80491daa17ec77f89bb02ce060c0c081851d663ba437789c10a323bcc1fd841f0946171a4ddc403005a047c75985e70dae108c7798519138226ec37785d31dd20d8476745e78806012476a93b51dd21bbc4e0894b0a320d1c7798ecf0bce108aa2fc04b1dea061ca2ec45f0b1925161a385d31289100e0248ed500963bd47038403030e156c8dbc1670bfa4f6245dc55f02cd100e2018ecb03063bec0248ed500963bd40278e070bf617f477f93d902ce058c21c81c91de251749418ee907ca1bbc76f88bb236d517612c825b1dbe0f94774440380923b540258ef51c0e516c2af85fd27b2100c35b455f8abe158435b545b80923b54a2d820128ba4c8c774545d87d60f9c76f912b1de1516e12c825b28b33b7c1f58ee8a8af1e543b7813ca8ab047c0c08166a8a706040c28eb3068e3ba2a28c1fb044d181612c82670c09513e115837304c61802a26c6af0d5617a41fd9248a8970cec14683aea89306240a552418c0e49042ff54478be2098c2f454458cc60b1aa21c18d22294fb635e93eca88303fc917543f809e01340ee5295a52a22baa1ec18f07191c2627e85ab0e1150ee015822aa8731b9c96d5437895a14faa1ac3bb258d4b6e28392daa1a31b848685433a2621662a18c679064950be90e915b22d1))) (q (q (ReplayFast.packedGroup 6 0x54a42ee85cf0a3211840b68047006e015c0898025005a3874a95841b0fe61f3c3bc874d270a0aa406292ff0a8205629c2ce7d058a03d4074827f206e4e1476c552b804a12240628e7d091e40dc2dc903eaa5305b4023803700ae549608980e7278d53ee03d84cf021a39f42479036a99312ac27c45e1a8c217842e78f371c3a136c81a93f3206614640b68047006e015c012801b06820ce411293c506da1dcc3fc91910836039c244910d018e063c73e80f11f7d518670e84db206a4fcc8198f3702da044c015822b06824f149d9d3b30ed94fce0128021003600ac016937d0bc6142411583390db24e062fb86b6a6e703d481b441982da044c01583f70a3247bc9e283410456173c20c912d0fe547be089876d225b1de49c344db89b627b622584472072223481944db9e6e05b426d9039111a40cc4f6854b207527b61fb811327012236236802b005a4df42f1822b067244b444644db82da044c015802d27121dec3b784db20664df42f1851304560d040a044dba7121dec3b7816d09b64f142e7834104550d460b6804700ae00942358467206e40cc9d8949d1cf9015e015824100ce53ec7b583512046093412a8ffb207a015c230846d08ce40d481c903313da3cdca3083410456173c26d49ed86a2408c12a903d049a3fec12390111c3a27b202bc3512046095481e824d1ff6091c8088e1d00ae27b62fc937289b714641fb938913da106202bc02d06a2408c1268ffb04aa40f426d937d20663cdc123901129f63dac03185fb206a47bc81c94610a920dec02b51ef805a0d44811824d1ff6095481e84db26fa40cc12390110bf640d41fb802b048247bc2fc93711e6e53ec7b5805f1c3a4fcc2c681911f7e549435b812f29915496a7d8f6b00be04b4a64cf97292f06cca4b53f3a9f63dac0338063022615049c0c4310fe21e0c0ac52858322133a8f7c3512046095481e824106720db436b861c89b70d4426d83392509136e010801b0056009428483512046095481e824d1ff6090411593710bc6162429f436385524efc0624351a3de40f41278ffb005609041a88227045619741249011047e09fc1628363083a009426d838286a300ac8f7903d049240441278ffb0042006c01283630a12144c03181131c3a0d040a383511e6e17f40a090350eda4e042c49038a7031de4a7d8f6b00c6044c9c351ef8042006c015802506c614241208e1d29923cdc9c090350bf640441218ffb23de17dc1a851efa3de08ac9b893f2a993051c91f5381a702515e1a08384a7030d8c28994fb1ed6018c120811302821db43bc912d270e40e2896ce1d0326544c8f7938128710d8ea7d8f6b048200b4a2b9035070a0d0419c912d06c63cdca92837126fa5322a92c3631e6e44b41c2834128ae40d4a7d8f6b048200b436b9515299340cca30952c86c744b41c283391c3a04941b194c90d6e546e2fc9010a8c315240338063278a1464a30512d870a515c81a94fb1ed60904015802d207a54941278ffb06be3cdc37395290452546c81c912d0cc654aca98512da8ae40d41c28341005640f41278ffb04820924808823f225a0d7c79b95290452546c81c827f058a53ec7b58063022600b470e93870ef61dbc9df93c52a631094819552f83864f5aa94c02b28ae5494120903d0dce0e14a7d824f1ff60d7c79b90351ed654a4819952b2a5b4e5481c552b80c6152402b85190c2e36eaa94d03d049e3fec1c2822504820e2ca2b903d070a53ec1278ffb06be3cdc1a090351ed6019c031805f022600b4041807b0326063c20f90391f7e12242a495271cfa06e409e876d0ee61ff43af94cba99610c2a93c02522055496120903d0492404489685feaa43433c277551d895a39f2a2bc06300be09040898e1d2a3640e4a8e95211e6e4a0c1c28fbf06820ce41b89525207a092480885fd0d6e04bc7cb81b328ae0792a92d4fb1ed6018c089802d26fa40cc9e2876d0ef227e4a7d8f6b2a47151c81d5521848238740c59125071253242fe9010aa3b54741c2551f847e4042a8ec6a90d4e38741a88ffb0486093c80885fb2079546e1209394aa3312b473e9517836e53baa8ac4670845544e2c494feaa23089c4d7822aaa1f06dca86ce7d2a170414a84c4ad0189541ea828e7ca9ff064c236858ca9f753fca7d51b58042006c23191b4aa0b1224a81c105018953fe12a903d048e40442fd9035005a09347fd8e1d0bf24f64a4c86d926fa40cc1fb8341023e3cdc0338063022653fc81c851902821db43fe84312a03150c81d54ff849a3fec12a903d1c3a090412390110bf24f642f092d0a9fb06cc7df54fba0460614120838aa9f3031473e54f7825600ac9ec835126e153d62898519083e40caa79c3fb08b6107aa78c0f5091e02daa77c08b016d53b637294a4a9d7112421654e982de36ac0ac54e584d2021aa70d037099a3b62a69c0e9091e12f49b04165838205927f7c08901d2475a2c4c5892075162e9eb8ed88b13534ca678fbf0b12160c2c585130b6a14c42d98fef0b3a3cdc81b903301f2538473e94e51ed6539c7cb81b3022e44a2a73c12702cd53967df8115225206cc7cb936529c701f41c58814a9bf0254a6f54e1889e123c0dc8a570f36169c52a54df81fa0312a54c1cd2951537625984cd206a0fdca6dc54b085916fe2df903ea9b34d5c1ea9466a9af098c88654d589d6) (ReplayFast.packedGroup 6 0x8400d8187010e039c2079479088e40d4211c5890805103e0938f970116006c2368021030e021c032817502ee3efc811938529f603fca8990371db215042ad903507ee4f4205dcf371c3a02ec0b6817902ee3dac81c90230bc24f6205dce7d011e064479b81130042006c09f80bb01ce03c407a80e91f7e40dc76c846b270a021c81c8183081a40d42fb83f8881b47bc7b543f98042006c01684cd05334f7c22140bb9cfa023c0c881131e6e04fc3b9875f0eda1de49bb81431ff600dc02b80250042006c015802d1c323874a3c84450176122420694af08a2112c8199035083e14242fb93d90d6e3dac0968f970bf6022c80880b503de0a6400b84750922202c1fc850102b1103679b81431ff6064473e808f017612249bb811300ae51e4222813f0eda1de40169039081a14b4819440d9c3a111c81a85f727b251847b54345891211142e7840f084240ca05dd3770226015ca3c8445027e1dcc3d2875f0042006c70e80b7001a022c0448f971db2049c097812d1ed61adc05d90390bee40d422490370206021c0c99023068e08442e7861c8177044c09f91ef0bee40d2047d3770322050c7fd8f37006e015c089802d1c36386470e8513081a40e40bc85190a36145c81984670846107c2ef8489094640dc07a845523221d343a880bb0ee646ec40d8299052a04f405b83450116023c7cb812f025a1adc36d87c909e219a4275440d8a2606440a18ffb1e6e11b40168e1d081a3dac0c3858d0b6e100c2ae85b31f7e40d49ec903b206e05d49ac84b7089240cc247879a881b05b4089840d027a0d041a3902303261d4a206d5290ed90d46251841e8323050c7fd8f37032204e409d912d081a39f40db8f97024e04bc0968f6b13da0d440238513006e015c0168e1d0a3253d481984a3084640dc2e785df01ea115435b874d0f42524ca8d440d804a008408280c5250a40e428c840ca50b11b4942512d8272144c01b8057022600940168fbf036606e47cb8e7d024e22347b5804706a2162c81c94bd2066220481b844f23221dfc4fc854129fe16d440a4881821212a49a588808b171464a7a840d895a40ca0c8c1431ff63cdc012840d09b63dac0c88fbf036606e47cb8e7d0b1640e4446912d08aa114481b903309464d22896c16d008e00dc02b811323221dcc0a08341068e0e14811488d81ce03e49b284a9206d162e0b681130b1651840c9877b20461dbc1a381408b1753142da94e283233cdc20684db1ed6050c7fd8191298a27b4086903701ce05b4023803700ae044c22a91910ee60504267c341068e50f481141919e6e050c20684db1ed6133c73e816d008e3fec01b8057022606440c7903920460d1c0a087730f4a162c98a901123de17ec81a458b80ae02b48c88455059316ec81b42bf857e18e416444cf82da3fec02b8113004a008401584cf020a440c0c788810522408c13f834702821dcc3d293152a3d136e01081271f2e06cc0db8fbf1cfa060c267440d80fe1114230846b08da119c81a9037207240cc0bc83511ed6049c20694fd1f2d0d46236903902f2118481a8445022644b41a8440d806e015c0128e1d024e3e5c0db8e7d295a031476c84892755050e79b803700ae00940108e1d081a3dac0938f9709b6050c7df8183111a4e642c581b71cfa133c08294ad018a12a4a8784611db2122481b9033206a4eae0779238a73300b4289937d206614644f6c5b72071162e79b840d1ed622349bb81431f7e060c26d805702260094010801b0b1651e481980e7010e44342359035206e4e6407a848929f1223670e817902ee40e481194f70bc31574a89458b881a3dac0a18fbf0306136c79b80570226008470e93f3232640d4073804b28f1050e26d840d1ed6049c7cb812b1e6e015c015802d0366162c819846726fa178ca5a888d0a2608ac24483410db2050ca1b8e7c8b173cdc2068f6b024e3e5c0d9817509b6015c0898021003638742f089ed206e11ac043818702b640e428c937728f203c4075858b1cf94dde0258049206a17ec80849ed881a3dac0938f971e6e03e49609039030e11b44f652c181f206cc0ba81132581178679b840d1ed6049c7cb81b302ea136c089807f00f6039c2f0903713da40e4960c519225127b679b81750b1210347b584db1e6e00dc02b84030b1a40d42a0804b20761d0425b87fd0865178607381271f2e06cc0ba80570226040c76c804528f2177628c85b32071136e2068f6b005a387422289ed206a4fcc8198451089e40e481b81870ab64ddca62440d9e6e015c08980251c3a05b426d903508c24fcc81985dd08a2113c81c9037270a3efc9d594610f021ec42068ed9099a03942fd82cb099708dc808440d82da114481c8113089e40dc23093851f7e4eaca30877f0ed21dec2fb8061004a00ac70e840d1cfa0aec2f084b3098e132c99586431f2e0aa4097812d044e4b0411445e180364434230802d0bc11036044840ca757113c81b806102da040c0848ed91cfa06e4044840d0f2a0792206c1b900c246ec3b780b7081a4eaa9c2c191021a53122eec4db206a3cdc0b68047006e015c2ee9525270954ae3a095298ef251829c2c16d008e00dc02b801b005a4434a30877f270a4642a30c11302ad4e160c88fbf08c203e407590371db213342f0c5870885177670e84db206a4fcc8198f37005640e4a3085e1044e)) (q (ReplayFast.packedGroup 6 0x133c7df80f901e240dc73e84630b15133e0738025030646d4a8485be8863133c81a80e70832023c81e82f5207211640c88f370226008400d8431010e136c0c290230dde54046d54431883214b426790350832049c7cb808f207a0bd481c845903223cdc012846320660fdc70d8e7d293a1ff421882f52072133c896d5012069386e07380f101d24d9c7df8ed90eda071c07187fd09665404216452d9c3a40dc07c80f501de3efc73e94ad1db1133e073841905ea40e479b8025005a3864267815d02c2531422e8435206e038c2964e198a261464819845b29e6162c25185bfa6e639f2267c419024e3e5c0c88f3702263874267813f27524d9c26d8fbf1cfa52b422e85be89d303bc81b44cf81ce1064047903d05ea40e422c81910042006c3bb8807099e40cc22d8087030a408c3778580899f10640938f9705ea40e479b802d099e3efc96080eb206e3b6422e84cd0885133e3bb88070ee61fe4401841901ce023c81e82f5207211640c880250306531422e903701ea03bc73e8ed9239254140e39357083612cc30584e888330bd481c81911e6e044c7b58419099e40cc28c95231c35133e20c8f6b011e40f417a903903223cdc0899523099e3efc70c8e1b827e4e4c3b64e1988b244b4a9180471c363862896d523008e00dc02b811308c640dc07c92189c37116401b8057005a53d42c58489094639f481b80f127624e343fe875d2995386622c9523008e00dc02b8113005a40d422d858b1cfa03c470c919120461dcca2b813c8a37122427544cf804a543428d903508b610647b58047011e40f417a903908b2064479b803700ae044c0168e192046063ca6280e701fe1d34a3c8ed92376133a70cd03508b6116402b8113005a1bbc6d594f51c32128c81b4e19808e4ec43bc81589b5704fc8e5857c8a3710647b58047011e40f417a903908b2064479b805702260094016851b27121dec3bc876f027e542473e93b1206e118c25194f4917b1fc403445e1804a223228dc459006e015c089802d00fe039c08280ff271a51e473e8ed90eba133ea7a808908df122405b44199ed6011c047903d05ea40e422c81911e6e00dc02b851b206a15242378fbf083240cc2f080e701fe04343a08ed9206e1ff425c843288330bd481c808f207a11640c88f37083247bc7fd84cf278917862f082c8911b129406245e1811e40f417a90390322178479b482faa1239f22f0c04708b2015c01295091cfa4e4c9d8446fa07a40e422c8025037214042f08e7d08de01fca84451b9ed6023c81e82f5207211640c88f370a36116c81985192a461f22405c41b0682173c2e9822b1ff51f262bc9393105d146e7b58047011e40f417a903908b2064479b803700ae008400d851b0a8217847df87c90f021dfc3c187d92322201c0738087031e408c29986ef027615f23e4c19110d63cda2f0c03700ae00b40d981b91f2e39f4446858b06cd146e7b5851b005a110c023808f207a0bd481c845903223cdc01b8057004a008400d877f0f06464440380e7010e40ec2a385e1206e133476c80e90f4351b473e45e188b203e47df857f031e1bbc81145bfa06e14b60778ed88a373dac17a90390322044ca91815885eb0644047903d1e6e00dc02b8113299e3efc17a903508be16fc81b80f908ae146c26d85891ed5146e047903d0b7e40dc22b94cf1f7e03e417a903508be064479b803700ae00b428d8443096617847b58127030e3e5ca62852d0ea73b6402292912655178607c80370bbf015c0898589808e4f1a28dc0f90ab6146c7b5452d9f7e03e479b803700ae035c45e85168a37011c28bd191081b1e640f242f58322023c81e8f37006e015c206903708d20bd47b58127030e3e5ca6280e702064e3476c876726560fe625f903a85eb009479b94cf1f7e103481b850108d2064402b81130042006c0158e1d07f2039c07880eb010e39f40ab8ed903261e043bd90230f621dbc09e8341068e3fec15d822705521324a3382cb0a2e0bd4265451788d253221fccf37011e40f4226804b03220fe2280c1b91cfa103e084946c881b015c047903d03223cdc01b94cf1f7e03e49c68797081a3dac0938f9703660792206cf370322533c7df808f207a113407c804b07f300dc02b952a8287012c0938f9708ae00dc02b81431cfa06dc04580f5238e53c20a1c1271f2e00dc02b8e1d028652b476c80ef271a1d9c99541919e6e05d40bc89ed1f7d050e25b903a811f3cdc010808f028605d40bc8fbf250a40e20a1c08f26ee06440a18ffb1e6e00dc02b802100360fe481c846d250a3efc206808708ea039c07e81090a823b6481b8dab10d63dac093855b1f2e40d40488449252252c2206c18703263dac811834702264ecc09e43f9811e064479b8057022600b405d813f0eda1dcc3d587f907f21224256903308a24e8420a9035002a17ec11a901087f33cdc0c89377011e00b405d8ebb00ae044c0738109295e40da05dc5130a3240cc23384ad083d023e79b819126ee39f404780bb081e40e40bc851b022604fc3b986a700ae145c28094c5207205e407880f501d23efc81b8ed903060fe420690348a37015c089844508d64dcca3c4517822605e409f877326ee015c0738501a91e4d8c819440f822600b423693592066103c7b5816d027e1db43bc816d28c111d62c4858c881f11b49bb80570226) (q (ReplayFast.packedGroup 6 0x3bc73e8ed92206537c148848902b21e043bd87a70f9e0bd4808825704ba3fec81e95092066174c20b820f802a083a17ac1131c3a03bc76c80f51cfa023c79b81590f06201c3bf88010f021e9c3d8800300fa00948818291005a048c09282990102015c17a84b32a1240cc231903509a60d8c7fd93150682054c2f385130af240e2231c3f729d50bd6001807d00ae519c1658236811f00147df800300fa015c089808f05ea03d40778e7d1db2519c16581590f021ec43ec8463099511be25b94ea85eb011c435877b0efe1dbc01b805702b646448198003022600b422b903d04c609a47fd90230c360d1ca8a85130281023e01b80470006015c089802d05ea1e94047886b02b646443bd903308ae1dbc81e825d04c609a48088ffb204607bc1a382110282173c2899514811f03bc76c80f51cfa018417a87a5100200147df800300fa044c01281590f021f64a849033011e118c808408f800601f40129103052212cc70e808f1ff60d8c26994ab2069023e001807d00ae00940f7846f041e408c2e9808e8957000c03e80251c3a0d8c881446f868e4c54148910288c7000c12d825704ba408c7fd903d068e14cc4f64351810201f40f5408f84d240f2002c04700ae00b40b780051f2e04bc09681211e6e00dc047903701f20a64a3b42f58efe21aa047c0051f2e048479b816f0226009428089f90ef61dbc09f85130bba40cc0018085005a0d42002c113032a27e43bd877f0ede20040028ed905ea40dc0478061095611bc2319032895703c473e81df02aa000c03e8e1d004a039407181d705ee0bc425580c488df537481d408f808e05bc08989f90efe023ca7444638006021401684a3291a107c79b851327510bd6023816f022627e43bf808f01f253a20adc03b089e4642047c00300fa015c012802d036606d479b8e7d02460494a8480c5206612a401d903701f2023a002c11313f21dfc0b78047000601f402b8025005a03ac00281b3036a3cdc73e8123024a54240629033095200ec81b808f85324642002c11305e9000e0478fbf000a04847cb8003206e056c81c84cd021239f40da818d08c611bc76c811f1ed6044c17a854108e90bd607594e882b7118c0478fbf08de3b640758003206e001408f8f6b02de04847cb804700ae044c01682f5206a5234819803b08a2523c3a0877f237e056a267c4b308850bd60478fbf08de3b640758005023e3dac0b7804700ae044c9c3877f291e0bd48194463811e3efc2378ed901d6000c81b8005023e3dac0b7804700ae044c22e846908c640d481c9033270e523c3bf446f800640dc081846f28de39f2237c005023e3dac0478fbf02de04847cb80f1036a11bc0f244cd8042006c0c68469010d11be17a90330076001408f8f6b011e3efc0b7804700ae1e5c3cc8751291e111481c818d29890bd60019037000a00b4a464003811e3efc002811f1ed60494091805702260094016829905ea39f4237803b2066000c07e9508800711bc001802d000a048c0928299011e3efc07c81211f2e3b642669035083212e43b387ef085d1336237803b20660014016845b291611bc01d90330226015c002811f1ed6023c7df802d0246049414c82f52a3911be01680050246049414c808f1f7e03e408f8f6b02de177a218c45f010d106604894b08533111422b8449207a0a6481a42f5806a03e40b78588853338742278455206640e49ac9380832305cc4f6415ba656056425985410885023e2de903e800b015c08980250042006c79b8037011e40f40c882f52072116420c81271f2e10c40ad8183000a40dc08691b5010e40cc22e8519206a012c91c9479091206dca7c40058832056c0c182f520723cdc002851920660a640258045206a3b6422d80ff29890a660128f370832049c7cb815b05ea40e400285192066543c218808f207a11640c8803700ae00b43a691bb053201fc08294f51cfa1224a7742999e6e044c0128419024e3e5c0ad82f52072001428c90332a1e0644047903d08b2015c218803723221dcc09e83410e9a46ec01595091cfa022c05a8291044e3fec1a38859204500160ad84310832049c7cb808f207a0bd481c845903223cdc01b8057022600940158e1d000a136c0db807f1cfa540ca56950909123b64819804523221d343b987cf10160502002c41902b6060c218808f207a0bd481c845903223cdc02b8113004a008400d9479027e012c022800500121dcc81a8ed90ebe1fe407f808708b640cca7895070829056e2188419024e3e5c047903d05ea40e40c88f371f7e056c81b8299258240ca14cc1271f2e06cc0899129024e3e5c0d9803700ae0a6422d9035271a4eda14cc1271f2e06cc01694f50b16122473e808b02bb1d6c05b415b9e6e10640938f971f7e06cc218808f207a0bd481c8459032200dc02b8113005a056c73e808b0532118c0ae874d28f246ec23794f482bb008400d802d0096011481a8ed9099a040c221815d010d0a6621884190256023c81e82f5207211640c88f3700ae044c010801b005a40cc28c94790096011446b90351db214fc22e84cd02061a9c14c808682b73cdc20c81271f2e3efc0d98431011e40f417a903908b2064402b8113004a008400d8109099e40cc28c94790096011481a8ed908ba1334043815b01c5133e08485e08863106417a90391e6e00b421885192066) (ReplayFast.packedGroup 6 0x50e08381428b0303a404484bd2966433c275457d8c7a190426e4533821212a49b242f185e2190a296c6350c7a0b02280c26721ed028605180a10c8513a6051848689b70cdc01844d384ce1872267c1fb26dd13361fd948c89973b8c1d08ee089570cb4a518ecf069512963298477092111d6382926a88470cdc19c918487f311cc248434586264874180d15b0d190be6186868885eb2ccc58d85a716790b26075876707a2034a15dd1bf0ef2475c005815685530c0431e82f8853319ac16e426b8ec6176212bc0ff242906460828143812e440a095c6bb24a5049614280a481c73be485884b9215503868629164818f113c1fb84b729b502ee0b6937880bb464441a857e80af135ca798fe90cea1362002c41f29e60ff426a40038006021404080bb0a82134c05d854100ba00147b5811f1e6e00dc0938f970006021402b802d018e03840c894f5206e12242c58e7d01ea545c3ae87610ea21fd402584eb099e40d2063c44b018e40d2070c0bb225a02ec2a0805d000a3dac08f8f37006e049c7cb8003010a015c0168443096603843a980e1000601740028f6b023e3cdc02b811301c604fca3c87770092201c808858104b6097481186ef2079038e0028f6b023e3cdc0938f9703660b240e38fbe81c3000c05d8541000a3dac04080e1206e03e40778fbf1db2071c0b440e1805a000c04280bb0a82110c0708e7d000a3dac33a805d023e3cdc0948057022600940158e1d098e038c81e812504c2095c25582bb2046133409f86430dde1a9c3b982a906da207411685cf0c3104960028f6b01c640f4001805d023e3cdc0898ffb024a096c811834702821dd43ec8532824b000c042802d017615040028f6b023e04a413581250999038e0028f6b0006017408f8f3700ae044c12e826304d240447fd902303de0d1c0a0876d0f5608d2070c0f501d2538205dc05d000a3dac08f8f370006044c0709035018e04ac81e826304d2038c7fd902320720d1ca318003025640f412e90110092038481a80e32072031c02e80051ed6047c79b8037024e3e5c0428057005a386405d94f50e9a39f424491bb2a2d04ae0709035018e01740028f6b023e3cdc01b81271f2e000c0428057022600b40a19039025640cc14c82f504c2095c81190110dde01246d58e1929ea1d3424491bb2a310bd609590330532050c81c80e1206a031c02e80051ed6047c79b8037024e3e5c001808500ae00b47fd82f51c3253d424484ad1cfa545c3ae87710ea2526c024902304b6404217ac12b20660a640a1903901c240d4063805d000a3dac08f8f370226525214cc0051ed6047c79b81271f2e000c03e8025036e20ba095c299000a3dac0958161028640e408f8f370a32038481a80c700ba00dc0938f970006015c089826104ae408c80886ef00920bd214cc0051ed638740709035025204ac2af81432072047c79b851900063fec2e9829904b6408c1b486ef068e323c36a8c7c85eb36ac2be81b3059220d47df8ed923220bd427442998c12000c1358ffb0ba6038481a80051ed604ac2b08e1d025205840a19039023e3cdc28c840905324b6c1c242998c122c842f686350c0104ae0a19039000a3dac08f8f370a32102430480e1206a04ac0018085005a0a6426686a70a7e36f4377902304c23fec2f785d31b710a660a19039000a3dac08f8f370006096c12b90231ff60da437783471909050e07080e32069031e0028f6b018e40f422c84232071031e01680051ed604ac0948299206e018402e811f1e6e049c7cb800300fa015c089802504ba098c13490111ff6408c1a380e3207206440a087730ebe1e9498a949305220d14a8b84511cfa40cc25280c681c700142118f6a81c300147b58003010202140168e1d01c2112c223844d207240cc81e935908ea15749ec40e180ba00147b5811f1e6e049c7cb8003004a0384808825704ba40f407181b3036e3efc73e950f110240cc0a1903681c700147b5811f1e6e000c070901104b6408c12b8ffb00ba049c7cb949b0eda1ff481d84330096000c03e8025096612fc76c83f901c50b260028f6b023e3cdc0938f971c3a06dc9eb8e7c81c30b2476c800300fa009402583f901c6038416584b300ae10cc40287b1046d12ae0028f6b023e3cdc0938f97036e12ac73e43f980ba00147b5811f1e6e00dc0938f9700ae071c7df81b30a2e3efc001807d004a03e407887a1206d0b261fc80051ed6012c02e811f1e6e00dc02b84cb002a10b43fe874101d603bc1648fbe899710cc0028f6b024e3e5c048804b00ba047c79b8037000601f402b8113004a1ffc3fe873d0e820fdc07780e9206640dc4468e7c80bb00147b5811f1e6e049c7cb8003010201f40428057004a019402e817902ee40e4811825b0846098480890351ff607bc23a854102c240ec2658ed9012212fc8eb93d30865132e07180e109660b2c3d94005800a000c04285410102132c269c47520711336a5c8442825f04bc9bd44cbaa460012092c6a728b5023e0448124800b023c00282f51f7d0d8e32d90dc85eb171481f419180060214016851929ea128c819412581d202da047c0051f7e40dc0c8808e8247196c2f5408f808e000c03e805702260094016808f1e6e048c092829905ea05643bf877902b64ec4417903285eb00b40478f370246049414c800300fa015c089802501ea))))) (q (q (q (ReplayFast.packedGroup 6 0x4f7e1ea93708b032e0481d9031207240dc73e81d108aa02cc2c08ed8a7a30cd49c983b506420a3c0648a3f27673efc73e81b51f2d00be289802f070a180c81189f327030f5482e402f8cb21b3c190828907aa0ebca2593a1278e00ba302c60507761ce2924c0690fea13aa858c08303d53f0e1bc8df89c4b1b7c2b886f493e73f0c9ef8bc28c0b1c5c1e44603875a33fa011c0230e6e4eca011d2490046180c1e5828307660ebc9338ae9034e340433085a1290a4dd403e825f018a0b12301d249004634041e586030c0a489414483b3067a1c1433b81ab01461c5432146058796180c91285a105120ecc19e85132702512c0d389f306560e14289932107960eb44bb8e250c0a338a713cc9317862a646fe90fb1b09181633b86b50d5e0e14289932121624cc42ff8e270c0a4b42998c053087e00c2858c67705fe48040e68031087e15b2712c5b51c49180e28983cb270233fc1c28ae912ee512c85881a5034e16d42de860307fe430c3738031087e158a858c51307964e0467f838515d225dca2583b3076250fc858828f0b6a16f419e8031087e180a924d3ad0e2e1ce28d1d0bd2053042c0f54fc386260c1c61c4603864240a42b8860307ca0f9c7e150299bd2378c6438bb7184a182c3de4e27875a0cac7e78ce31c4b144c99286df0ae21bd47138e25266127ce64a8bc71bfe2a7487d8d888c0740a41f48fcc80470f2c9d986590e6e468c38b944b0b4216d42de85b900460a0ca3a83af07660cf40d3948507fe00c4301828328ea0ecc0d383af067a512c1ff8031032a499c28993210cee51348a2860908e210047e78cff075a27cc36f8ce293e71bcc445917719da208e27e85988c071ad4357944d0bc6180c2f984012289180e920863b080d0ffe027804d03b5008e1e5944b0d9e144c011833522464dc41d8863d0c820a3c0d293f70082088c1e5851307fe0db40c0814d03b601b403d941f01c90ffe1c5806d00f6061401881db283a0392011c3cb28961964367851327424f1c0119225005f19dc4f940238796512c9d08513278e107c016802329e60ffc01743ad86f23142017c3cb28964e84204851326421c1467f90b1005e0ebc35b863d0db61b9c9e88ce30c064c942b88822805f4e8402187050d5e0eb47e79347005d42c6a2583b3076218f43579240a0ab043c1944511a1621a1482a402f8e0a144c67193250dbe15c4924802f00560cec2885249a74210244f692491047182441186f0a59f4b3c64953e79bf236d42d38deca70b09bc9c253df861a2d8a9e8d4510bf217aa8d1c73715d127ce02182890e0a190c1fe841f234601444f953c7a742021423382270bd54f163049168a76f192c14f4c4f86f2313a9d9c739275b0f2c3e353ab87160dba9d4c10106514e9e06f81d8a74317c4a238226a7331b743708dbca2cf19f48b3539385120f541db463388ee18cc42791a11082220a91dd1e109fe16a491d88aca71b4cf49a253899d2e3ea49c3c09701914e168b4886310d94b5630586bd0c8a3b3c292830511624b541605345866a4d129c0c6d328960cd493383b1268b08a409090e9268a0db2114c33527ee08a40408261029a0db29bdc7010cc2190c05181aaa6f319dc37386010c0e09a49bbc4610c394dce64d83cf19ad0bee33b82fb27f218029b8c28922454dbe1868ecea6db035c26b53638c160be29b0c62b22a14d6632686c30bad4d463288307053e4d2e0da83f08fd71b7435d87eb0fd24cce3a190c526661c2a17cc66b05f14d260208077007e01d41c58368a50f11dc94391e8a5434cf49de4ecf8cce1914292860b27cd202e10592a11d9e202a99fcd2714e2067c6e047b1913618ac3d8533d804e00ac0d5532d8cd619bc6e953158df619bc13a83d3109e1f84420839b0d461662986c30904de502414f52dba82e1a22963c02705025212960c6610506466a959d3170a4949363e188a6a33b49348a84873a54e467443952a1865a4fea942c705256544a60ba9128829f062c0a7527780de5202935d47f15d1491e0be933ea4071c14901488f88ee223a91cc07b26d1162622a8588868b191c1a242f98c8e0be290ac11b29d104ae36e812a802703bc009520780ea4f7a8f7c11f2541477e3139350a1ff13f487f48438ce6210a2efc44b0bbd476e0bb949a883303bc20c51cb81de52ca8e4c173270d471e0749360a36b09a49d641f98b9a07e22bbc1070aed08ae131822aa25b098c9b8511d81fa536287bc26326d9437623394b4a19f1194a5e50ab8dca4af2808c64527d93fa60c593a69ed70ef49864ef981de4cb2761c0fb1d8521ae0b6886a90a700fc4294ee3812a529a70ec18926d1001e02280069c37116ca2f4e1981fa519a3e3c6e30f8d36ae36b927693db116c923488d83f6481a440c0412239216633e80df0605210e37192408fff0c343ff482f861a477c13b44db8672136a40ec1b91e79202e3609410900b05e4a4a47ff879a476ca5147b3a342229c38647b1a1e20e4a3d2c3bf258d1e862d585968f2f188c2cb4777879e067ca1183968eeb1f941cc4761a1de1ca23adc61f0c4a4d3a3a9c265108515ee33b86028aef097c157832880cb15dc032857a8c33115407d87408bdf042406545e18daa17ba2efc543096e10b22eec4bd01a5171631b84d88b7f119c99e458b84ca4bbc1c5422b8bc608aa2c4c4bd09d5) (ReplayFast.packedGroup 6 0x53e62d887cd102d53de339870322ae4e6c5f392d317d5455e3399156a9d353a401154f594420de49d6882ea9d3144c38385a4a9c70f2c9fe54e1971e4b4c5c954dd88ae4a42017c3e70375008e017802319fd536e27083f88bb3482c2ec4bbf8d9219245df90e0a9b3104c36485c908ee19243b1880d109e438433f8490a99f067ca6454cb83660fbaa64c3cd04ea0e5a011c02f004633eaa5ec271090e02cc93783e90379005e00b877ea807500c97654b58f9a16c2a59c3cd04ea52c60cf947f295f1f941cb54a7a3120a8278dc6bf1e35528e8bb87dd293b1664a4dc631072d389635f8e24a54b13ec95254958cd2518aa49c32d25ed52362099010a917000c0d981b91f2e39f4a40c097036151fe0cf82a0a8f300940a65477838a07aaa37c3eb1fbd3c6e36f8f1aa8db1a741a55467825e06c28ccc083010218723eac64b0416182c8cc85d70d3a1f52974c2a125d206faa31c4e10d0d2146334860b0c8a104c27083ada02221443434023805e1ce401183ad28c632a23bac7750541518e5c083130b4209c465d8a3f19da121c27e819f08ee1ee48c48598a8c31664316887ea86f42f4a3443ad805e1ce4a1b9461075a1c5c62883850a2628fc09d8f3d1de63e6c0cf8ceca8c350dc01787390d7e008c28983bf0b4216f451f8ced197613f40cf84770c9217541508cf5108220fc6d593f1101a20942048029005a126429081b1014e396aa2fc22527e200a4a42545b833e2cf2a1bc02f004632a29bbcef30302075a94cc60126ee181a88dc1b70a41215e33587c5108e215c94c9168805f008c88d8737286e00bc67e54578f8a211c16c8689253308c494c402f805e50761ed87c6805f1cdc0178a3d033e33aa017c73719f2507435f913917c209d41cb87e10fc61f143a38299019a00bc675544d8c1210e2017c4fd005e166465c8479283e3322a0ec3cd17c100be27e866b04ea1bfc32482a1005e1a64350941ca87b19cc3718600a86f1cdc65354238ae2147aa0fc67904d5507637f883f108a21fc8d0862f0735506635f9418a82f119420f541182f20172a04c4fd08f21662017c477005d500637194a4a7f718dc32082c684d711f413545818cba36ac2c093f0a7f311e444b42f188fa0bc413553f3808200f415f53a589b211c4427448d891a1a329c6d3a5271a17aa2a8c6df0aa14fc66d58439271b119c20f4d7f8c9219146bf5385a2be1a3295cc6d725714e062098e1aa6f71a844275267a64e444289dc6711f0e12f416e44878166195c14f402fa2760a82011c02f00450ff61fe8486a27333e41868be08317062c9b4511b8e6e2b9a819c283066a0ee41da4e038772499a6ffc4790b3536163349138989f313c67e426b89e61362017c7370f8e0f645734023804600bc1358738917b1b2420988bd054313f482e426b85060ef433094750542380c35f85a11b0a37dc27e84771bfe0cd41da8887032a081c11285991bfa2104209864f04d537fe54c8e030a26324c1bc813b20660cf40a88dfea0670ed47018c9306f2144c54c8ef3027637fe1c28f3c89971d8c4069208854319841de82830e0a132c19a92670da60ed42d081951c4e081c112821f1bfe0a849ef9033024204bc1b686db06ea0e2c03d9365058a0bac88d8cf508e219148cc8df91b1213f42cc84131179466632293f0a06719840d5937b012e0bac16242a185060cd41da8e27043e144c8199369054137fe35f86c91bfd417623b8598a06701ec97793650589132e1de84cb233216d42d085bd270245c42898ef30c060e14819841f00fe4d9482e5381877a180c1c29380a3330ef430183850a260a0c1da83b3067a0f540a885bd23314daea5b80c4a3333e6c79e8fcb0366280a819cf3d20c6146482f44cb877a19842da85a10b7a16e481984cb0506389c2bb92ef2332144c779860320bb3cf47e58e85037228fa265c283058a4d94a6f80e7264e144c77986032046132c79e90651f96418c830830d062a01142ee803702ea46fc30c50338a260a0c1da833d02a20e143018f9b1e7a3f2c0d98a3e9ff707948e091ca9c4f521404b82c69c3719143059011177f2144344402f805e1ce245ed4050bb1181623e91668bbf144c2d2458187fa190a114c107019500be01780230e0a144c38b822906420a242da85a10e261c542c0833527be4e341da4581a17a51a419085130c06054c82e90631e7a0bac28c864320be0ff421242a187160db2114c7170a2608a40ca85b50b421c4c2de85b90c0a160454c8dfd1c4e36149a282a10056081c9fb45818a26192c18985df268a009c95080c927be16045498a9d14be2a3450c85c90c161bf423b866b2709177e2898ef31e6e40ec81c90371f7e00dc0be84550a3203e48198e1b084a109ca00903507ea4dac81e804b0bbe408c12a88bc8c0b2efc5e18bc7177a2e642eac6c90c8a182c27e841308ee1754a02859884531c5c9de85130b421c4c2de8605066a08a41da828913e6000a302c22d1c4e144c302831300063efc7cb8ffb02a23cdc0d98a93041628a242fc66b0d1118162899321177e2dac5e38a1717321914305813b06f2104c2ea885d10be20a43eb85210d460d2a017c0230c0a00bc39c53ed843a00c29e8c0b31cf900be0178ae8a78f4e849e3841ea2e300a48b8402f8b7216f42da85a1005e4f7c4f9832127a2069c0648581147d)) (q (ReplayFast.packedGroup 6 0x1efc37c895116da0c4c13985990f8e0f2c1f8815d276e18ac317834522d203e430a86eb03ee1d020aec08b01e206d40ae4273862618c43148479276e0d148b4821381ea18549244119802a004401186c50c8e1c2c45387490f8e538c5b64015802253a42448023002a04641098195230e08de33986e32a01084e36286470e16226c8c488a1104a228c42387bf09fa1664318862908f611e40fc8313276e0d148b480f50c16185437784eb29ee14720fccb5103eb1b8c95e411986fe0df41bc86c509fa191c38588a1104a53d4244889b2312228c42387c50df20be4186866b0c2a1bbc375868d0a3e04641398598833b196c2f441198cd613f4318862d08f611e408c401580461b14323870b114e1d2445088391c4a0054a7e8b7521562d4200ac2cb0642008c2448015061a191c362870b1146211c335868d05f218249b188a70e92226c8c487c509fa0b6c0ce88192209067626f861500461b14323870b114220e4712889b2312209427e84eb10361dc43fb94fb0b2640ac23d83850b6a16f420b83410a223f1429085750366024e08b813c802b19ac36286470e16226c8c484fd0b321654318862d08f611e48ab4011a9d2008c704801103ea0c541bf837d06f21b14323870b1136228c42382910912229c3a491890e06254433987c7079607e400a86890d1e18a486582130339005636284fd0c8e1c2c44d88a3108e22844a8837f06fa0de441294f50912229c3a4882d0df2182c30a86ef0dd6147428f8117012619cc37186090bfe10a430a860b0912191c37c82370d1a189c33487b725c2154c0ab87810ef61e743e78015082d08de3e383cb042703e41f8409380d21d3c3fd8093082d07e61bf837d06f21b1427e86470e16226c4518847114220e414884892312209418b827d1e3606747c3859308e218a49cd868717d6497c5f3419d8d8a191c38588a110723c6c27e882529ea228c42383330ae61bc428e851f0d3a113c208840b0d0e18ac334819d109616c20cec1170ee21e8c3d6813d042608dc0ce81f90e7d0cce2c886c50c8e1c2c45088391e3613f441294f511461d8c44d86f90e8201a48c887510e9e1d343e687fb0ee61e9c19986ed296a19a434081f70b96173420b8521022e04f40ce873c83ef1edc431811d03ee1ed2340c6f90b924d643db81f304190cce2c886c50c8e1c2c45088391e3620944518763113613f437c86f10a3a147c34c8117027a06742d8866910c61d5400a81f126b2105a13ec6c509fa53d432386f90c16185437786810e8201a428e87fb082e172c007801508f609f4431431586fe0df41bc86c509fa191c385889b1146211c450882529ea1f1437c82f9061a19ac30a86ef0dd61a3428f8273822e1b8c30486730c0208c433587c70fe60f2c02280ef04e61d3c049c5cb002a1e743db401180461b1427e86470e16226c4518847114220e40fa882529ea12248c48e251486522437986f70d3215cc2ba80111f0e164c314938f0d0e0c5418b84eb103625443a840118522008c36284fd0c8e1c2c450882529ea122445387491146211c3b1889b0df216443e383cb066619a49c7868710c60c5418b809312a21864034878504fa1fec008801503e206849ac841707de06cc29043338c8e1c0c49283330d1d24964928315062e52d43a0492592fe4f5449254898d8a191c38588a11072389444d918929123e1c97054898c121b14323870b114220e471284fd1146209445387491026164497086730dc61f1c2ff83cb08520fb433486170c2a53d418b868509860114a4480910ece1d943a887870aea147c08b8139034153d601b803b0a414b86a7a847d1931290e01186c50c8e1c2c45088391c4a226c451884703ea229c3a49189104a1f149b182f9061a19ac30486150d1a4b8424484fd0d8a3e1c2c9847b14860fcc07c81b309d61484a7bc81b0fee105a521ca4325a6291a970c333103312f43f9c6730dc61f1c30083cb25c10cce24494fe85b703e41f941f589121b14323870b1136462445088251146211c27e85990b2a18c423886290c5a11ec23c950503ea1b7c37586ed271e1a1c28e8317089e53ea0fac4fd09121b14323870b113646242cc86310c5218b423d84790232165423888a1107220b441288a3108e07d478d938f0d0e53dc37841f5891213f430586150dde53d428e851f082e1fcc3fe8779085e51ec2a9411986f21b14323870b1142209445188470f8a226c37c936305f20c3430a86ef0dd61a3428e851f0f6e105c08c87cf0ff20ccc40c81f509d603bc16d55058d8a1224323870b114220e445188471c4a455ca7a938f0d0e1bdca7bc3170ae653eaa7ac60929ed455e36286470e16228441c8e25104a228c42387c511361be49b182f9061a185430b868d0b62455c42587b70fee1ba420b851ca2af53ec2d880ef10960b6c3d681f5046938260119157032a40cc70483790ce61b8c1928ac09c13065427e91871c121b6ca7a86732a030c9455c54f5832a40cc36286470e16229c3a488a1104a228c42382f9061a1ba41f9851f036653d2704c195230e40cc14186c50c8e1c2c4538749113613f437c85132a022864a82832b067a1edc0a88385179204ec7045505a30e0edc1ec8ab8aa034eb418683eca2af53a401186c50c8e1c2c44d918909fa16642389156a9ff0fcc07c94faa9fb4eb49fe54fb89d6) (q (ReplayFast.packedGroup 6 0x55461ef81d8a43f487c3945419aaa216aca0c47a58cc21e92aacc67d2ab1556e33e92c28f3f468445a87e30e8e13fc2d487290c52166a108c5070b06551a0f7c1ef0f3e0842aabc5072aad556606f82fcaaaf160ca1552d788ee195c96b5555833e4172a30c19f28c1554e1c783c098df19b463755518cda16ac394554f8cda16b4394554d9d0a3f2c0da8f9aa4c349843f142b18dce19dc30042a385460ac4321554b8d121a1c30c86f0aa934b4c57655478dce159a2f4c6bf0bd155161378309090d432e36b90ca8a2320e435f85c90a21550e3ad919caa8319f495e45118a2221fa14ec26f06120a72a07c677281d54fe8a191e8a7d71afc20993ea875b182c1d64e098d7e38229fbc6470e150dc619a837102424fdaa9dc43b080d1bee37d852485f704ec3db953a850f0a1c17d4185830a059aa9ec2750f9527064e0839a8a231afc3058510a7d7182c9f590108c730eec8918639286954ee3e8834aaa731b748c555378cde54d643390ef23c14ade36983bb256d54ce33391e0aa6302840d852ab8dfa1c8445792ab11591f36138864b0f9954b61e58524aa57436c29245e989f617a2a94c0972a0554960a8802d00564f1a9a7c3d30cde09d49a743438c16191436e86bf116222bc37d87631072175c1a186f2a1fb147c87e85928df7182c2e486dd0df61afc45888af0ec620e4288887ea1eb037c33e91670c820bfa3e5c67108e6218a2e5c4790b9518b627e813b0d7e0cb40cf87cb0b3218c431690f50731548e06f81daaa3f18f4162541ba18a43c4a0d524fa5a6493ca155273a4e6208aa8ec8a5252d546e8d38f86a27f44fc386551984ea0e623e5c32d0d7e20fc4228747104a1f4c8d0851f06960e64376862f0f95494636f857109f620b441c854f24a23c6a86cc3cf21b1545684790930dde41a2a89c0b31d05543e37286b6aa1b527c3dc50e3a1c6475aa83c3790dba21d2a82c65729fd432e88d90ca86ab0d5435b5501a18a1ee2a7fc66d08e64d4a920c4410dce19d492054fd87a252d2942c6e7250945ce8b988aaa9f71494454948ca9ef16a491854e981be0aa2a71c5ab1f0d4aae43f917725551a9637d86a490fb1bfc3ee887ca9bb16a493154b58cde4542a44c89b218a1492a38c6670c8e46729f4d3e911353cc638b8f30a83343bc88251df879e1b7437d8379065a477ca0c87df8fbe51c2352d1df0d4a21fc8d09471915e506a8efc62f23bd51b60ed81d7013a0392983c66f07a24c1c8a85467a11e420428c8f4ea84719548ce540b811203a405c431f84b20c7a39dc07f0e754dee1ec873091270de441747f38fe60eda415c4fb0ae220aa43ec79d10f920ae35f83790276147c41588290fae224c9bd53fd87b652929f6c0a128cd4e3e2048daaa6f751b437a534b877a49b2970c841108a1efc3c891a129791f561bc87d4a57f19cc2ff52bd8cc24afa42fc30d10bd497e2328426a34b1b9481551578d9e19642f8513b861a44ea3ffc3790ffd44ee335868ca237010c02085f0a1974fb49c650ab8dca158a815c67b28e13f161bc8c3e9c1313eca114be7a97a2e022a8c4fb0aa12f2e8708413281517a62b88f1b0bd21472521c3eb1f3525fe1378307090d2546a5b80c89033226c8c482a109fa228441288a3101a2062492c5730aea145a40cd11b25d91fee878879c8fef116402e47f385060f223e6d37b07311ebe27e819f0b311e7631786a107251d5627084c28e9f16f47ee473f8272017217dc23d05f51bde1db83b3066a0f22375c65b09611a3e2e984168d03104c1fc45e98c1210242f4460589e6181230ac28907aa0eca16fc3352725008e1ea93a68023008c38380110e710056024804505bd00460118011002a4eb430a8ce68c4f11cc42746158d8a1c3444d847b1471172e338884e802b008c0088015275a172a2e6d32b02f653722e5c6c50c8e1c2c44d8a3b08f633a200ad3ad002914560cf94088a231bc428a9010802b008c00a8010846b09c4189926f26964eda00ac7c70d8a191c385889b002a0f6c4fd847b15bd005636286470e16226c00a823517b211ee878918909fa067ca4e42358d8a191c38588a70e92226c87888a1104a228c42391a504ea0c3417c839307e20fb437786a3034706cc28f401594321b14323870b113643c445188470f8a005413a830d0cd6532498c82f905b20e4c0488617065e0cc40d182350f5e1e2a208c05100a6181a205c64105850cce11987af0efd005636286470e16228441284fd29ea226c8c490f1114e1d2445188470f8a00543348275061a44ec3464015861a19aca64931905f20fc41f6804501d64cac30a861706fe4a42008c0111946004400a87c6862b0de471242db97960c1c5b441f988ee125a00ac3d915c5004600880151949046636b8474802b1f1c1ec8ae48023008c0088015193e191c08c88a3255104661ba8379023207e213ec60b19c9046608c88a303ed046642381191c063122139cc9709c232620fcc1f90f8e0f2c395872d10ae2dda08cc3d717b231249b183350772488467240158022008c64f864702324eb40fb88a3108e00540fcc6e3257a2f620fbc647255104669f088a70e924eb49fe83ed061a07e200ad36305f218244178c4908723392008c02329d21224008801502320dfc1be83790d8a13f4323870b11422094a7a88a70e92226c8c488a3108e) (ReplayFast.packedGroup 6 0x1ae43558f8723a616ac902922d27260654ae18cb50c0a3312916c2310e121ae47c38bdca40b08c438486b91f0e328a8e9c6b90e1208c46738f878c9a182c8f48deb8cce1b7445188a11136211c41c90c50d121bcc1f285249ba352348e992cc9b2b08c436e87091b2a48126e2c60b28c53656a9f94fc982f56fc11887250e121b4c36c8deb1b8a16ac6ca8b270c0a374460b4deb9bd61ae436c82310dba1c243268f87245a380492a83cb07a22fa46098e030c1650bc5ab52558e1208c436e953f22a148b61e78e0123393e1e36c87250c0a33342d58cbc8e4b08c47c387090e4a54fca9c47258e4a1b646684c238c2609349ac472584621b747c3922d0e4219bc33692630e4a308c660860517b148b6384953f1f0f4604118872518461c2436986a9240a2f847c389d719f13e1e36e85710c0a33846758cc92b7a22b48bb8f86a40b08c4369870926de33e27c3c56f285633247c38ceaa3031b4c36c8cd4a283462492a4dd5a1de56f2392c7250da61b6466a82310e4a1b7438486d3197233ac45594f722e620fc670866d1072493c66447258462308c36e87090db21aac3928dd5228232b49439155032a53f49c98bd4a283375436c8ccc9bab1c9411886dd24c632c411886dd24c61ae4384864d259a4ad4451889b079620348628e030e4218a45bb919714691c9638482310e4a193436e86d90d7237549318c9e8e4b1b743924dd58dba1c7c9b992b4984745046ea4c0b98164ac46115141846237ac36e926315bd1c968f4889b218a0f3c3924e018cce19bc6094dd1a6de37424ebc6dd2a724c5c91e49b393ae4b4c4d94deb8db22b6a6f2c8a123d137563698ae69b0f06b49b28283058936060839364978b1c9c392862b265d2a5613a85ca90af13f420985208c03104ca0192ba846308c4674429589ce126c079868c846348b438486d30db21a9cadd82951baa38043228667152a37ac37085a923c245cc4588d870f8a211c33a8d81187648141e8885f10ae18245e28601230208c48a08d4e9b031b4c3028b48952b1b4c14a86d91baa56ec4e08a952562361a54ac4fd0e121ae435488c30ade50aa4e0c60925a50a56916870906821ae432695c123d253744e08a95052a32da54acd810826206454a49c193824ac4add49c1a45a5704a6e870923d2226c87890c52312228c27e864d2b7617241a086b90d4e3794ae28667165e181461083d1138234d433a885723022ed2a6ec6e129b957166f282951add570636c8cd2aabf54d46de49c187a6557c8a887270d3a16444e055bba45a1c24add86d319f956ee326917b198d49463338726a2b7004439747a9a2b6475214ac8a1104a228c406876309fa193437c841329b24aec87092ed0a4214740f8860f0c1a0a540bc820d0f5215fa916ccff0db2496c0088cd28e131b5c3848cf0980f44c438647098db21b5c6679251113643144508839245a571436e95bb0dae570493187090b52301c92794fd1839493e35c86a9249d5706928889b218a48b4ae286dd0dae5702603d4fd180d5706a7e8c26a4a356ec35c870ca45b571436e95bb0dae48b4ae08cc2a45b56ecae286d7245a336c92888a1259a32cc3028ae0a4a31a9c33b92510b523392916d5c50dba56ec36b86b90d524ac4a1592d3196615bc304922d25995716ae295c98022496aae3c46104c61872893c675224d571636b8cf4a533133c10f9298ab870a8489892ccab831c2467255bf8da61b642d255bd8cda16ac39047618b521d8443355bb8da61b5c67940e181c2222299cc6dd267254e2adcc6690cd63032adbcd911b26182c6c755b59146211c17c55b38e3e0042a02c8ab280a4aeaad8c30d1b0956be329869b0d22469c88355ad82160ca28add15b227556ae1bc83eca9cb11aca7255a988ee48eaad3c3790d821bca447c6570166223aad2c3131b09568e370918aa38b169c8e255a18e8647a2acfc4790cda48eaacec6dd0e41566e2098f568bd71b542f555998e861c3a9cfc50f03611eb63be87ad273d565e04480ceab2b0acc0a15593891253caac8d0571e761464824558f9fd63fcc28c8f2aab1b11dc32b80b3092e113c976511583124452ac5c3e920d556262ac84d6ab0f00a401393c6ab0b43842099402912b1c5c80147d78fae2254712558381924e1c14783b4ab03009403d814aa99713fc2d391048697532c1a5457b93da15eaabfc477109d090e92383ee83df090c0f7557d88a61a3a9b7c3d126dd162607785888bbb03bc2ee40138892004a903c06d240d553e370954ea5771b2495d47318dca1cc2966c6c523a94af638092bca1c31b248704d7f8c8e35fa328c65125994b061de92c0a36b01348da557ba21a021c02684d6a2df1c148b7557980fa1872abbcb03166a43ec5585575972a1e946305573827612aa95fc6e3257d18be41f884510fe46843178398aae31b94889c72f22261cc2ab7c6730dc6133c3004499a48a12622a9c04b008e154aab6c4fd09f6378288dc65922351d2e3a58392aad7037c87955698812182490b535d822a4d72ab3c275072536163248d84aacb2ef43d28c8ca71302cc9c4442187f61082965c7dd22ee4b2aab1c6d5135d55863338686a667222c99988889dff05cc77f52cba596166a115c1fb0455189e3298626aabf1bfc3378275109d1ea640387a8a47b1af491e555d90721f7aaa0c7012a81)))) (q (q (ReplayFast.packedGroup 6 0x248248cc0410086276c36a85f10cba24624edc59f2ba2227447489db1bd6279aae9c9ef0c1627d2ae8c98f113a167c4f189f722fa26b4ae8955713a55746ad4866719ed470e33395a8931f16744a9464d8b3e26544cf92b30c9a26448bd9557131d42de0239218a0ef00f40218ead214e123c85b49d9866a1c224a6c11d0da22532474c9db0c1627621c4c07500ee0e2483b489d913a23a44bb4f8f8b92470a474c8e9007e010c9ce902b0d4e1ab42da853e9cdf3c9c73781b71f1d1cbe2da872eaa3725bc908c379127514f629e85949e7f1b14323951a9e1f104c0598e7e913b22744bb490586f241a2479ce471e4206d478748c982f63cfa44ed211113a006c00c81b0913b574444e939d11e5227644e939d1209227603a8079113a163401f803d12ba15c47d78f5b1d5206dc46455d1802225624c6c98322362632ae7c965223625ca908c95912ee0f5c0089210a8eb0ef4a3a535f811203a49af9596ab9b26442d48994ab97104c86a511b8d9e446aa3ac27f0cc251d2181c051009a190431d8302aafb23e42d688ee841f174c107957c8843116c21055c5834a0cf49c955c181de056aadfd3132b7704741b045358e021c141e245278a4e14d435b559d854e4992aa5c2b30791550e1fb842c86670ccc0ab519188924642a9fc44d23210ba608082e8aa7b1d348dd94d7836a53baa4dc44b06cd51e61349192a35f115427591af0af1518e08d8efea8b709a488f43ad8c8a0eb29aec16d26b9504629c8e1c902f13ec29040d189d6034440b4165830605929afd35f016915a602780530ad1500ea3c9102a45f46eca3942e985d248ba9d5c3a107894dc6323864d1bf94d66a2d8a02a69b0d744a55337830607aa997c24723214c266df8d970b4e371a967d2cf1ba52ff608e8bfd07194bde323917aa5971aec98352c78caa4aa214bd05320160a5c75347f38fe60ec22e2c6350b893ede73b81b91f6d4ae6183831312694ad62338004a56713fc99b50a99dee12fc85450ada16a42b425c8efca54f19b4ace52878ce61b8c208527188f248ea6f5c6470d7637ac95452698082535a930c45f1282156c0168442a33f09bc8cf52558caa0f4498594b48437197410d92c6a49f013c029856ca38f12f48e344c787d241ea22ec45d224213e426386428863014c218523781664984937522d8cde1f6a910c45d09f1474e1c2906aa33b0eec9b842fb8dfa13f436682faa31f1b3497b4e8d8e864a5a3cfc1b91d190e6e2d484ff0f3e4b2c1cd88ad0c561ca28c0c89b23124172880c4ff220937fe27f8dfe8fbf1f4c3ef50d189f61b843524de5890a036c26e4dd1879e16a437084ff033e166c3cf949a9b8b067c9384a9581ea50423a5c64b0e96504a3fdc6ff0e16228c44d87fb15291886880839889371a7c34986990d421882249c49b0c46124a0fcc65303f11f6e3ed8dc50d2e4d326e2d1510d221f6a5e2c747116621148d083cf1789365619d828d076d030ea5b80c29ae313fc2d490d08f4311e43d04d5f8d9a04ec1a64c2382a23bcc9844c178ca64a9a550c3b920660cd495c922121be062a445d2690b2d1ec633783d10e511d6e351869b0d2a0f3c3ad95430f621c2a392c1d7013a076a384c11d00ee010401f807527551b661898aa08a9f1c5c81c442f84e252c2118c54f231e10bc9d18156823b08c4392801124b60472118d181023a08c438486d90d4e222c8158ada91171934954888b19a1302e351859a9117182c451884705f22f5208ec11d0db21c9466b47b58cd23712369c6ff2a7915d62eb82930d11144631a84d4872307c4106411d8e4a33ec369870911161c243698de50e121b4c8f486b90e12302c369864d103e175c11890110076305c6e886f90e4a1724451889b2312357c28886f303e6308c60b870904621b4c6e8864d0df2302c39285c906821ae44bc8cbb19da04749588cca823b1bc42ba88470cd211e4a04954b109e04741c887b49abf226c8c488a3108e1be434d8cbb2562332c676866908f21a244278599052606545c09033147e34de0cf8ca8982f1c9460b8ce28da71b4c3928d00982f1c943698d010e1208c46058f1b111756844454c0b84621c24305872519f52ff635486a70b0e057c2b34bf18dbe48da18fc10105ce0c7a12bc1c304ad224620986dd0cce182c808938110aa1d8c862889122a20f9437948c38dba302a392c2310e4a1c2436986b915ce3e1c57147258e4a2ff411888c30e1219345f886dd0d720f3c8f4919d114219b441c924f19811c965fe88c30e122fc460b87250b5647a444d8d37079e11ec5174d3784621b7438491e9114220e49274d0f879e46725fec23111861c2435c8bfd1f0e33725fecbf10e4a16a41e78bfc98174acc91e4bfd8462230c384864d0dba1ae48ce866719cd230e39286d317fa16a4670872517fa16ac3698cc911864ac465c48c38e4a16ac36988c319912fc65f891d317fb1b4c6754bf1a3a6365439286d30b5616a45f88d0f1a6e302c5fe4d378e4a16a42d586d70da61aa469b8605199134de1ea82891abe35c48a4885925a650ac12c92d09a1f474c39285ab0da6332468788c3982e13f446187089a1f474c39285a90da633825f8cc170e4a16a42d584fd0e121b4c5f88d1d1a6e181468788c38d721aa4969942b0c1215bc4615205983616b460251d38462365460b87250e12) (ReplayFast.packedGroup 6 0x1b1c37c867100e601e437d848909f2224400c801b01ca01047098ecd11fe4754451889b0c4e1b4c16a898507b2401a166c07300f21bec24484f91122006400d80e5061e0074020807709c20b3444a8e131c2a3b34484889d200e52847fc832705a23ff244ec64905a60b546c287cb10d9225644a801b00e600fc03b8327061a3ce244ac93b003601cc03b8347112a0c9c1869026912b01d403b838c859b192449d86f90d8e1c2c27086490ce211cc03980790df6122427c88911146226c40988470d1a1a1c30482cd098610a495f42cd89c2192400d801d00ee0b3416887cb047e385a37dc6fb112300cc4bb46fb92d21bec00d830d12451bee187897312d224ec00d8277114e1d2437d893706f20fb41e594008df724ec13b88a70e92228c423864700ee01d41c6801b00e60c9c259803f007a010c17c913b08ae546c79a90251cf60fcc0dc848f02ea1e6a378c3c527e51ae627f8598871306e40d98e56864708fca1e430fa2360c3c019807700ea01cc03c86f113e10c3e88d801b00ea01cc03b8079061e24dc460861d064616844934323803624d449883230b3e24aa191c60b0c8a00fc02185d52b0a104c0db8f54861f1ae4472830f007e010c2cf89bf06460e244a4813b0b42566c4ce43238d72239467b859f137e01dc00d80730646247c18486fb0b42267237dc03d00863c3a35cc01b00e601dc19386bd0d720c3418386fa8c671bf431946fb8082238c48e838922da167c4a38985137a0de4ab946f1861e496a35cc30f2236167c2d086f100ee01e430e86b9137a104c4cd46f1861e010c82446b98c16416a187c0330e6e00442cf89c480671ae488d830f12de1b7444888b1115a22d43df87dd0e920f4401989eb0df61bc44c2838904ea2474937935111c51bee019896f003601cc03b83270d720c3c020916d123a541c37d8946806725bc00d807300ee0c9c35c911b061e00cc020936f112a26348b6891b2a0e1bec4a14895861e25bc9b783d10dba224445a8749115a1f7445887bf0d72446c3ff89430712246c11a88e0912353f418746fb87764d22378c6dd061e261432689468d8706dc7cc46b9806625ca32dc11d21d11936196934e8713006c0398077077e0c9c9f9430b8cc6191c01e804100860afc9fd83050962137c180c30127ed00ce00d8923006625a4323830b129d00ce01983890cb6139432689148cb71ae436286c30cb626e2326c969061e0c2413783890c8e199c01e804307a248741a294231146137c36d93c128ad139600d8073007a010403b866305060c9c1614389861e0f444b4838912a625bca4492cc871300cc4ac430f8036248a185c3d30df500ce18588b7006625a4333859d132a2644ae686e110790c2e01986d50b3a26743268998806725a4019830b0d724fda185c03312d2199c18595a927ee1aec4f1430b916e475435d89d2806725a444d90c500661ae434888b722a60f444b48667003624b4ad489308067224436a8895114220e445188470a2625a43238667003600cc49889e311720e2447486dd0a821a2434386f10de60c2c18784e502fe0d9a44ac9690cce56a48be895d2aae2552448c89b218a25a433388b711210e2644d90c512d2199c1c4489191220e261c489c8912325a433395a912b91bee13a922c8cb70104021865b0be117b633386888a7b199c8b443c38cae465a1c4d1e112c1006e4b4807700ea0e2c44e801b12de0e2435d921d11360a44383871f00e6199c18987390652527c817894f13b248421c4c91512d209fc44e801b12de1aec01e80410086199c323838905860c149fb88a3108e1a24304860b0bda25921c4c89d003625bc35d865d1f0e259200dc01b113a00f402083c3071225cc38086fb137e267448f827f288a51d44f183bf27aa23944c484fd129226b40cf83cf065a16ac29e46fb871225cc37d947512291bee00d897322360f0c1c488910df622541bc807700ea0e3401f8079130626044c2861d119e182c09d8f40912b22748ef89588df7446c44e803d0082250c489893f04fe198c1619475128e0c1437d893c912325cc1c49349077e245237dc3cf1d9d0e264b995cf071201dc03a86fb06820e34105804111220de4800489180820de444a43898df6082c00d803f008226fc1c488e502763cc237dc96f0df64d2449d46fb8df624ec1dd894e8df70a4400d955312b22274384832b079e1bec4b44389937e00fc02083891e590f0e4b9911b12ca25bc1e1889d0d9222444b443c3803625621c4c13b11c9006e00d95d111b604744c783890522167c03a8077071a0f0c908803d008641a482f8e850b72123c830401b91b6047435583890522167c1e482890036006491294830769236e44e95d1116e236c4b092b312b9236e2cf8972916f00fc02185070b0614fa1c4c59f2ba2263c44e871f00ee01e448c89db0e7218741c488b72ba645f495989ca916f00fc01e804320ee3ab47af85b30b7642ec29f8ff70b52141c0dc88da871301dc03c889d2ba2167c4ed898f1232187438f8739023a22dc4a695d306f20e2245bc6b9113a1b74289917d23aa4acc4508839116e272e4e5860b139a4b4c4d549cb9352555c4e548b7823a1ae401f803d006601040219077214e3ab48068f5f0de21bcc2dd8451049a0d1c0bc8ff7116e03c41b349db8082010c2f086d50be2182432e891d1bd6)) (q (ReplayFast.packedGroup 6 0x27360cf95349397067c3d049c9a98653140d849c584e2195c319479f8f3e3d120d1c6bf0345270e3629272937f09d41e98396937b4fa496449b9867a06941d8436b8d7a207c41c85d70de6081c1ba836a9363104c90692ba847f45fc11f448d8cce09c418983cf293e266c9a9886d091926b6366832d21a1098e131826906dd26ae32b914e93530cb47c749a1879e454486d92f0907b4cd464786cd1b9509861328261057d1eb60b9857f239e01d2348c0f52a2d18ee31b863b094252dca81461f86260c1c5fd402fa31e04ec01743338e1e1c3430f869110790036420884523421f32005c2450f5a1d9c067800b001a0cca4cfc1d7267607524cec19f24dd0e563518394933709c433383132a1a4eda4ccd4af28111fee1e687fa932b067c89f485f88ee50cc8ea45cd833e126a25ac2750cd60c3432394570fc2228cab3869727ed0b661e682d8893753248d08043114e1a5438642d9893609d437c86470cd60c3438788a31136229c3e28847109e43c43a4829905b244ec42f94c907e20fb407784b5049217324c8c6fd2afd11fe23f8406931f0324065802525b1263601a803b1d463a1c3778ea0931300d401c803b006e38fc2568f2e853b192c14e49778ca625da4c2c5a7107922161e79151115a1f743a1870d0d2e22124b9c4e10f510d3601c80370699126601a803b08ee192424c89729307527c3dc88e0892b00d401d84730c92138424a498183ce07a40434977806a00ec976497389fa53d24b7c70f2262532a1a6c8250fa653d4351834c8863197414183b9206608945508e26853b00d401c829c803300642184969803255ea4b2c0192509258600c92b692bb006499844238032108a26dc01909b51d4e00c87528a030064280495980324d1a4aac01921d5254e00c931e929f0064861494d803245ba4a4c0192405101600c840490d300644344947803246124a1c01922e9142600c8508927f006488b493d80324432443c019110d00c600c8030810f006404347618cde1d8249dd037206a12e476c49398e06543a49bd4870e391ea632987a891d319ac474489d80962272107c24f041d24d60c695be87371b841cd49318d7e3e1a340c64f0d011ed632287b4925b1c7c8ad47618dc21d82185c4e1061524ae02295c092531afc95249278e3e572242bc6c910ad248e32795848c03193c30049218d9a524a45ec64f1179247e223954280e71214039491d8a1a54ea48dc6672b7124660749596922b047493f4475823a11d21b5c11d06d50db608e836c9227070ca204911823a44b23e6c6ff0f99242635e8bca85e319f417848ff823a4d12474c64b2619239632e945e91c71b9c893489f823a227a1b8c11d06e118b637e862c8b971bf42e547d58d821f52470c64b2825236e37e94d88daf1b5c9c648cf80a249da460c64929b522e600c846d04ce46e245bc1c123dd22a608e949882870abc0a1489d81f246421b1c48f06c522560b681150a96003c9f148919fc20f9c8344873aa7222a480847e39ef612e47be436f823a0dba3a2c11d0a761d123e5c0952a051ef600c94e48f67152c90a4527831a149cadf442d806a54f2007c7691002475c007842c8e1319143238cf28df709841af943b1fd11bc624483f5083d19c607880f91d4d189e2f780c5056e52da0d4c127039e06a2311c705066a50e22b6c0df0cfa0f5491944e5803219f437384410c0e55ac6f2823d230a430c0b0856c89831aec3628dc2871b16b4595436381e2535a191c44f08ae4282187c5ad13ad0c2e239866909810b560bf80fb06cd0b367a781b91d2d0a2e014802d03610a161428fe507ca3f42142c3eb2b150376228841480f3198c14280bf058501de00c86af0d6a493ca9d803080eb05cc0ac40738516037405240438fc646843a388a70b32188c38740419dc20b4480b403f9d8a3ee41688fbc80671f9482e401d8d8a469c411401b8c6a18f416340198036248c00c8033129d006600e8019079a25bc35d870906561eccab3403dab3221ba019c9d90031007618789728033006c00e8077112200f400d807300ee0c9c00c893b006601d4020803f0086266c03c891d0f7a4ae44f5838d19ee0d8c1bc82cd1379010e01f801b00e601dc193801912760c3c019807500820c34021899f00f224843de89ef06c60e344fb89c306f20b36008902e80f3006c0398077064e0c3c27286f0808756d413b403f8036006437d893b061e24e449a8929124e1b1c334942f122213941e2830a803300fc37d801b003224a44d5866b061e26c4329893b006601040218277061a228c42386890c1200444d689a126c617844d4403fa4b6224200cc8910036006449a84e10cd20c3c49c86531276007403b8c171146211c343803d8c120c8a00cc01907961f1c4484019859a00fc18789f50ca6224449d803d008621cc4c28019097a23fc1ec8e9b091e425200cc01900e6006c37d80e500f222441ec88fe80f300f40218eef091e38da01fc2cd127601cc03c86fb091213e400c801b01ca01d401f80770c4e0b54758834707063b9216ac2cd061e27d4329893b0d8e1be403980790df6122427c88ff0ce20b4c16a88950f96226c8ea4895803601cc03b83271c3d19c618789f50ca601cc03c86fb091213e4448893b007e00f4439898507b2238c74c90991ea206e42de8fe28c4f0c3c4fa86531276) (q (ReplayFast.packedGroup 6 0x13525acc05503ad08861108ff693770c341898b58822304444dd431b863a0c6c043474b86d21d2c1b6420383fe0cfc10182c0824b1214092420180a652e421e8200a15b19143258b789d773aec9dd50a98b6a496a833d0671f913ac675890a92159442e1e383c505720dba07dc0ef01f63b7a7f8d36503a903ce07980f520a53b6e0798eda859b0b347f04f8d9fe2417a7c1d1e31dc23e0c78b4f2587b24dec39986af25b93c46323864914b90c0632383009cdb05d40bd8f429cb30e3c0d04e459cb206d40d98e449cbb4f6c0ea4e4b9c963c4472e8f8c9c9739b472e81b51c9539b67368f24a1e7477498c49bb9376021a875c38510293fc675681b9215d38f607580f11c7938d607a80fb01de38d27acc1b91d053a9e7f88ea703723d6284ac1b31f513c7633182ab0c850e261c48f1ca0ef417c4ec907703664252874cfc907ce40ba873c1b71d2d434633182c49f0706e47314f7f9f063db43428f7ea1871a1484f4ec38cc60a041614ea39d863a8a80fd053203e41c47bf8ef7001703b40054f4d83663d32756ce831d5a1a1475350bb8d5e04c2857cf3b1ebe1a147ac50a7818a0af4a5b50a3856608a2850c30d0531425679d86851ebd41fe79583eb1e8541de4ec905f03663d62833cf3b03663e6282fd10b1f91027699e91eb0356251c04e44819f7e120479b50519dc619e426c91ed090a032281ac71f2069002e0b8800a890306e473e40a589020292823c3352b053c2e39281b103ad3a5613493949c873a547ef43899e160e240da8e429cbb06cc0dc8e5ca00f0f947df4ef5a00e3f7a4dcd44b13723bd2809c703025e404c9f6504389b60db281ed38b09b140de0c69368a06b004456d4085810a40d273fc03b006a39fa81ac0810b1940b615a91e49e1b191c4b74f0b87123c2a72cce5903723c3274ace9503723d327fec52706ae3ff2813cf3707d63cf2812c267179540661f58e849f7b3ef47ec5017825e0e84a984fb99f72419a809c3d90355403e7a381b31f41403698d8368a00f3efc3428fd8a00318dc94646358c6a547a77cc3d903b53a7e77c8e9e9cdb06dc7364ffd831a488a01ec03d0d193fe6a7381da96bf0c4c5af4ff78daa4ee25a7c313061a2d3a205c63708153ed60188509080d3d967da8f209e03061ca734e49806e00ec01a8e489ccf399c7fb4e9f9eca3c040b88f1e9cff3a7c73f4e6781ee399a7fbce6701f603cc7364e3f806e00e401a8e3e9fd30ea435b409d813a13620f7c34703dd0c8e2248322881b03e4023816f02b6103279ac0fd012a3cd49ab4373a8a2558c1b94eb5808e3ad27decfbd20c11b6618686d8840308040184f69808e3da2761c0f71d853f8e17183209d473a8c7614ef982ea3be27e0c7030e563d161ce86b69d4703ec7a24e9f9d461a1474f445388a6113c22b90469f7b0fac81b4fb9a8de40f27b4c04b00923da275ac049008a3ad2028c05104b2021a7dacfcb068e3ed27d9c17702f241ca739c0f501d23bda464cde3119119c633880f51ce53e3e04491ca9ecb05dc0ba816d1ec91dce3b9875f2a2d2f2e0268bca86c73e6474183632091114e828845320853c0e22b8449215d3b6e07480f51db53b263bc947a9d033b7c20c904c9ccf399c07880f91d01399e73380f51f8138e64a390f29c6738e476480f501de38ca764ce6d01d23b2271cc0f101f203ac71c4ef982f605bc7814ec39df23b0c76d4f8784be09941b74f7d8c8e1aec8ae4b5b86260c345ad4b5f861a2d7a5aac313061a2d527bdc30d16a53d5683883eb1fe13d4635d885e9e8b03b47644f4180a6116c0434f39823646da79ad02b01c93cc6025953e9e5f0fec01840bb90d64c0405d491f897210649e9891e86b304741ac86b69d8301240228ec09e5b3cb47978253048a4062797cf2d201e09248164f2d848e095412890129e1f15248e493a308653bd694d80309ddf19d438283af12b21abc2084ee589c2395a479ce5b11e5002e168800a9dc306d40d98e50912b12fc44a4ecd889212dc44a4ec59d52123c8514eb1a15a12f425b8ef49d4309341288ffe8d871b0c7414e9b84964a424c1c26712791d2e51c8ea10e96081c74d8667140a09c44c14ea18e96081c74c8225147228dc51d85250d7a182c32293e48e9728fc3a587370f491d2e51c82071d363a641958a0504e21d2a74dc33514553a6619a8a2b0d5e27ec74383cd20562862743c3cf147d39ee3708a329ceb0c4c5ab4e57916238de3248847101a1244ab486869c3f1b3497547bd831e04343de4e1784fe385632e86428fb709c43ed4355823a0d52709c677257937960cf8f8a83fb07f41134de382f205f40bf8f1e9bbf11640be83668beb12b49b242a382fa377a0fdc1fb0bea014423385e311020a8c4a194be8667450444d83329b97104c5bc4c9189c2223a1cdcde321f635ca0abc19f0735005e00b8156915716a44554c8f833e2bda637d35915f9305e100860692d34db44b44bcb8202021a3e6c66718dd1a0e059864b04e211dca3f819f1082211440687bf2342125c24386830f992a86028825d010d27de7ae81b31fe927d636490e7054127c627b84f5010d137631b8635009a014c26e49ef8d921b3464849eb8b5216ac531479f8f3e3f4a4f3ce931e9606e47ee49e3a0fe3d2c28c908c93b7151c3d649d99f323eb43428fb293a700ec01c80351ce9) (ReplayFast.packedGroup 6 0x1aec9fb88a30f8a0f34335895b17bd257e4e88cf68087010c96f889b231239a4673895f12c60b645ec404397a209d41e68043196125b64b68cf692eb353c67d8d4f1952353c3cb8ce30c8e25d43028ced1976067c27f91810e1d25d65f1897513d1353e6a78ca30d42339a841c12703613dc61e88bce9ba32f3c64d85711c1224a478d923d027610243048ca1187e36ac9568b6d2a8a325a6a7cd4f193a430c6d0c66723c2327a6a7cd4f0dc20f3c9864d4f8d423362605c6dd0dc234d2603c6c50d7634a25f5c6e10b520cce27f833297c32f84a7e8bea97c31b848f091ca978b1aec36f832d25b24a5a4f4c275079a010c6fb89e905b10e5e0f181e12491010e27f819f00860e5a43dcbc518161c9a350c19f0eb60f3c021887b22620e52317c69f0d321a843178598834715c427d81a293ab0f4c90849858fc245e23cbc9850f2e329ca0e8ce10f8e0f2c5f0827519d6332427f819f180d1e5e4c28797193a3374a0e8d4e93a327544e882d91841353e33986e3096a2f5a6a5cddb0b9a307a5efc30d002a0b623cbc79717be34f467b8d4b1a312f7e3238c9912de327a3cbc98517be33dc662879719cd2f7ea0e86730dc6191c6a7896f096a2f624b6c96d12e20b645ef4d4f896a2f4a6a5d4cb0e8e22949794d41a10a420c2a38f709a3b43bca9c4985930a338c6708cbf0fda33624c2c9851a3a3402369d0f1079a1e743694d1d9a3a347c6a6864712de350a68ecccb1a3a37dc67b87978b4e1aec3cb4d1d8c8e25bc6764985930a368468e8d4b1a9e16b4a9c88ad22ee532c6a04da19b422f146e88cea930b4c644c286470cce4c2c8f091651a2d261668c89851a794c661e786e1035e4c346d3866d11094c368619152a5d7169c6ff52dd88122ef46f986092ac54b6644d918911421be427f9460a59b13fc0cf85a724ee37fa927cced199633d492794caa4a719b42d69252930b1b843368984a57b191c9fa896f1136332c8629532a5730c4c01e44b5879a12d2603c5a727f11e5e6038796a54b067c1cac39529391e5e0cf87970b29165e27f85a7254a44122cac70b113646240cf85970b2a18c43518620a56f08f44ac52a58e8e547294dc33507764f7cac183211cf94a66ad2887722c54a460598eab0e2e3a4a068c0ef01a11946305865090f3423c7bb854721211eee43788790fba1eec946c74904694a1627d91c8a4ff13fc3178866a4ef0cb4360862f8dfe18ba6ffc19f1bfd39a627f9554937f0f4ca9589be9c8b39147345273ab8a052a8f3c4811fa61e7a7efc32b06dd3e9e1ef914a9e9b3e9c7a68fde9dc33b848f34897879a225a8e4c6cd2391493e3a388a523d142567a790951fc1491638b88f29487409c0d98a42a3ef47dc7e45233877a4c424a2c0df246500be196802f25e11c9e1e789450e4d1ec63d8950112fd4846908954ea46719f418d92c2a45b0f3ca0c511d83024392169c2d307bd3f761e283c7066e08641b74f89a23a442a4fbc9f71f613c7e8328fdc9cd33c7c73481b71f11485638b89e6a423436c4df4fd387d23f4a906cf571f91480e7f090950a623d3a4ecc9d920be06d47564ff99ff20762368c6d10e3947e67428f3d036e3e6a861c6472615429e86190409e3b3c7485380ca9e3b12bc78e5065a0ca0fac81d4f678a8e150c7b35159a2b22ae2803c37915c90afe1ac82be9c8f00dc01a8e46844310841108f40827b05e409e4fd39fa6401c7e544c7898e40fa80cd0191cf9290e5218f96a3db045477f51c1a3824caa42cc32b06d907f6a2881fd10b147960849364a3c701fcabc51dd8d7a1bca8e8c66722e5473ea7e8be8a39753f45f651c9865a21f2640cc8123be37728dccd6d091a2ec24d4c6ff13513e463339534902f491440b48658b9219144324f858d820cb41e786a49e533b8c06485ef0136136278acf5d1d5606e47fa4e719f623aac0db8f5c9cc30f447c294fc9c9f393c7948e71036e3e42727ce611e2a06d47274e61837206cc7304ffdab123ff28dbc6dd079e0cb4aae90cc847308e417e51a786f2310a8cbc04d00a6135a87ec4fd21f946461ec8730a30b076c1d081d4a2f30f34ab347eda2f21c3444d9189218a1fb28bfc3cf07a22fba7accf591e8545d633b93ec9e8b10ec0184ed58a6a3d141e2471185d60b9430342e18c8e1c42169c2e105d6190a01ec64700790b3e8fc82cf05a63b528b7c33b066e0f027fdcf531d3a06dc7d546c38d863cea1aac0911ff507fe1aa81fe9eb306e47454f579eb23cea752cea503723d5a359d1d109ad149e3598526a2d703ac0f24ffb81f23fea359c6ab0d65457612c916a919305d4464434d8d9a0d32246c64909190e362d5838c925b1b944964ebb82da4f0a31fc1051d7518ee31f863a923b120c48e42318d4608c24a6c66b28ad0ea61d4894ca2b7089494c42958c920a52216c0f1085901061f58040a187430c84c5159879a2b528a7c08709b6098a78ed4b71e3944fe0ed83ff024e00c2886c3a107bd440e1df8ee2a1d318f426c4285850a43a48204ffd8aaa135a48cc86b0ef61dfc8dd876928160c2448c477381ea1dca78ecf1d22051446886840b0a211ace3598ffca25b427483a83e520b1449e1e88bd095072a0c4f58a650b5a29e2541ca83151a169c535511ba7ce446c2d585a91b3d446e6d485ad1bb9445e8a991590bd9443620582c30c7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35e4138831309290c5e9848dc71b7e2ebc6b584ff1921065e6d68d971ac21a0c5d24017802e065c65f866d0f82376a0cbc017032e16b48b288ad22ee37fc6734197879e0cba00bc157002e065c19883170f2e168433391b90aa213f491643178662199c18b9165079e1f0445888ad116a2ea43df87dd25190cc633385cd0dc218ba0cbc667059609fc1df87a50b4216d447283310916065c25587c1085621446ec44ab8f8235b20cbc6670b5a27340cb8d770ae24232245c6670916067c4e68d9f1aaa17546cd448b9aae0f3c24543318cce0b2c19884ab062d0cc61988d8a89571f040cb8d64892b1a2c243415782ae4c8424a8da31b7e37b46f08c872ada18b428a813b107e20943e9851f0dda248224ac52b095612540cf8515005f20fc42287d30f2246840178c50892b32346fc832d0aa5055e0ab8495062e32040cf85150b561d1c459834b254e32121a5c84523421e4441f87d3005d0c5e336834a82af1b840ab831709f631249168726862f31a463b827b8cda1f020abc317065a055c36687290fae1b841e7827b2a9d1f5e8ef8da88e531b840cf927e82af0cb40ab8dc08e4f06bc6364317862e21ec671455386f21f5c8c7452b98fe375c6e3852b1b2d131620988170d010c5e33384c5062e0d2c3e08c8086971f046db43178cce0c5c4e6834b23be31221a5c89719150c5e2d686e10cce0d2c975874711660c5a1a5c6671b8631dc1e7832d28361f443f4834a898b154c24acd8b18d6367c0cd8d988663354c8e18d8c862f0f3c394427ba50a22b20cbc649079e53fc13c827b09c211cc33386e10b5a459426288b1008a203424a8317032e0cc439349118ae24faa44bc3cf135921f62cf804290f7332c6768cff0dbe4b3462847c1833e11e42d5887a8b9b2e746cc8d9f04e217323cbc5ad22ca22c445688b50f7e45dc3ee87491bfe0f3c34cc23516ed18be4e68667173e09c4a4f83cf26aa1ee48a890db046910ae6ee911b033e1e5a18bd1651162211c40985ad0dc213841858d85098a10ac18b921b019d154e33389cd1981154634c86dd1bba35bc4e28bb48347138471b41398dba337a00bc59f0346005c09c8c0d185a30643b08515033e210441f88450f7e1f4c3c891a1005e2f343d285a116c652f45ff413997aa168461481390cda2fec8bf84d1183d06be1e781ae82730f3c44b40178346167c00b85a1027112ae6d185511b5904e63b08dd30aa618bca5984ab02725592255c13b0d9a3f0c255455392da35822a8cdb518e61b7c31640178346167c2a8866f07a609d467b86dd296a22b48bb85530a2a005c6ed45538eee37022a8c3d3065f36740d78da683371b74316413992fe195c36987b8802f1afc36e83d309f627542d685712a9e066c0cb88af115a2094416887d1c1253d45f885510aa60cbc09c842b002d1d860088dd2834716840d146338d9e17a20d1c59f034618cc6068c2517fe30f46168c1909c21b7c99285a70d7e15c4447862d246243fc5b18bcd271e30d2319c91b122218cc3b0847728fe21043a3880d11661f0427085ab0d0254e471b8c308f8354cc60147619856306c60288510b5a11cc27092a71cae309a319cc011822303c239923a8347246c0d186328d171f048b1448b9b5253ec6d241a387a609d448d830d26aa1c8c1f8882110da068c32494ff27fe26643468da91b1a122c6cc41a38d161d846bb8d6d034626fa4ccc19f08ee035c98a4761833e26fc1e982750ec226646cf468b9ad235940cf89be8c6718bc324830d12da1384369886d0d161824369880904ea0fe420492170c6652cc3408df28c67371c3198dcc92db36b4a598d9692232fe44e68bf6912f300c0d78c0490872e944bf8d60883b4f1420e479788f221ea1a5c3cf0dba0cb4360837906962682319c5c90c6518be13a8d611af235cc0cf84ff08f2169c44b452b8dbe4b32285c63301af1a4c31740438086035c65345098b5245ca268c6e10b52487a06bc96d283a035a21bc01119a9035e4b6804313a2010c3cb80d712d90e262de94d084033f8474b81b51f51035e92d85bd01ad06168ae82672879035e92d85b90b3a19e43e392870dc61c0c0c280db01ae537c0e8838911e614ec29591252212080460b8842840323cc21b843d0402136ca2d8c4f2a990e263718679078e0f148ad838909a2102c8ae86068713047494386790e065084816843d09b6442429591390711061633c84d9090a19042e287c70dc61c0c0c2850903aa51544799051018a521403d84cf02ce4f6ca1e802b1221142637193af2026047436a853b070a513c62794851f963cf45b083212915061624292870dc619e438183c5023a108c9f6910903aa142c284852b030a3f724e8c92719a925b6021896c92eb423c83d908b08aa47ec0e28eed01a23ea2245c48b125125b66808ceb237a06bc6704157879e055a4afc5a919c1173636e877680871e5c4ba80430b9a1814279941f0b3a257c38f8d29215227422e6d41d00861734652895f9946301c9fb88a311421efc4128839193a1b7c6e845cda83a010c65286bb19462f3c64b93f70cd60c344518f7d0f7e1824305954519422db4ab78ff68087010ca0f84f30c0a257c4b686bb13d22f742e68ce693d3033438f90a927ee228c3e2896317aa274600891fb29a1258e13a83cd2141257e2ce8043a83a010c4af8d4b17ae) (ReplayFast.packedGroup 6 0x137c36f8379219a0fcc2b781df0b8d14ae2ba841c8a3f487434990c8883b33ac20e8cec891710c4927441d805e1ce428f852b083a3304319868b2592154a20eccc10c6617544568743083a2ec49638ddc883b330431985d5115a1d0c45888470cda122c8f4864725522eec20e8df08c670ee421890910baa16b445695a11bb114ae01787390a3e3304319852b0d17226c86285d48c670ee42ea88ad0e8642442d692df1ad918be8b292a71bb918b645187bf195e25fc5ba451f8a3e33b22ead16519b1147e66c8cc11892147c8b245cd86f233a22c0c3d1232915d63f68beb197d154e5d484c1243914ae43093f51771147e74688ac8a1300446b544fb8022365a17fc67705fd122e67b8bb91bea37dc6d386df0d76195492942139aae02cc5cf4043a9be4d9403d8ff8805f010c006802f010a19e42d082131e52084c39b939d064216846518c9716da0c4ca8942138e6e167c3d28c9d070a42a464d8ca50ae23f148394085805e003402182130b42122c0428d38891700bc2458c9c810b167c28f8b8d1a2202cc6a18d1108ee34b437e8b8d1a9a0c4c27d867d1e5210ac6a885711d063aa4042832889f72e346a6831317e60c844748e0509a319d4794448b801a010c109802f0a3e16842cf848b0cfa3ca406f82cb096613442848d27171234f427d80b30b5222ac4478e3b108203bc40680d32b1a5482284c5a10b3e122c06f867d09a23ca43338509016614ac75544d18dc2341c6858b8309fe16a433383130c96450491d886d08e24e12245c3210916154c5f78d2722fe34f433784d08aa71b84333850917c20c4c45890590f7e16a44bf8bec8aa3182c5bc448b8642341c5c1861f0b524162109c02f193a00bc6548043001a00bc28f85a1042619f47948551193e342c5c485a92521084e021800d005e147c43e85a10dc212cc2458d3d2516084a245c6e10cce2f8445887bf0cce0c8438b848b0a120c4c4bf903b0b522fb2284c6e1170e14245c2448b8642340c6868b830c3e15c42454551993e16a427f8da1115a45dc8838c96842716a41098bef1a161ec45c442138cce2f8445888ad0f7e1f144239177220e449c4bd897d1a1a2f945c1861f23b221d4325826f0a7a1a34123837f04264eda2a7c0f5249114ae2d48c9e8a3f327429587a50b3e154428f8d5118b620ac696451f8a9e147a2a8cc571a4620ac69f452b993e14ac654854faa8211c491d8667194514ae28f80110b3e34b228fcc0b0b52167c28f8bef1a4e19bc8b985a11a15147e33084ff0b52167c605866717c222bc4568825107245dc883851f023a16846818d0d17ca17a49b78d088a3f16a427f88ad22ee441c28f85a11a1a314c5f28571224e52d498b90cc8a3f349c5f48d29239e31541e8830d116a0de442d44abaa46420c9d344878dc216a48e8432f8cce1342017c043002e0cbc0178ce2861f09c424387b9231243c4441402f865e010c006830f033e14ac28f802f095651fc42088450f7e1e448d08be68957168465d402f861e1e9401785a1095500be0cf802f28fd12ae63384ab1b1114ae19780110a3f010c197859f19ad12ae36f84ff033e49dc7348cba865f0cbc021800d0a3e0c3c27e819f19be1b741e794a3115a454c66e432f80860034197830f0a3e33741e784aa81af11dc06b89c48a3f06bc18744ab833e149445691770fba0e52197c043001a0c3c0cf8cf70cce167caaf403393424bc434d8032861f339c2d08ced061e0cba245c5b50a9d0c3e198830f0f4a16842de8011077e19842898701091619f4aa0827f08e2160467284ab195e0f3ca7d8ddc8957199c37083cf22a222c43b1880d24124b546bb448b891635b46ee8c1b079e192436e936f061a445ca268dd88917199c08e85130dc20f3c8a888b1115e22b445a87c5104a20e43ee874909160c34a64934f12c60fb40ca80cd06ea07540c08858891730ac2f4848a861f0cc41878c811bc1125687d8df2861f0cc427d830e891730ac5fc8911184d11367799365059910aea4892268663167c666432f865e0f3c29288b1115a22d43df87dd0e921a62197cd771bf212345dd430f99d21b7c6768f85189100360218017001908c62d594e30e8e055e45992a6801b00346518157001a010c1188d1f1aa234e469684fb1a86169c882883f104a20e449484090ae21b7c78d923d0c12485c6a44231801a055c18782311a2a348469a85ab1a3a538a118c4ff0b52302c33391e1115a45dc882866723c222b48bb88af107220b441284ff0b52344c68d86bf0ae238945f88f1b10ce24a495591a9089a0fdc0cc8230861f00340218157065e34bc68b865f22ca22bc41288391a4634fc2b8830f0c6634ea197c043001a055c68b8c9d0cce45944588763192e11cc6918d3f291a068c69d4157801a055c68c8d4d1a6619b437085ad0e4222b48bb91011a79055e021800d1932327c2d18156832f192c35e860b0aea21920abc4790cd2055c6a88d111a721384a658841108e38dc3da8d4882af11e433485ab18161c84458923b108e11e43348d051a6a13843da8e371a610036021800d002f1cdc92d400d808621f40ab8017001a1d843d285a1032e335c676819f0a2a210442287bf0f2246845f38cba832f368c6d68ba51ac2067c9708e68801b335c00885a10f4a0d040cb8669062e0cbc0cf851508f200345c0432faaca)) (q (ReplayFast.packedGroup 6 0xc210bc3bb27be0a744f98321066a1684ac183970c724be4a1a859f21f207441b881c511fe13742e28217090213dc27a911f10290e5e2cf801107764f7c4f985a10a122ebc059929a853b0eec08e85a1066a1c14141866125c640cc44381a50b7208648cb89588083048c017804108560a742a683970b2217542c04591864243aa2b6c30d060e16445dc454d88561684020859f072e13444f983210a9a15b42eac1c3034a0714a2585bb232e17144a390e9233515b62cf84d10ada153640a894b0901125618185a908390e7e5de8c8d1af212546e3429d805e048c2158041072e1534190839f03be16041d0838502720be414e912c8b03077c1cb85a109a216042cf920e8b0304e473882f90539113630f8b96873f00bc09185a109a211341d3839f16b23e0a226c02f02460e5c190844d0b011646a9b83071765160638285a109a23e0c02a91850bce171c38d84c88a9b00bc2a681228adb483c361454d808210ac1cb89f306420e14301902e889b0e841c28284885701041de92c11ed616842cf81c50856113228fc3850c061216742881d1f9510764dd8c1e86072d6c614429d97b216a45eb40418cea01041c283970642107413686410e2e0c0c28f813906420e14a7e829d11621f141e8866f0b7216f426c8f1f019a16a48cf848505b91076020839706420e1433a85a11e521c5c181841d0a3f2f645eb85a920ca1d3a20ec139064253f44569177083912161868bb2883b167c2de8c2309024914183830d032a2eac5dc82a1172d0c0e190838513e6180c81142f9a9fa22d43a483d11cc20fc42c0830d19ee0de45b4429da9fa22d43a483d10b9a21d41f68b5b177101063308283077a1c1433a8643008257141ea830328962562020c66105060ef438291190cea190c242948508e20e142cf87130b7216f46119197008207dc09c841d29be03142bb84d700fa01ec78f94f31ff216a41e5851f242e0a7417c451f80f61c148f185f704364f6c4a381a503a90a7690b9511053a06549de441d877a0a0c09c86610e0a446433a8643090a521423882c5248a279c12f92ef0e7606540d294e70b522f2c4ac81db04360f2c14e82f9983e308496a8c1c853b53f445691770b3213f49458dbd26de36e20fbc01119ad010614184cf070a17340f181390aea07dc45a874904de537c2bb8bd9007f00fc020902284df0b1418283ec83ef53f48a98c2883c700446e34123807a02b614f802e807b00bc091848b007a1ce4056839716c20c8482c8d0112be33aa056c7391c0610c481983cb07aa071405684df09e6340409c81e3186e30ec9da8c3283c719bca7e88b1108e078c6f38df52b52360a0f1cd7f227500f62458739007a00bc09184b303c60e5c0fb841d17d62f5a0fbc13929fa4954456874305f218cc0fb8bba83c7048c259802f0522380c1dc9033032a07140e781d1015a13cc8f290911fc23ddc7768e9703c63fbc04487670eca1dac3be883323761f9c2b685a5017221e4847851313f216bc03285051ea102b62b685c6807b1ce42458123005e00f41cb8be3005e00f46768cfb19c6147c45187bf11360c844f990591c421be425986470cd62e04137829d12f2218c2c880ac807b0cd470183b9086240cc1ea909126e207140e78f77007a30e46128c3d186a1534954860b06d6228201ec3b90ada21e42e38de909be0c34335803c8adb40cc1dc94c70cb6245410f9394883b15d420e42f997d60be21cbc3d501be45242ea856c85f333741e8866f061a4fd401e88a3114e18b43e288470e92122400a82f907da0fc422b895b04aa0e5a20ecc2918364fd48a1841c8c67376c5dc86e124a9107637091530839175685e82592b5a3fe2245c48b0baa1ce46708385189e41d42d48cea8bab122c6804553a59e3822245c7390916048c017855317d6311c09c802f0246154c3638d71260e0e1466f8bd706f241a42ea83c88b9b173462445538aa6312209cc6e10271154e66c8ce70dc21b1c323866704ee51c445183cb108e15d414495c5229215b433e8305119e1a3426f9167047a251a245ccfb005e048c39c848b070a180c83483c90c66154c62846338baa41a22a9c55319c5175633a82830e0a57141ea91490ada233c15a92b68aa7191c451884719fe2f8c1868553227515d61e88bd88a571aec3638c84883b1b84a7e8bdc824700bc091829f87b21f1a091c1231a02048c670841d0246567c6644123883a00bc091852b0aea0a7c19a93931b460f547018bb71bd2065423c8655003a36fc3348313007a13842ce8d72853f0cd49c9819507aa380c14f94cb0e8e22941ea8e030a3f4fd44308bc2853f26d44db8ba51b6602b632a84ff06262184451889b114a229c3df884723121e3c3a486b920ba18c431488e1053e45a4346824f015a115c92481e1037605dc1f9448ba52e324c0fb8c948247107439c802f0a5615d4091848b0a3e30945db830704de19546f692c71146172c1908e208a3f048c2d394cb0e8e2294319851f0ba918ce9798bc6891700bc09183b919c6169c84841239b46122c5d28861181a368c2458ba504de0c1c08e88a30f7e211c9518843040e36d46d982f926c618240918db08bab4b1c61e451f88f21bf432a921d0a3e1a5442091048b2f37543d0452b883a14ac671859718e63c3464945978b2e4af46d9455384ee229c3a488a11072) (q (ReplayFast.packedGroup 6 0x46943e383d9078a0e142b6839b189e312c9fa864711362f2461f86d31881164e02a85e70acd1646083936a88871cdc221454d88aa0d9a221c4430a9a16060e787c68a9b110c02a85bd0f8e074c2dc854c8adb3e6c79e81b31f9515361ec83c511e60e1400191a50a9a13da2a9ceaf03663af22a6d13d020e061227bcf1f1f7a290c7e58ec706f212f466344438b7a000c372883b0f8e0f6439683c5098a13dc22180970e5e1b949cf856688871b9426283c5070a1c7c221848489ef075479a88f2898b054c0a89313240d125622a857e85b72d3c16d448ba8964eba221c01101c1048e1c28f931fa217340cf8c3e8007048c92d8002887b0a0c33086352002190a215d08d0a923dd21cfcfa51e9606dc749439ba34e31c21cbc1072b3a4efa16ecf25005d048e0018737024508ce43591b3281507b67a18f9d036e3a2a0cbc1971f51068e0c49222832f439c7a740e186f2334a021c7171fb101065ad8ce6802b1da47f740038916010c00185a10b3e0214020801521f207b40428041008600540cb859f0b421f3407081a30466320c635929918bd08ce91d95a908f231720d1c1a30465065e02180030b3e168487c80850082005407081a3032e04ec7a7894b05ba483c40a432387a22f2218bc6dd06f20cb41e7941b272d0c565d880b31ad90c0e0db8fae853b44cc1e14297805e048c1ec873729a1002e82c902120ea3bf40058f80845b150c2a58f72832f4e6411684790cda16acade88b1115a1d8c4239177052e31f463c8c7b032e31d214bc59309fe4a2c6de86511b7108b66c88d9318d21f546c741a3845a068a119cb6717762e7c5d48bb10d9a1b742b883790b5a4a5431741ed873e07b46d88c731ac22e9487d8d96845b16ac336959f0459084e1c28e8a83472e3c5d18b9b16ca2e7423b86c10ae204ec2d490fc8007048c2cf85a1005e010c001801501c2084c23c81a30cda16ac91d822d0466538c3a388b3254e33dc94c8d6e846736ec94c8d62845b2ed45c98ba70dba45ca0d1c23303da55b40d1822d1bd20a746b9422da99620fc4128839045a0a746c4831518cd08b62a98cf6834711e45db8b991786532c33481a31081084e01781230006005402185a10b3e038438c871b04260c5c181920f1de60b74197815302a2252c041808100f605ac016802b004a571427c80e5083e110c9e3822d285a399c14b800713a61874796832313b246b218bcdb518e6368c4158d96842710ac5d240e184260c5c1cd8397087a4a646bb8c6101c235b221eccf71912376c070c6dd0ae20384866439b9bee4a646bc4317977a0e6c18b4213973e369c6c68d991b52084c18985710bce0b7482b430388563314333843d0606355462e85a902763d72181c313090e02cc635813b060510f66c595a91aa510ae5d08b8f1736121c5ce439b8cda2ee45ca8bb108e63b948b243979b8236dc6b29163226a459218bcbb916ce2e545bc8ba917621384366813b0989084e6368b9f1b4e084c6c6813b06260c0e79d82291ca10a7664885a719c508ce18b8dd283db4c3c18b956d03da08cc2d38c91197508ce1cd8c8683db27bc5b58bb717322de409d84e10989010e0178123000608cc021829d002a16842cf85bd06064e1c779838503d9010e01781230006005402143038b42167c2de93871de6279a14ec5bd002a1854190838500863c7c1c2839706060a741869022808700442d0859f00850e5e1cb85ab0b5236721cbcda70b5a376a197c0c92b02032a17cc6dd07d60de417c8bc88607051488d42dd864242f493942338e2e048a10bcedb1c6a3a22021c761062e13ea00ac3bd050619842cf8c23002a4b047b585a107aa071471382330085015e9b291e52922171a021c3850a3e0abc40a4015877a167c1418c23070a005402b85bd05ba0f542d08043042d0b7602b85bd077a0a0c00a859f184619842d08e270466010c4f3879f07a20a72119c4cf070a074411982af1e3e446c0a2803f053b48142d485ab180508ce1c2821793ce07b688d8485028b469c2d585cc80af0ef4141801502720e142cf8c230cc21c149198615076a0f2c2d087130b7216f435792451c323974041808100f64bbc062936b22da3ef478f80290cca4dd488d841f22a226bc45786091072569c6208c4b09c2310a00ac59f03ed000e091802f00820eec19a85a127be0a74ac18321000618e497c859f038a0dc440a88530599000e017812300820a7410b83bb27be000c2cf802f024616f40d3819502720eec9ef8321066a1684ac18371099e0cbc1cb848128aa062c81b93690b723ef40368e67002a015c0e8830280af05ac0368081010612cc75a84d700ae051482281ed043a187479682331cfe24ca119c7510e821d9c3d580d304663b4200ac1a70cde0f44a7e88b10ec61efc3e28015085603340e882dd04da448a215c16b00da020404182070966135c02b8145208a087430e8f2d085633dc4c691ac885739fc924897f16f24dbc95d8bac872f15b424a432f9e3e214c90a4303a246512c31e8641028a1352001c13906420cd41dd811d0b42560c38293bd076a0ec42cf85b90b7a18f4320828f0796465c26a924529e604cc0a2814d06c217dc90b800306060c4c1868b5b13762d4c1978b56860733dc2268397182630bc60f94f706050e5ea7e8307115e2de45d58bb9104a215a0a2c145087a) (ReplayFast.packedGroup 6 0x4cac3b3877d00ea21ac83985e71e851a9e8fa8fd08d17009c40a465f8a660b3200ac5b1002a21320dccf471d1e06e47ec4651804e000c3948f830b42428c84a417182e242da0d1c6e7034509ae1358e6e8c6b34f42d58d1889ef12a42d244019c1a383c0d98e1085af0af4a5b84f7080200c2167c2cf2082405416b8ede8c5b413476f9049123e3e622d1cf0703663d822cbcfaf036a3aa224fc32f0b46127a1cbc107072d164e2cb85928c2b17543014397872e4daa2dfc77d00e9127e0a9815100f6549a1fec49f07f9169e24791ae8b2f141c26242d38b9a180c16987ed189d16462ea937f17c515f6070833f13c50e7e1cf833f23f115560bb85548acf39e479981b91f7515560b88f048a5b160437784848a3f015477981d4844f089c73244f785560af432144ed96be33da19ec4551e7104c6287833d0261138ea1f89b9076610ec2be44b1a32e3d1426b44ab8aca014c4a942818876036c1768281008910fe35386a90acd101e0778239897a4caa092c565087610d402981dd024a0f7c022867d04fe0c6c11c44059b2a01121d7c3c122de0e8c8f8895481c3038462243ab8b9a180c2cb82d2867f0cfc2e640a38956028caa0437f8cc2197c9c343778ab2155219fc2d30b56180a169d1a7198d0b1e01b80391e3109ce0b0948084df1bbc3fb426b84d639340da8f1284d706e40d98e5e844f089c72081b51e11089e0dc81b31ca9086e210942884074b0c44682a8817b23246f1872080f3102c33180791d863cbc258407f8a5a40f2022c94f12aa42ec01840439fb619447d1403f923a00c2013c26b00061b3402194df0b7a1ce42da8717007e05840138045039e025c0d8944b269644fc21f8fce808b09ac39c8027007e0154001815f02c2167c38987150e2e1c042dc85b50d9a010c2de94df0b4e076402283d500ba080c2af84d704fe1c04a6f81d900ba0b041c284f7070a290c03f85bf1dea312a03fc0030a8218b202ec10705d64daa022c73907be4ef414183b51f9e0114a7985f1242e49a405e895c808b0f7c14183b51f9e53cc9de83cb070a1ce438094df0a8201141828577227a164489584ed04821994220826f00ba01fc270822709c6086a113cc6525aa318a10dc56d06f21a2a03fccf70dba454445a87492b56312a02ec385188615b41bc8cc6808b3a8c8b68f1f1486017426795c71d823f1c7f38ef50ec2011425985ab09ee3222022ccf7235a378c1bf8fcc804f00fc1c2805504d61ce42cf87130e2a1c5c2dc85b50d9a010c2de94df270e0324065822903b200a4013807f00fa4f1c20f861d008a0f545218614808b032c03e80c9004e089c114838514863d9416d8fbe807f000c373800300861b34a35826b0b6a537c2de81d503b61ce438b859f270e01141ea9365020e45b4267820705224c9c073807d00fe025c2dc8953043618747968eb503aa3bcc74f80030aca53cc0ca826b0a823c7c7de805d1f72115c220826f04e612f42d585cd1dae00fc393831884e7115c03487e72b6e49242d788bd198509be27d876109c2142202ec0370076409c7914045a8d61b9c04b86de80871b3413580030b7a1ce42cf85b50e2e09cc021804f02c2015492281cf039a069ca25894f008a4d2c4ae8fce808b09ac39c92452896069c89f8003070a0114a798fcf244a0c848f34045a89625747e784070c820eba021c00304d61ce42cf87290d9a09ac39c859f0b6a000c2b28273070a1c5438b87010b7216f49228043034a069c16983cb07aa07441d58e33008a1b9c16384cf1d6a38cc1c28e9f000615941358739242a014c2b389530a1a086ca798e49058e571c7218457070a09bc1358739248a1c0400185410a3e110402e41458a4a33c202ec4e90c8619940a2805d0b0109be12a8484828b051436e826f218e454217ccd5b1ab23b3c6ae4045a9e60e142a08321090227cc74f8e4905b616043638045090a0be41bb42d38aca014c3cf81db289600c44a984010d5e49b47f18fd3090109ce13587390e261c5c38085b90b3e16f4366800305a6058402a92450086073c0e693af0f3e0cfc2af84d726e600441e7827319450b4e13587390e261c5438b85b50b3e16f400186d30e5209ac39c80030e02491437393af0aca014c2b386df27da101439282d30c691b4e13580030e72167c36987298dce1312369c26b0e721c4c38a87170e0216f400192450da61b9c8ba46cd84d61b32390c7211f991c9e76b86851dcd1c860bb817b1e4d1bb6267888d228d16062c08fda8dbf4ebc4a9816103611b4e1ef83210f3e12042ea89f288ff06941ff944b227e253c4ae847e808b011c0228eb68d9b168439c4699897a0342345c6990d8e1a2c34ac6951e4205e47ed46c788aa113c83e469980920114769469582fa05d47a4468b80ba492484684bd1dd5185630a8f208cb7403c7ec4651836a3a42319cb7f16e2110e5c087ed16ed010e7a38443008518be7478fa1036a010a316cf8b1d8e3f5448f8fd68c2b3f547ed85191f163bd499f45d5879e3dc22d3d00f00850dde1bb805c8b033d240dc8e90888706e4747439b82760382135c73700061b941cd94310b7a0f1422184c50cf253b437287030b6a16e42d2919704d607440e980db11e6254c8288281277d110e001955707370e6c221871f002231121cdc73700061b9441d80550b3a160422185bd0006)))) (q (q (ReplayFast.packedGroup 6 0x404139945303b5040678a833f0211030e0ec94531f0502fe30a8045050901de013800b00ee07147b581cb03921984380800303ce167c0f48153017e44dc1ef82f10cfa4dac2db85bb0aca04948cb8435010d02fe013925b0016009c2cf807703ce054c0f48003039607140e4854101da3dac1ef86610e0216842dd805d26d60bcc2be40778016198401380bf0b420ef47b580771b02205205fc00b004e167c00180bf226e4cec1ef851f0cfa09fc061804524021392061c00b0cc2167c33e80030e02030ca98802109c902fe013925b017d030e00580270ca2419c83f83eb0736048a05fc00b004e167c001854107be0b2c05f833f1fa21ca4353804502123d0c0e781d1205e3dbca2c886b0a661dfc7aa87690bb902fe0058661004e167c380800323fa0bac394909101863c5203cd07507363d7203bc2cd0da23bca028c3c1093e425201fcfd11f3a06d4745400b8006009c03b919100a201540b0804f001600fc0e081c703921fcc6ca86af00f2552c1d180bf01db07b419f8e70817f47c425885c112a901e603b8051007e07240e381c10016042c00180272322015427183b3058e0e7a01fc00b007e0f2415682b30006009c03b919100a201540af804f008a3e0c78a86032756073419f914b00f202962d986b280f3009c71f80030a82171c28084f509e627c418d85a50482144c03c8fb7068e0c8a03cc0071e563d6c7af8e3d1bbd00fe02880770006009c02a800b059a041c01f81a7039e07349b285f508fd00fe005802700a20154166810700ee0b1c02280030e0a27dc1da803f0d5e1ad42d984a90c4e44842b14077804e000c028807703921cc40e083c500aa41a4848819720f618ec2dd84f680ef000c013805102c201541e2909529020b32028c00300f216dc2b28441014a0f140058079021601dc1e4954b0006009c0f391910b6e01440e182910a8208442d2848905a63d0c7b78e8b04663ba2028c0030aca014c15682b5054a009c8c88535026207b4738833f05da10d421d91f103ba0144018839d0409029603b800b00f2079c00180270a8241a47bb8f4f0aaa21ac3c18807021615042db85bb0aca423c84584951306545203cc00b004e000c03b8e9f00f214d41e283c92322461415982a5056a0ab40808f1502123e0c71f86032756173419f95230b56132417692ef0e760c9c1088ea700a2409412085a50ce23da4781946480f3000c01380770016150474f8045059a15dc08382cd212a3f847bb8f4f200a14cc2fa804710d6093484590810efe03e40ad40778d9a000a022c6a702125654834400b82e20f141e48003004e03b42a085bb00ee01140e081c5222a070c0d381a500163a2c10b8f431ede41d48388ee910d6022425e90e2801746442dd85b70aca014c10885a500f21bb40058177067d011603b80ed0b7605c41e283c90506000c0139191008a058402a81c70392365473881ed067e47c4258404580ee03b42db8171078a0f241418003004e46442b28053017e04c473881ed067e47c421d80451b2a072c10880530b76169419f80a500f205de21a84b1042a260205fc00302e203b42db843f0a6a068a03bc0ed0b7616dc001802702e20f240f481e703be150405382b9095601dc0ca81c32a5217d40de859d13121e343c89189114e001c05f8665205e092c80140bf8b9a03844e18c4e80ef03b40f384ab02e20f2415c85bb0b6e000c1e28027232207a415e8161038e07243f98d950c76001c03b90751f3a40bc7a1907320e23ba480180371f66115407d8091097a3a6c8eb40779f9e1ad435581770b4a038425680bf214a01dc19f41779d421504289859d0a7e088410d85fb0b9e07bc168803702ee0f940038edf20a6415c077854c85a30f9479d41ef9de240748208f5320120b440f746659e8641cc838906d1f66146407d854c88bb14642a642bd81da16dc0b883c50006009c15e81dd0fe6365404a845c857b14d41e283c905060af48c881e7095618ec32186650b6e16ec2a083cb03961b4c83a8f9d1ede41c477480fb0d8d1b4e2b286030da6169407084ad214a110419f46d390761b6c8a888ad0e86313c345d3f525e633da2bed01f001603ec19f8f9d1ede1b1c774417181da05c40e08055004e065c0768171039207040f4857d058e0eca2bec00301da05c42dd802703921cc4848906920f618ec27bc33f22ce1852163c28324c905c60768003004e15042db85bb09ee0b1c7238197038641a481f8f77211e3d3c84580fb04a2045422a8170858f16ec2db8541241e44542898f771f52423c163908a89ef16dc0f481e7095613dc10885f520d2423c7a790810a32038227bd06903ce16dc25582110aca014c2d284ad095e13dc0e58ee30e6215f4715828089ef07741e581e70b6e16ec255821101c2169424484ad13c613dc259897489ef496c19f407fa9be01fa255d20f02961674012950288bb1abc25542c788aa518a084cf591fa103b634580ed2756009c14240ed8006009c3458535078a0f2436982830a821b7c83389f71f060ae415e86a704a200fc2d9840f09ee12a408480bd012a144c22e800707d63b2c7f982c71fda03b4a4d403f82c2013c8c885c70b06250419f84d70b4a074c04a84ad1b2a00fa36fc003004e1a2c1e286d3230a075c1ce82111f063e2427b92af29bd1b4e02a86cd84221ca2363c11b097a) (ReplayFast.packedGroup 6 0x19cc8158325143e12d4524453b94760a7c51686bb27ee228c40689770a76237452382d98dc60b648158a1c8a771aec8e28a2f0cf21b8c9fe8535945612d450c452d94be4acc52a451f948e4acc52844f5953a13d42d48a7e857f191c27485a50006047415f84050e0602b428386e5234a47cc49c883b08ea0d5c282852d0d764fdc451880d108e14d428f89971326341c16c8bf88a3f13842398d85092e0c1428f8b5a8a6b345c4d389a505b23012296c9e113ca30ac16c8d3e857f16942748003023a101429686bb27ee226c8c490f1015a141c37291f3127220ec23a8505057e4eb49528c96857f000c08e850712720d5c38186e506b211d435d93f7113643c48c488a3108e203432384770a6a13843da9163292a361424b8609060a029c2f082bf16f114d63e383cb1932067c1ca8c988a5b32dc20284e90e061694001811d0c8e11dc05685070dca46948f9893910760d5c9fa88a3101a211c2828cc709c2361424b830516be147e05382be8a0b19e4a52842303a61362281c4770c8e1be49fb885f2526228a274cae309d227ea27bd42b145d13d652d82db153913a62d28ae715be2b9435d93f71142226c41c91890b8e1ce427486e5107647bc8f9811d0daa2b5c27b8195033e13d227bc6bb20ba1a6c09286f30c162b82274cad70d764fdc45187bf09d206540cf84f709eb4eb427a44f7833e065456a918720662ae44bf8aa489eb04945608ad5105e461c55c44e988ee1aec9fb889b23121ae456e44e3960e2d2c8e18b2e89a322cc2924435969a199c21a44c596962c2c8e68b328963339c67d86a1194509e65f58b2c819f45ec16d8a52815300d423b9555110602a428285030c5609d413c873d0eca212406787550b6112ae51a849f8b5228ca23fca8b14ba56a4540446980924cba22ec3cf15e510ee9fa889b218a568c56e443596762cc4ad48b08880b1ce42e3439780222bba181ca9f14be25cc53540db9e9a196c47983970d0a0c0c06d42878dce0a1c4ae940e87fb0f3c515439791e6196c7a683970d0a036a1d9c519037d0ebe84a90a31f050eae1908b6123ed0e9658384e1162d0e8e9fb86c50d7629ca1cfcdab23c50e6e36e86e1165d0ade819904680bb08a415b805c867f004450d88d7148a235453882d914e907de2ea81f68647199c3368a6686070adc11442f3802229da178c0111651061603e818484430884a7942eb81360ff216dd1552b5e462a169d13f03b10b46a258eee858f112c78742bd8caa1f6a15ac6c91361043e08784690ea50a967c393a88503071c8f742738a92247a125c02100da0532119d31b1229086e80c8e6a842f3aa41818f5a842b1de403a42119f563f940da8e9c840b4c0475d41ef8b2e3fca0d1d26b01d9065e092856c82ef000c092417199ee2d145a38abf02b71b74965413182a614ec9114125a00e2b02091cae50dba2ba2081c3850a5904062a98ec681db3f947a981b31f55036e7df8f3703663e5a061ccf700062cb45a28acf15ee2f1459b40a592920eda044c6dd280e1bd203cd4df1fe101de1248f3080a34c9c0654003870a000a013cf6b25c64b040e7843e802b040c910400b9d4a3faa001c00b004e000c2a0801500a2167c9078089032a07040e281c303221cc403b80790b4216ec2db919709ae171421f843529e61c744c083c1034a069c25880a50cfa15aa052c0e1064256441f282db07363d4a03bc5bb00ed01e619f860300f20eac36e8c4c8113014400180270016167c9078015014a44dc04481ed0b7616dc8cb80c31ff603b40e380db01be159430a843b080903b6013805100160054001859f014a022490785b7018616ec8cb84d70b8a07740768719032d03b62b087010abe0ebc38e40c380a2000c05285b7039202fe2208564814b009c00580510b3e483c052925b01d90296028800b002a02262d0930480a3000c013800b002a01442cf8ef3017e0b341e080892322040405280df018502960288015004e000c005859f1de602fc16683c101120ffc0d2919102021c641d28701230a02940af855f0b8e27c4061867d0ad638e2061c321050902fe2d0938680a3009c00580150b3e014405f8f830d4e27dc19f85a109a102fe001800b0b3e1ca2044c3a1078101de83a8f431ede3ba4745907110d612f404480ef21c50146005802700061b948c884c500a23e0a00ac00b004e000c03b859f017e483c0618123038612cc0f3859f25821cc42a085a10b7616dca94919709ae10d4a798945024a41d48358ee91d16175400a41238016009c03b80c3017e167c9078003287e079c330859f25821cc438085410b4216ec2db8123038e001c26b843529e626044a28241024a3d0c774906d20e241cc01b817901de1172092c0e10c2a3d4c84d8519212d048ea1f81dd05021592061c027001601dc96080c3051602fc0e180030e6216842dd84e91c26048a061c0bf03d2009c00586610b3e483c00180770e6203b42d0870126d6030c0e392c10b7619dc091c12320ea41ac77490710baa12f46654123867e185484e40c3804e002c2cf80bf241e000c03b873101da514c0ee40bf8006009c00586610b3e01dc96087310e024ddc0618123024a0584a409531229619f405f41258016009c09185a100ee167c9bb800325821cc40ed952329be02fc8a54123804e002c03b92c10b3e4ddc06180030e62)) (q (ReplayFast.packedGroup 6 0x182c3d48a0d14f62874141865d0bd645241ea95c5055a0b42054c1290151026604c80db13f902be53094dd14c502a654180c28103006c05480af0b3a13cc0408d01199233f413d82311a55020600d80af095213cc2ce80a90b72055c00181ff1a0202042d58cc881033fd478a81b526d2020484883eb0772415482c41ff80060cd49c99033075506d67fa8f151d5641d40da818b1f61055e0ab8b4c83df16ac58c40af8152169405781ef1a0246f40ff8cc9047e22b48bb89cb194d08fe2d592e719f907feaab803c83df02bc054801b0b7206b45a6819d237a06fe1f08faa833b067c57d40af8b4a09e457380a98036137c05484a309e607bc05782eb000600f408e82e1047e16ac3508d190c8e4fd48bd88a3108e5584304860b033a330a057c1ef003602a425484a709e616742dc84df037e000c3f6833b1146211c66286470cce1a3418280af0c660a0c94041bf8946137c16c86dd0d764acc17787ed162a2c340ff8667087e1d140df89bc83ff2c545868deb126218240ce8b1283df006c05484a909e616742dc84df057e07fc38688a3108e0c040ca819f1dc208040f78d1f1a9a35449a686690c8e00fc3778686860307fc386889b2312335ca048cca857f137c574868b1146226c423918919f6000c19a864719ae332c33494090d1a06549c9903313e506feac783e9060102a600d84df037e000c05482bf0d42329497988a3101a325c25281f9081202cc5b68dab096237ac3058ca0815f199c95c40a98b4a06fc01e85070a82006c26f82bf0656228c44d880d102646248788cff19761aec32981f9015e33ec3738563085232a44bc80a90b290afe0df85a504f3000c311803c837f06fc57485a517d60bacaab82be837f06fc13c833f8fda2b62177c7ed161d06fe13c801b0b72137c0df85a50d16228c4068b0b168e2c6c94c81f90c461b9c55b80a70b2610ea0dfc2f5037d09e62d28ae904f2141ca15427984f2138c9598adc803710141ac801b0b3a0d3c17785c70e3e507419f439d813e498a1cbca7d25ee298a1b3d3f715310d661ac8405003616742e3871f002233321acc4050e3e006c2ce8359086e171a1acc4050e3e006c2ce834f06b200bc2e391a50022326c0cf849b17a90d661a784050e3e006c2ce85c706760e5c44d819f231243c49d68394869f101414f82ee86771c349fa8dce85df101400d859d206a171a0abcb4905de2c643a385ab02ad0bbe59394e316310bae3f686a115d90b863f686a11a350b663f68b16847f08fc3f682d92562346216cc19f21b108fe32382e122f6067c9588c98814b047419a80a4844f4ab46f941ff8d761b146eb403195be09e49fa889b218a54cc56e401b8b4a00c400d84090a5207fc51e8a3b02521aec38588a3101a28e427b88c1145907fe202803103fe27ec51e822711b2237452382d914f9089e51a8a3b145a1aec8e28a2f0cf228e4371902b0a6907fe2028031032f0a7c4fd416387a22862094c6470ca62962080c4b514ba2a2c5408a9b149e16a427f83cf220e43bc97340db85b628e2067d4f909dd026e73d80bd013622b48c540c3a2f6033c53340bd950e33dc54b92b314f9027e36e8a3a81371d0c8bb8359251e0e6a04cc39f140500c62d284050e06006c28985390a5214dc01880030b8e026c2a086e5234a42ac49c87c7107611d41fd84210a0a04a439681cf03a6136c04f82eb013252dc70a85e5078e4034065409f866e11d4725826b11e638cc22a83c703fe0d3c32e8e3f017a391411f8579044e11a441a409b800614a401786e308e900c600d85370a5214e4289840501861b942e3883b0f8e036c3968939025242ac21083fb0dca15043818163245201ec0b5803107ba50ac04d80cb05d6385a04dce4b04d623cc7228455078e0f140ff8e17087238fc2fd809f044e38cc024824706cd00c619d839d006223cc04d91450195036e29681ac8187065c20285c7003614e406187c713da06b4381872b0e5a0f7430392bf0e220bbc23390f72486176c32182eb11e6102c1e340c38a6e14a429c87c70cf206b4381872b07ba1adc080853b29be414402e84d9221e108c2fd83c501b6030a29dc8f30a760f12080d42109ae108c06683c5020114ee381872b07ba1adc039842309b60feca1041978036101429c85290a6e171c29d87c70e563f0423a8385032d14ee3e3852d8e061cac7f440d7833e035a242c003070a04942b69387090914aeac188f28a3f4fc42124435886a13a656e85a915bd05c636c817088770b341dc8385024a042221acae3087610d20dcc1b90b02159c122854c898b05440a9802d0106107a080c8f329be040225ac4ab147628d492c875b0a3d0e7e4ff85a914010e6e2968a5686b3296c544912f14fd0cae97992df1b110c961cd83250b522ce49658abc864b0e6c55d852b260d0afe57886a1165506fe5a684c5167906165868b13155643ec562401b8b4a13a40c28405147233e4001811d0e0633dc05685070dca46948f9893908ea0d64099832b06ae4bcc44d88a5231243c43c78ce71946067c1ca9519037e0f2c053873500362fec0598b5c830b0afc51e840509d20afc2d28003023a02b428386e523e624e441d8357066e0d4c2828cb9234a332400184e10f8e3ef4895818506420c9c1cf943c857f13a415f8405064a0a7c8d286e50ce614d2192c53b0dc6) (q (ReplayFast.packedGroup 6 0xf2ca5a8965083907e65aa925d137501e600193df023a06540d281a706e20a841038747117a22cc03c81f904621b74a7e822d044a380ca968c2e845b0a84420880d117a000c9ef822d185e307c6048b5d2196247420492d6845b0a843a388b300064f7c29283cb289608665e9924117ad07e6001837103f2089467841f980064f7c190904709da12040c5821b01662df203cc2a1107e20e441284872a6e33dc2f48c2e809302fc001801b07764f7c19a8477023a16842cf81510e2a16e40249033056e0c849d989f3045a259411f404980060eec9ef81510e0206540d283710432012470181cf037210f403c81e1a47208ca0dcd2ef0b1607e2024c00327be0c848238e67099e2dcc05990c11cf2086c73e81e100920d7c72381b8847f0c846dd8ba713764f4210cc4770d7221043df8847045a30646e9897f2b622ebc27d828304322562116ce01247505461dd87a5286a4be40a8832103162052109cc590f4a2e2a0ffc313061d06d6324864f1b9102fe00d8017017d04a639b918c824745c499e93c6817f006c05f89fb024606b42d0859f036a16e438b8adf02522c1457b8cf704262c8a094c129079e067c1f08f9e82532bac5778af9090e08c45788aed08821c0409441b5824616842cf81b516062bcc59b8b1f091a2ac43d28acb23be2ce20dac59f0b42048c0da81ff160a2bdc67b8213a8fe0f3c36e8747296222cc9b041ff835a055c2d08aeb15f211dc2e384df24d6199ca7d85251cae2bd20dfc64903fd06d65918b2516022bbc33386dd091a067c4d08aad0f4a2b1a0abc3cf033e06fa091ca030b42167c17881228253159426b91ef27ae4912091cb0b167a2ca45a38afd18de1a0ca3f8ab706961e9456940bf817e27ea06dd1ab0a4902fe00d80bf01b5040e1de815681b7168456b40c387764a8409440bf803616842cf8ae9018616e456f87170e2a1c4c05f8283020633dc5918231162a048c5678c2302763d2c2d480db1659048e591903308620dc40ca8b3f040e22f2081c4770cce48ec09181b5042608c408142278c16248a081c6dd0506048c61187010206029c11380db158a04ec1bc8e0b25d20bec0ca92e4844f2c3c564813b06f23cf433a932726d5040e3248701087a491418281950542210442381030bd9084e1418c2309c62b4409d8f4701b60e920dac28318462c9456388f511e22c7436083790d2a06d42d58b0d01b7110406d41b5a112423499c84e70c2e1532091c2831c0640cc2188371079606541038123054222f43a384d11681048e59292d51641036e141870109ae3f3c9eb934b076a0ba421e40bf817e33dc5918ab3046202cc06d9047065e121206dccf712022acc47e8e911d1e39ac923837d06223a14a1b8e7c817f11dc333923b017e2b6c09185ab01b60c4c2428ef31846263c0a994bb2765036e55a8aa315562abc09d80db16f2215c905948c81b74a849d093c7088213148b88fcf0a5502fe23b866724760cd482380db036a048c2d580bf01660c4c73e8321217a0a241da946903f34da448a40bf955602fc55741b5955a2c7494c856508822c3206dc33523de2454915852a81872b7c574801b0b42167c38081b50e360eec38c83bd15b6030c67b8acf156608c41bc950701662c5455f867d12a2084a061c4fd08ee16842cf86490cce171c26f80c303f2036c0ffc0b3135621dc24b40db956a036c5bc41f988ee38dc42085992a4a3b820dac5a10b3e4a840ab81290b8e02f477981008247199c091917282af4a8433082831ed6389c49b807d04be361a094d0f90251054684a837f059904a647f92f88203080484a85ef081e1e94012815081b7104c1d640c38a663dac2f740bd8cbe4252057c19f15dd02a65dd87a5191500fe135803f1c9d02066a0822d085500fe2a385430b463d9a00dc03f003616e492d403f807e02046754099871a2c4201fc081003616e426f809901521674251803f150e29b45468a890c8e199c1d188a31136211c862868d2ac21494304860b150a1b9c956859307d2563a01fc01b0b720204054859d0952128c05783850b9a0424779803e815f13cc26f84c1015e02f4451884719ce191cab08609255a09f467440bda7ee339a057cdf71b5a37e4323866927ee228c42386870c12182c11340a98152020451a40a98b4a02a404c8081015e000c56f40af99ce199c3118ce90dba221464f40a98b4a0264040801b09be35e46fb8df90ca61aec8ea88a32aae20344238dad22c60fe43da92dd29290266040801b0132167427980a9150e29e45368a8d14ca191c3629426815300f40188b3c8133020404c8a34813710c45424099813200f421a4099807a2cf4040c08101322a7c00d809b0b3a13cc53a8a6904622a6a04dc01b152e199c05485410b72137c2d28a5d1e22144c23b955714d216ac54d9539116220341fc809b092d02a6540847f2b3e13cc534409b9fea42e4078845105450266040801b013216742798a3f01360e742d58a2e813729c497b8a6081330264040801b0b4a04a4283809b22f613da04dc50709be297c54c84772aae29ac3348a9d0dce1aec2b1830306ce0d1421488a3101a204c0fc935f09850266040801b013216942798a8301360c8c0579271072d026e53b8a991e7e29aa04cc0810036137c2ce8a3f013202a404d8101017a13d42d486671bd60e6c35d83450c12) (ReplayFast.packedGroup 6 0x42a4013804915d1009e00d85b30b3a14bc298852300ba42a438389fb00f60ebc4fb9067004e05c45749033064901ee383819515c64fd444d843523122cf45998b0b09fe4172013c289075e42544fb8f83004e537c33e82fd09ae451c79485fd20663b5202ec01b0a6206b485483e1034627ea024c04915b5015e54c8a7d14e25374543404995be537456e4043849e4012013c2f501320bd41c685a9161d008e1e78c9e8037006c00b8015802a28d400a80bf003616842cf80030046021467380270e2a1c5c0f18049008609fc4728c9f079e339496a8ce88087010c673404999ce000c1ef857503b20654145804927e2109402b8ce520f2104c65840579a46370c4df8c1080930c845ad9030804f006c00a802319ce02fc04280030b421e946768027008713946608043196212345bb40439a0e4a645c3402787be0c845ad85752081008e05f8003002a006c2d0859f0e020eec9ef81510e2a16e402490470642008c02084812766009c0c0818b26d2069c05383711e3e086c7de808300f605ac0729199084e133c75a8f2d08a64ec48df8f8f1db1009e25985410006411c9ef83211cce12049d9818103164da405383710aca3c7c10d808302d623fc8cc8427099e16bc01a828d1e5a114c42582ed1d6a1d42011cccd0642078c2ba813919ce2d6c8a98481276622bc099818b104a086c18a8e091aee02cc5dd40158036005c0118015017e006c01385a10b3e28e404f8667146213f45168043146645cc2d58a2f00ae16e438b8a2b079e12348a98a05115a028c8e4899f02be0604510874b071651a410f807f04c1015e324847709fa199c04f85c709be015c50287a514560f3c8a988b1115a203471b91c90922104c5134057891a28aa021c5a90cce027c8b94027802a28fa011c015017e006c2d0859f00461c4c2dc871705e628b40138043146228ec1188283145e110402b4043808628c202bc5651f9e135c0e683b4804f015c1c2809f1462009c51d86bf14420de451c88c711962814333831325b641847e590630c2e139c4924043808628e202bc33527be2864516866f013e11dc91d8a3329fa22b48bb8a31054206544b24023802a02fc00d85a10b3e008c51640278c92195c508402388ee28fc04f80230cc2009c96082831ed60ef402b83cb07aa171c71382c5032a222c977825f13e227aa011ca311472027c23b86670c92171c26f8023101a211c71b84911356372a011d1730b56210445882a129fa065450c8023145d010e2438a32802b006c00b80bf0006006c2d0859f002a010c3d28509009232b427e8cb70dba325c0cf83cf294632d4456915280930efc380903327be06e421e81e126c9010e00a801b0b42167c02180490a122dbc65b86dd192e09c43bb86671969012600d85a1002a010c2e384df19762dbc65a86670c960c4c3468c97079e1eea021c015017e000c00d85a10b3e0eec82393df0086012438a8509064201749d980798c3e3dec226405d80064f7c0ca805d06e2081c27e8079196e08c405388ff09160f2c0e785652b8e32d429288b1115a1efc8bb94e1282a1662053c1a7034a432c28686e7023101e6657805d9f2254dc5fd4049817e000c00d83bb27be167c0a84043877635ac6b38bf517220c243258d6906421b741e8911710ea1bbc81c401580f202fc021801b002a000c3d283bf0cc202142a085a10b3e1c04008804903b20f7c13f88e50202029ca6f805d03aa0b040af8181040e087c1c5860114863794650410180060efc3d28661248a4474962404988ee065414582a127e221043a388b3009233dc36e94fd17ba09fc2658cee80930a843a388b3107e20944208847101a1d8c33380490d92104ca4689f521c2215c306860f09320a544b8873e809333c40248ca08147065415087471166454c1e580a303ed005603c80bf0086006c2d0859f002a1c542dc871700221c0408081d907be07e492281b5030233dc4cf8231174234640cf810883f319dc4a841b5a48a18bc0c084e1133e43949d9831316e104060ca938705421d1c459810902022dea084c2a1108a1e44420880d01664b5c1d98e9082032df45b68049879e149200ac0850b42167c2e385ef000601247c181810aca267c00a81d4809317bc26f8477032a0a2c1508841108a20348d081b500921c6c0fc81090202193c32b8b7882131b5c1b2835b0446042482a920d16f6328c1f2899c83f3203433386491c6e04020daccfb170219248b041018922125c20980b316f101e605f80430006006c2d0859f02021c5438b807903f209fc4728cd726e606d499f819f24ae4b5469241b5836a335c6698cd10cce08b20fcc1f907be07660eb81d90302537c92241f98006065414593f1036a07e4700822519a208b636e84770dfa4dcc8a888b1115a45dc82e869f109e09b496a8cce844b34a44cc8c1483f311dc60c8d2d265a09d428540798b3e01e46688c9b091a2dca0dfc30d1ce9040600d859f017e010c00187a50b8e137c03c8cd108ee199c0df8b7280f3374c5d781ff1a59012605e810103164da485e8814808702fc001811d003616842cf833507764f7c02484fd02a21c542dc801100f240cc15b83b50086396c190852b0c5e18f432084552766399c0c084ed0d7e15c411886dd03f213bc40d877d044a22bc456882522ee1484150848f033201d472942258762))))) (q (q (q (ReplayFast.packedGroup 6 0xec0f481c7000e3b7c25e932b29a61d9c824875104823d0201dc00526063db2009c0051eda013c2b7801b0306004c0e090ec802700ec0028f6d009e15bc00d85bb016e3a0c0aa91ef0026071c76f41559f323a0c829845520b200147b681830ade3cec08b88050a2656440aa8edf01fe071c0f54155897a471c7f784890ece53cc3f78433209902de7cc803b000a3db4027856f003616ec829845520b2388ca5680071dbe03ec25e809101a2475c3b3876b0ee220cc3fa87e709de16c43248667016e3cec01b81790ea212542bc80930d7e1b7430b837b25b502de0028f6d009e15bc00d85bb20a6115471194ad1dbe3e6482c84bd01a21224a8180250076060c3a291ef00aa06040e48539208218b474c88ba807700147b6804f0ade006c2dd905308aa4164711803b020a52b40038edf01f612f405b8f99012203448eb84890ece540c0658833004a00a49dd851303c615e40bf902e80533cec014803702f240bc81f82b91d421d4205bc127012e07040d5403b800a3db4027856f0036060c01d81c723de43b4361403b800a3db4027856f00363a0c76f80130d86006609381c124f5004e0028f6d009e15bc00d90590b76414c25e8455030222dc29c8f992092123c068400582aa001400990530b66416482b85470032006c026815f11f200bc8c2903e8033001400990530b66415c82c85470036057c46f40138076415c22a80191dbe064c002801b00a6092c82685130a92004c77f403b80323b7c0c980051f92531c298818d20b23e6425e93430a82152ca2e904c8033064c0028fc901f2388c02680b71dc64f5ca6f80fd0036179c25694c7031a40cc82490591f3200ec017840d0f66090400c904c8077001405b819329be12b4824803b009a006c2f3811d1c464d6c8928113031a03f47e4816f0a8216142ac8159298a41343bf8241113902de0268193000a3a0c05b820f23ed02de0268193000a3f2407c84df02de07943ca91bb043653c405b9049091214e4a79904d20b2171c3d994c71f31086e002808b1f32083ea63801a832700147e480f902de3cec0c98f5703c30794764879283273cec0028fc901f2083c82b9497000a41647e48e231f3207842a0854b209a086c9eb94df03a2167482083e7205e064ca2e421b800a41647cc8fc901f205bc76f84bd0436079415d87928437001482c81e10a96413422f85411f920554711903f043646141d383a120820f9c1129365270e0ee4993902e844b12bc8b892fe843700bc0d641e1800a41647e480f902de0554711886b0efe1e0c3bc88030ed21f9c3c981e5207e0784826821b1dbe12f42ee85b107a241049c1927d0742000c017811d06ed086e77193d729be03f433182ab03a2128478e82ed0cee51b20f0cecd03c25302107c00509be15bc2e340058b76414c0028f99023616dc82c90570a8e115477f80750a261dec3bf91bb0f0e1da41078f3b2b22086c741950b095a0254a798e808437046c079808b036e51cc0d0935d05220e3c1a083c1207d083e2db905720b2151c0028f99023601d43bf87690b76414c0c4820f1d0603cc10d80ff04723b7a10dc45502e6011c2a380750ef24ec4120877f10061eb410d848f20923d0482684b7058d086e12094c109e2413430b893d20b5083e2db9057000a3e6408d90590a8e16ec82984551dfe144c711818902a604749ee93bb004a01d43bf88010ef61f3c3c087a70f5a0414a81950b280612248248291018e41342fb905b1782083c1af8ffe83c33b7c24494de800b00140f090490b76414c2db941120b2415c79d854708aa47b2002c5131c3a3cec0f090490b76414c2db905920ae151c22a80051dbe03ec44a886b209a1dfca79880309121622002d0591c3a3cec8298e2301fe070ca97891304ae3a0c33e84b301e6086c24490b10009086e22a8547022a05b4275934110350786204822503c216dcac841e1844a3cec0b685bb20a6086c711822d046654bc74180f30b6e41640f09056846716ec829822d0436113c76f80fb29a908b625982571dbe12f482c4225a0b2387428985bb20a6086c22782051dbe03ec25e94d48437122424795291d05081609081c325f507f6a6f939b1dc507de71191ef27ae3d5a0f1c10503c644420d8c121012e064470181b083c700a4001835d207d00a60c781051e76078c7cc811720b216ec2db81eb20a6415c001817908aa0d0401481411e721db47b691bf038e3b7c07d82388053144cac89509095a00a428f80ca83c7388ca978edf020a41642999053097a03ec04b950b2a52122479d91110b6e070482b95911eda05e40f0c547235d0766134893c83731f8c75c41b5800616f42db8565005e0b7497c803c8347160c00d418b8b42040a0b8c20510d505ae32a921d249a0a6a0afc04f23fd05464508825114620343b184fd0ca61b1420992bb21c2215c25292ed0a3a093c22b8a9482730f34879917881471234051411984ea1fec34986970b962612084d1330d01040639b939c81cb0c4c5b740bf86262e5405f959f171d02fe1898b95062628241868b53060a06bc5c191491551029e401878a8147199c325827113360c4c93788e107da1a341f8824d08ae05ec216409983fa514412f94e8810b1aec36e947081070714819407f805a1b5a03dc737147d017614b803c80930a5c50c400f81de12e400740278036) (ReplayFast.packedGroup 6 0x3620c2c9fb030a2bfa119c3bb21f208962de85b50035068e1868004801b00340d14015801a0052013c00d004d006e006801a821f003408740a5801a029210dc00d0f7907de00682d6839b00344c041b9801a0c6a088c00d022106ae006914e82bf003482140e3801a3ed2062c00d28f102fe00684e4810f003445c4081801a432a038c00d12c101be006842280db00343a9406b801a1402029c00d2325013e006894e809b0034434403f801a250a010c00d010d007e00f892715b5007e00f859f15cd007e38389fb15ca003457386470d761c2c4538749003e2ae43e383cb061a0fc485481df0035007e3e38ae707ae007c56a4011833e191c008870e803f1f1c1e5864715be1c3c0cf8011913646248788394801b057c00687370355003600888cd007e23e4001804d00a6008426b89a3139e057c035806f001a0eec9ef8327043624ea008c15f009a014c01084d7007e2334027801111de000c00681f707760202008c02100a60134758806d02be007c2cf8010803f45944569177003e532c4ef401fa2ca22c4409804d00a6013c01085ad03722334001815f0e02135c01f806b003e01bc00681f70776038c2d093df0a920314193830b087a02fc0e6406d809a014c01084d7007e01b4035806f00e22434abe815f0042014c026890703ee038c2b8859f11ed07de0af803f00da01c42cf858c82bf0134029802109ae00fc466806d00d601bc038896b250e00f4477890b121a4bdc47d403f80a6013c2b2803f02be23bc0108053009a16d4758415f8042465a01fc15f007e170c0d5c0530042013426b8eb112ad00fe026804f03aa07dc125806d00d601bc038838b13922334001804d009e461448a402184ba089447c8233119a014c010801f009e16ec20785b30b3e06ac125803e844b08cc11288cd000600bc2dc8638846708cc485823900da01bc0358071250e243433388fb25ee23bc27988ed2b5223e40fb85a48473240c119c2250b760ffa112c23923d608fc11c88cd00da01ac0378071139208941d0823309f2168401e825d8b66057a119c8cd00060474029804f09ba16e42d9871d046508fe11c806d00d651da11cc5bb009a013c0ea88ea8467159401e422d87b20032112c06d00d6008400f804d009e01bc03881ab1df2272210dc30d125d083ea4f886d0a790736029804d039a412a008c011138d07de2c1815e83c71b74a12852481b34b4c236918304ba1b9c33a84112aae484c2c392d113e225a404384d509ae4ad431b80d911c6133c35485f0839b3b7425c904e836f0c844f9800483672fbc5c4897f1a1504e60cf923682030c1c50840cd861a2862024c0cd02020122066c0cd000628e402487370cf21ccc1ec80cd000604e2066c049019a06cc89b87a5052e0c845028313000906ce39b8048819b01242cf8cd1019a56cc89b4171800628e209cca19145628ec3ff8a2080bb47741ba889e8093012402e91a5019b0a5c51c405d809233e40b880491946012402e83cd04ea339c67b86bb132a28e202ecbdd0093507409c867900ba06cc06681cd036e19e40668048839b53b402441398cf201740d980cd039a0f6c09c41cd8cf201740d981cd019b0c3406641a988fa06a20e6c71f039a44dc02441cd80222f5209cc71f29a20044a0e8bd4819b191c37f866b04ea0f340e6870b0d261a5c09c9179019a1f84423884f227611c48af41cd84ea19ac37f88a311361f1442390f1053244ec3ce80cd09be4e920d9c1b3052e28f20d9c679125a07340af8679125a0734a7686e519aa06cc41d41cd8b0633520dbc6e50b06141c41d85690367072400d41a98cc6190a0c9c4ed029d01760b881930e3e1b8c92d902b002228ac02e955725a62fa469486090cd60c347be4193994e05c61ec90a907120f641ff801a82df123c2a741698a7212b431f415da17a40a41d7415584a209543444073a96e01ca0a7c321000905261dd92a10cc2380c81991eb075103f625e8eec8147199c1e780a322d1004e08f801302cd03ee1af945081e70d5c35b40cb8006286205bc34102e100ee2ba8cec8053008c67640138aba155c0a7400f81d647048b54005800a3db4711801320ae16dc2d9947d1f9241648298f3b01f200dc0ba80b70076419c7ab80cb024e025c81f80071dbe06a425e8029208215742ab855b209a1124007884d0b620a141648751270606ac1208bfd0d6d032e0e681f6807702dc00990570b6e3f240028f6d28fa3cec0ba85b320a603e482c81e50f261e643fe88030076160c2c2855b209a12dc231846f29821bc4824403b816e00ec4ff40b78026415c0028f6d030e15040b4803b8026415c2db85b320a600147b6947d1e7600a476f94a920ce3f2407c817503ca1e644019059016e025407e803b09662a0c9ce8e18816f00147b6801320ae16dc2d9905328fa3cec0148edf2952419c7e480f91f32045c894851302ea07943ca91bb030e3a0c1b1815d08ca12240a4841e8077537ca848489299a4122014cfc920b200147b681870052539c7cc402982ea06cc1aa4013800a3db4027856f003616ec82c80130a82150c8269455000a3db40b28f9920a6115482c81830ade388c79d803702f2045c01d8e83020a52b40038edf01f612f499580d10ece12243b88751019609040148f412b2204fa01dc037000a3db40b28f9920b2414c0c180f3036e)) (q (ReplayFast.packedGroup 6 0x16c2329081091e0fdc13484170a26173c37d8f4f2a2e002202dd08704ca016c7a7807786be48fa02dd08f0ed2422c74b80f5006a063c0bc8f3100ee406c02d80099f52002406e405b8ebe1da474b90e700b61064148831f1dd9037681481c31fde3bb2004c4b30972095c77640018ff21d7c07a8f4f088a117c22d908f2102519c0bc848f0002106c06e80b90b9e0024148948f1102092480d415f888a117c232908721020fdc247868e828f08ac9be81fb0672051c1b640b78896114484383fb210101ae454840904be38ac0858087211e01ac7a7946702be41a40c781d9210e17e49ec8f770a9202dc1c1406b810e423c085825f0312047c090926900d63ddc7d4942d210e422c1738549123e3bb20afc087211e05fc1ba8025005a10240af946728a20abc14482998b76422a144ce971e9e22a4715848f05123ea42fc812e85131dcc9b3426987ee111c20a421f8dce16320cbc0f903c904267c38328820706e413f866321a20b04060821f0041026e5178109020628f451f86690c9245f454486bb0dba37ac135826d1a1e182c512809b1491040e5178109032e09a4144810314310a2637186730f8e0f2c18682750dfe11cc33486491b0a253443787e10f3a0e1a134ca4f149a0b2435d89731431042600b807b851228bc134807b02110a1e06d8a1282132a742cf8225151229cc87c94e302122a4203dc289145e09a403d80150b3e089485a90f9050e16ac4288a8480f701ec87c859f1526214453b428994760a24149c5b30b76006a144c717002e167c5178269216a0a1c51f885108e619a40958231116238dc5424287999a16ac53b427781b6282a00ac5b3002909b650780db151909ae119827684d31384517423391364314095c9fb0cce28d48f08a33146a027ca7e95bd143202fc51740db9476192c18986dd01b6083c88b83d104d2286206dc60b146e04ac30486dd0c960c4c333914d040e036c1fe915111621efc14d82711455036e095860b0c121b741898291146e08cc8a69217037e514406d8875079627ec50c8099056215ea095c12b07fa09aa095c12b079609ae0428a3c82570a4438f8739058e0a24304864b0cce1bdc51e812b258e27ec45195c5034e211c51a8287093d09a66f58a3d1456192c18986dd222e0f2c8ce864b06261b742f688711072569c51042098236276a0a9c3cf04e25412081c6e304d5033e1dd93de802b16ec00a40b5947e000c574408d8526104c27e808d04d202d452880031c3e31bca538820816b0b54149847709fa09a408182830826193c4fd8e1f2496209c5a683bd0cc2132a046c26d04d2033c2e98299104202346b58a5f09fa387a046c2991042202413680cf0ba609a410485d100720cb416a82910d9611dc0a984fd25da387c12e851d092203d422c88e70e9a46eca3980b5011a1dd214cc15304d20a648c4947f147d0a6687891891ad6297c6e286310f5d033e067863105ae462414c8d6b0f5e297a14cc2d7019e18c43128269065a0b54148826d0d96054c8c485c90dfa13f420988bd25761804a02947f0f6e0a8c42e85450dd2203c414849104ba03d414c849485af09a442a82d72576054a067c0cf09fa054a067c269065a1b2c2e486fd05b2033c3db42d984d2215416b92bb14ee55543f28dc485af1f441968d6b1abe297a067c26921e2371452f826921e2371413685c90dfa11dc327886314ee104c95d8601280a0ad442e84590a8a203c24880f50cfe12ec06742d5947e000c1348b0b1652000c87d8ab684db054c136829394be000c585426d84d2438442e8829082613f470f8a3e84d328a40018ad284bb13f4209885702f214720dfca3b06f22882081c003147d038666881bf01c2097451880030b421cdc081425d837e038412e82252582062c00183d5143229dc9b78a7284bb08940df80e1077a43e40c5800314dd06fe11c80e082a729dc0018b2881c306fc518838501c2054c12e820c82a7000c85e902902a60894022420d844a00120dfc1bf04662de413083bb03e206542448a6f044a4e220f8c22525f106fe0df81f1175e08341dd85a11ad62ebc53b90470166089474b420d98fe1f546eb41f18e6e463439b826c837f199c3228ccd19a61b7435e860b037e386c96d85ed10e221bc436881f107243142eb923d2a6611440bf8579106e1e9c149824d0cce19142e785c90dfa09841bc8477070e07c4106826914450a4e1dd833506d506fe66986bd060a09840df8313052616ac556914917350a4e8e1860b0c8a1724333953913ae21cc99c88b108a205fc3b18847132215e42eb86870bda055441a84e70526245ca4742d18d7e1b0435e8c7885730ae4907801a859308949ce8ad483c717540f142c78626053a162c00315810afe0018ae08577182cad342b98b3e4c4a15bc13b1e2d0aae46d882710ad0a8e36485d90a390a669178830852b34248ef8c6284fb1af430586450dba22c44578763108e20e44d490110bae55842f6923d23ba13fc228820905a909e68ef8d3c84db06fc0a7426ba05627ea134c003158e1f5459042618b4232b212ec3131416000c556420f8cce083a11cc2250f4905f635e86dd079e0cb41bc8317236e202c326941b047205f43f4888904120fb4ad380f70c220c62125c041029d08fe70191d284730cb41e787df0691052608e8e030f4a0f640a440d98882) (q (ReplayFast.packedGroup 6 0x3f8402d80131eee00247a7816d006e011c0128eed008602f41669095211600b48488751097a1d9c92491ad01a612241868d81207d010e2db8fe100b6004c7bb80091e9e05b401b80470086145a012c025008700b42d9908a805b16dc7f0805b00263ddc0048f4f02da1124227908721020fec0f085b70012433c16640258b6e3f8402d80131eee00247a7816d006e011c28b8741059a425401287791dc6000c0e8886b1c0615040174025801238ac9eb82cc8013009414c80250012022c7d480e701fe3bb4043908f00263ddc08d909110f212f448780748013021c847845500263ddc023800902e600b474b93b10ef2022c7d4811b008500b60048025211e004c7bb817301163ea408d8169210200b4776892b0efe010e43c8074805b022c03e8025002638ac9eb8ee303964c4443c802f1465002684780250312090402f802100863a5c0b49081005a12240269093127a0024843404d84aa0134834402d804a05a4840808b1f52004c7bb863f0f963bb4139908708c2424c016825520d1010e1208025031201ac244848f210214e4262805900a60d7c021909280d7017c847845500263ddc0458fa9023601ac27888790b7e206a035c05f211e11540098f7701163ea408d80250312424443c8f39041201d428986170efe4eec849880300d60764a6090868117004c7bb802502424f2484781731c3a14e48408513040a167484888791dda54a40638e9680fb00940098f770a8201f48408087211e05cc0458e1d0a26024c74b85bb211603d410285a701fa4242063c0e9097a169a049c121222a4bf40e281b0811701f48408087211e11440098f770a8200940c48e2b1f52046c848856500ea1dfc4018f390412144c04586e50b76483c8458093020a18ec31f9403091240cc2c48eed27ae072c83d859103fa040c2f993292a29024e0128087211e15040098f771f52046c848807502e601f484084511e7216ec845851327761de40c480471d2e4ec4120838b00d5022e01281891c56144cadd8130810f16dc012407d804a16dc009843f004a0624715807d0a261b9c1b0407d802615942669091211e00940098f7721161154a088f391f5101de10a8740809b094c1278249207e401480d82af01f500b6849824f0492401480d835f06e50096848801b1fc2016c0128531003500960c680131eee3f84715814d206e24d4016802502263ea402590870f66152c10089f9081e1dfc867908b1002031c840404b88be087a009c013009a006a009c013009601f40268fe1030e021c94494551e02059c7a78fa9022605d400791291dda03e407b81d3211640fc83d810f1121004e045908f0a26100c0268fe100b6022c8478087030e144c025807d210e01dc845844902ce004c01681e50f361e4c24487fd282e52ac840408780960134780808681170134034c56f0035016e078805b1d2d012e2a0807d009a3f8403b908b0b8e03e42ad8583210e012c224808b1e9e00dc0ba80eb249201a424487f1012503ae0268fe101163d3c0ba80770b8e156c84385850b06061c84585410482008408580eb009a01dc2e39391010d042e0268fe101163d3c0ba80770b8e156c8438583211615040758087059a073c08384c681d7112403e804d1fc2065c3cd879309121ff4049c46329d642041fa9416811701dc02685c70b061574715893480ef013403b4013830e01347f08e2b02f605d483480131e9d01f60268077009a12cc848908b0b8e12dc085404da12216ec845804d00fa12f41408eec80fb01348f78e2b009a22dc7d4811f0b6e423c2dd908b08aa04f42a081c71dda03bc99587670fde20cc9dd8745289214e428990810af2118c0bf908720d20d4c2af404d8b6e423c2dd908b08aa42447a78179009a01f477680ef097a022c0e080031f520d0408b90e701a24cac2448767260a1dc43d285df028101f60268f4f1c5652b403e408b809a3d3c0c181eb020a01f687380ea809b16dc09e8541211e16ec84584551e9e00647d48117100a519c289804d1d2e12b4a79809313f501362db813d0a82423c2dd908b08aa3d3c00c8fa9022e2014a33851302f200dc07a808b29de1224a7990870096024c03e9069009a0164137900521ee424a049d0910b76422c84384b7038e135c517408b80323ea4045813d1e9e045c3ae87590f0a024c0e481a120f61cc474340938b6e423c2dd908b08aa04f42a08f4f02f220cc2bf80191f521dc4049807d120904f698181650b6e42440e381c928aa16ec7d48f4f022e423c0bc8eed2116115407784bd265603443b384890ee204f4001813f145e144ca338147a9e6135a09ec341253a00bc09e410ba4c2421a035d069048e094412a824d00b2406c81f9093200a01ac84040eb80323ea203ed32300fa444206ec291058d0166834824d00b24012062c24d20d1021e9018181212901de2d9801a80b738ac07c80f701d6422c81f8eed29be3b8c331849d054e13241718e18807f00fc3754059a0d238ac123825104aa406c81f909303f600b40a3404d9e9e00e4103906921ae0da412691db118a49e2000d08b1d2e03d40c7810b0002424c0ec80c5010e421c840908f091e002602c909080031fe48458e9701ea01341328001200a057c84792f526463dda000ce9721160134132800900ee0002004c7f90ebe1da48458e9701ea0134222818f210e) (ReplayFast.packedGroup 6 0x2641de85a10b3e28844fd80a1195a297c52091df14b502860398225002a168436790f90b3e01ec050812729e6135ca6f80cd2772144423392ef2049033603982250b3e43e436785a1002a01ec05080cd1431049e03982250b3e43e436785a1002a01ec0508a1924ea0336156830d0419028613f80df09ae53cc4d79275055a17ecaac409980e6089400a85a121f2167c1e080a113f602ec1ea80c900f6026406f814722ad032652f80db141102ee19080cd0419028611285a10cb2167c3679587019243e408580b700133e0c00480a080e702d403985a10b3e02ec05ec00300a62c8c5828af7159e03ac59b40bb8b3e292c5388a2123be33da04eca89199a477c5244073844a43e41de859f01c2042c2d0805102e227ea028c07300062c1409d800319ee2acc1bc80b31e860144728407381762b3a025c31304c233341878d2c808b0ac4a07823d12b9002e1dd8003077a468c1de83bb0e020c8438c813f027a0a4c085859f003604a407082291d4e497c005844f00063e0c1178e3f1e2a42f419080730b56061433e809d025e049c02584d727520c7c12082651ed2011474f8ac102de02f209fc3bb000604f459a859f0b420eec00183bd2346042c66685cf0452006c92f800b08262c0a09ec6590b3e43e436794350216168405b83bd00060572098cbb90aa22eea091cb3b03de2d32061c9fb0f4a168455a859f160e030c59c80d715f104861dc800081530d0405441198316030a086c46b021a008208ac6090c1610e4038410f800606fa085c59f057103ce08e80f2820f49ac33d915881472bf459e8ab70d062ca2038ccef15c228dc672801f803e045444d91890e1233cc0388cf50092330ca658cdb234a2f6c08c829f1941007e2d0801e80e3043c5708a3712ce041c08587b90fd221b444d811500e208e41e58b79028a0c4c45683ed07e21f741ba81df0146006c650859f0b0e0cd41dd81f126d20db2038c10b113621b451b81070cce045411c8b7922d2182437392d300e2330c650827b19c9045667987090e1d043e15f8a36820f041c678401f803e3392083c71f007a16840838cb2821733948628ae1028a0f3c65083d117b646240878cc308f256f42d5869b0b36065416f810a821f4314a998cdb15c205141e880bf17b5042e0018a36803f32cc23b8cf119de007c67a86672476336c570810719e61fb46f589c11985007e6598cef02162b8400f8003234a330c5ed92992b622de443787dd0e86533c9fa8ca1029233ca085ccef15c2007c001802f00d6330c701929916f1041e672859f044a28dc6678003020e08e43a38b7911661a0c2928ca1079618e2083c4fd20ba51fc0ca8ca115c24be400141058882036492084d70aca4f3400d40e38c820a3c14680e28203063c1c2928328d20cd41a8825b27260f549e582a881ff0f3c50340fd81b628e207dc3c7000103e61fe8a3e81ef058c51f40958b42000c573809500060cfa04ac00301d21c7c95880f70d422fac0ad8af115761c149ea83c9012903de001871f166206bc57d87050e7200041e48675050606a2075c34b054103a60018ae481cf000c57a8acd1682066c59040d3a7de48d2063c507127100260c78008818b115410440bd9ca20d1c73b40bb8006288205bc00324fa06b49608122814305dc0f640098006002204ac7390001024e14a8d7c80e72cf40398b42811f036c547408d8dc20cca045c44101b21592043c44101b2135c2b28025003501f60728c97079e3b3c65940779432033408040738a260232026c6a9009901b6364825c80d70a5c1164067814201ca00fc049003d0186168883c80bf41ac84d86ef213d016e84d8f7921323eac19e909c80b346f46804053991e2cda026c6ad0a0e0d82021c46d154100b60ce8b3a804b03fc0e393368027000c72c83c080134c9c0f540018002002402d8fe0801300040048eed01de0a62004c00100c2039c012908f00263ddc0048e2b005a54bc04a8fa910f25424a339462805b000474b80f505310006012801310f200b4012908f00263ddc0048f4f022a010c77f805304820134016804300be206c012908f00263ddc0048f4f022a144ca3380750efe006c0c785bb2122422c02c8eed01fe00047a081c303690166012908f00123d3c0098f77112a1624ac99086800338ac8da93d721260004129800480a700b40218025211e004c7bb80091e9e04540b68037008e01da026c02d0086009484780131eee00247a7811502da00dc0238077004a423c0098f7700123d3c0b6805928ce1f22021c025211e004c7bb80091e9e04540b6806708aa114422c80b72116420484980bd043641a40ac87810ef61f643b7804321ae3aec2b983808087128c86e402d804a010c01680130aca28ca021c025211e00247a7802d0086519c28980131eee53cc24484a3095a422c74b8455009a014c7d4805f0eba206c04784eb1dda12cc12b405f80263ddc0048f4f0efa21aa029c1152a2e46cc03a404d804a006a021c0131eee002405d8f4e805b00940098878804b004c7bb80091e9e05b42db8fe100b60784012802d210d00962db8009212202f484582cd004a019c7f0805b00263ddc7a7811502da12dc2a58ecd02b23bb43bf94df1006146a016c0090b6e4254166802508be00b40a1810700da0314802402d804a00141228253203617ec84940258b6e)))) (q (q (ReplayFast.packedGroup 6 0x334465a8cf70462012c05f8dae809727d40cf8ca2802b010c0208239002a012c03b80db019e281a025c225003e16dc2cf85a10472012c1dd81f1208e40dc166404b809600540218239005642b4112801f0b6e01042cf83410e020284017858500a600141898b79011e2e12029c11d09a619dc37385ff0562100c1bb82e506723c2a025c015008608e401582250082168407280050642033c03e8d0c802b010c1128041002a167c2d08239001200ac1e7804b019232b4072819f04f6001403d83210f5e0be423891668097010c1e7801f0ade167c11c8009005612345bc88c300e6014c0254073833e27d45d6401f8086168411c80090036077c0338073003e0f3c0cf807b072a468487888b50fd2454c1f8869b20ba039200fc04300e608e401590ad003e01040338225003601e42d0859f068201fc5c28b83011f084c040c4130d92199c36e860b29f64e041f280d280ff02840178313000a56b412c8267056101ce00f804100ce006c03c802f03be010c2cf85a1047200240398d271a162e2427e84770786202440891890f86441c0d980bf0c6901ce5bd80731969007e020801b00f2019c0ef80430b4208e4004802b16f2007c6bd80731a8901e61128639038a07c2039c3cf0271007e033802b0082007c0044067808608e4015806700df023c5bc4067808608e403b8041002a1684037863722ce019c07e8a1080df08942cf804b0b4250d407e80ff14222824029d4fb050d010e0208225002a167c2d08239001200ac0218a93142e297c53b86c9082613f403b8a9900ce0c4c06f9167041a1714037943514a209c446d82ab104e04cc28e81090ade489a021c0530086167c11c8009005601cc5c68d2d1a92353405982271aa101ce02082250b3e168411c8639077607c482383d5038a006c19089f3206e1202029c043044a168468883bb0001010e2d08cbb0b3e08e4004802b170211dc0ff8dd31bfa0a74a3f4041844a167c2d082390012046402089fb00862adc58581ff168d010e6a680a31a2101064fd8009044a167c08c81ad0b4208e40158157154e2bd457b8aeb15de0c4c333848725322efc57886092a9100260218041001200ac59e8ce7044a167c08c845d199a16841a0805316f202a4a7d957480a7199c112859f0232117418980052346006c2b780c311862cd2021c009008200ac2d08331159655dc4fd4009808208940c581ad0b3e1e9400a802b0216014c039807904fe002403f8081003641dc8cc91e300860f849e740818c76384a03fc2b3000101e611287a50216167c66680410316014c03c813b058901e61f181ad1e2e31bc22e8f5280a7014c5464073999a02d4644827919ed019e04d80c8809709dc538404199da012c02080031469010611282390b4218e41dd81f1208e0f540d281c5003601dc190804126b61202029c09d1449012e025866d0cce00545438da7010e00ba025c2250096014c05480530b42327c67b848d1aed014e025859f199a168411c8c9f079e00ac36e9151116222bc45688b50ec620343df88250fba1d2435f83cf00a604c413883930d4653d40338def13ba2a1c6ba84130c2602cc48481530a3a090c2494067846a09b2029c053041e2dda029cdef21c235d2025cc9f079e00ac001804b0dba45444578839144a2a1415d8a868097000c544402b805608940398659286a08e42d0859f0096014c03380a31615019e0408053009600ac1128073047200542d081b71976019c94c8cca80a733ec025c081009600ac11280730cb250d411c80150b421c0403c807f015e07e402940af802a01cc11c802b0096020403c807f00ce339c67b82311989014e0d680531cc602cc582407f815e0c4c11290f90cb250d42d0859f000a428c85e807f016e56b41d78ea7035a019c65884e1198102de1118267229902be189822521f21964a1a85a10b3e001485e80af035a468c1d7807f829a0d9403f40af844a168432c943500ce02bc6558683193102be94c827b0462343203cc081009600ac11280730cb250d411c85a1064202bc05b800500f20c243418bce816f02bc112807304720c84040804b00561964a1a85a122fe001403c8307085e2f3a057c22500e608e41254081810201cc11c8b76810301cc11c8b8100e608e45bd822500e61964a1a823901022db2050cbcf01330c840d1408180e608e42d08b6f0056067c02584fd2aaa01ee3a388b3108a46843338898809701cc11c859f16e6089432c859f002a01cca1a802b0b4232b40258d2701ba4a64689806715dd012e01582250b3e33342d08cad01ae196403994350096199c668404b8096374a03bc32100ee0832015c9fb005628e2033c2250cb250d42d086cf0b3e1c0406f867d22ce019c26b8641090653cc0409217288e11842fd81cd2ab217dc9f693d921c900ae11290f900e608e400a85a10d9e167c32c87010176032403d80df0cfa459c03384d70c8201bc24194f30102485ca23802b08c207342fd801b05a655647fe85f7202e42f49ed90e480e7089408585a10d9e43e42cf865901320ef40508003016e03340398afd16522cf45698c6f01d501ce112859f0b42042c039809921f20ef405086cf0cb202dc00180cd15aa00ce0018667079e049c6668ac7015e00ca093c0031582000c1e7813b07c23d4a066c003195a2bac5618b03033e0ada050c22521f2) (ReplayFast.packedGroup 6 0x57141e58e03006622943c788a110720cd41ba83e7037604cc1b786e7008a11d4304804f00ba0874672401d87a21b743f6801d00fa2f4a00ec0030796380c01988a50f1e228441c802b066a1aec16f95c5032a069c00e80238de61824022401d8caa000c1ba83e507ce06ec85f813306de081c0b58631003a32f43028cac80130144004808100461fb43508c99005a328a011c051001202040118ccd2592226c86286dd010a4544336807d1b4d020638f803c80a31c7c0288009007a33a404392c90d8a0024001871f0fda1a8468d92b1192e194c0408819081236ac0204087999a1a84694405199d22fac3f680e919be2b940288195198e334cae192b1196d014681982df00a101f61498086801301bc004807d0d422b7a03ecaf315f22fac3f68af115da2bdc016c9c11bd50026112806f0e3e01dc00483cf00f9002601681ad002a383c7d583e327aa00247d8408d887233d2025c04b0001020e37190d28103301c8ea8d3f1aa2262c4c38d291a8e53740a8406f811a01bc02c8a3e80df28ac51d83cf010a28e2032c059147e28ac50c806511364bcc51d406d8d7608cc9fb406584ea0f4c337872280c708943994051844a064a00bc0831c05002e1128001007a141c2c195470a260894149803d0b3a01cc2c180b1013e503428381e901660204165829100060d042a0929f004a058403780170016014475f8f951f5e3eb47d580ef0bba1154014801f0ece1dac3d188330fea1f9c03285790b1213bc2d886bb00c6199c1c88502802f04742838eb10ac2005c03691f301e6381c25e8e2e80db3d04210861b0441005e2b0811d0a0e38c42af80f3066e39c433b81f68017167401e8073004a07a494f8513044a0a4c2c180b10a0e02cc04082cb0a82000c00b90b9216a427477e84550052007c04880ef01aa03443b3876b10661fd42bc84ef02f20b6c0058f5c802f00f42ce80730162027c28982250526160c28381e90166020494f802500de0b2c00183410a82028c00b909921663bdc8058e2d0052007c04880d50b1e06640cf87670ed620cc3f380650b624bcc35d86dd114221fc0f98756802f00f42ce80730162027c28982250526160c28381e90166020494f80250522005c036909b1df600a40488407033e1d948dd80a10566085c75485391d8a02e2050d0f5193101be1568202802f08942ce803d00e600940f4929f0a260a4c058809f0a0e000c1a0854108aa005c014801f033201bc70380a10af220c43b781411d661b9c07940a182fe05e477480a11d6501be22a869901de101c96f87670ed6228441987f50fce20e42bc806509de16c40bf86bb0dba0454379401788aa00f42a08ef100de005a040c03d0a820f7c2c8909d1f56426484d84551e723de40128ef100de12f400bc4070ece1dac41987f50fce019427785b10b5e0214040819f002d02ce01e80192a8d02c601e86230005029e053814e811f036c04740098012048a016c009005900f6004803c815f002488540ab80124eaa054c0091365029e0048b60814700246fd40a1801246c204fc009078d02760048ca681370024675409580122b9a049c0091535023e0048a14811b002451e408b80122a7a040c009199101fe0048d0080fb002457d407b801233e203cc00919a901de00485a480e7002400685a4801751540ca811f0a7201cc0058d3719d901ce0528335076e1584071406f9de203bc84c406da16603bc77d40678dca0894889406181b2006a02cc22524b501461128fb0809700241e440438012010c11280150002188c1e4404380121c7c02184e9007a12aa021c0090e3e010c519803d15b9010e004871f011a28d401e8ade805701445b88043005602fc55240438012010c0258aa480a300245bf80430885012e01e8a04808700ac0fa8041844a0052019c86125e62df2015c22516f602645a8401f8012016200bc0091382005c00d856f0b06169469586050d7e078a00bc0170882135a00bc1c70115005600480fa802700241e28000801703dc16f80f88013005c2d080530b3e012c00a8009005608940058013195a007c08580e9000623d45638aef11e22c84019817c803f28845228a6f14e6235446b817d04fa04aa009c015001600ac2cf80610096002427e80131442010452683cf065a007c5264041802a288402591df1455004e0048013002a002c2cf804b005603a4073864f010202f2009c00b009600540158093002603a400a80031586012c8ef80408027288452088d114b6234c021817c8017004c5168013077a00541128003001600140728b048027167c07083bd009600540158225002603a4085800b000a0144856831301022de2009c3bd009600ac03780150b3e288400480e108ee0ef4025864f0826004c420883f0e8e1d8c4068825069a22cc86a90e109224bb4036812b117e284c22b861301ea08c48d640138c9e00542cf8a21001203841de804b0026284c0408a10802727eca7182a10826193c23b84fd0416036cae58601056a217405880ab101e20a4248885708aa04dc27780a70025012e00a80b480870d0c0954041802a000c004809515d5007e04f86a4802b010c02082250b3e168411c801f0b6e0054033804b00a60eec8bf80730776554488183df042101ce9c390371f4d014e11280008097019c00a801f0ade010c020859f0b42002401580cf005e)) (q (ReplayFast.packedGroup 6 0xa4ca0680391f060b340e8910d04fe06e408880348073005c00e8013004600bc00d858500e60a4ca0684a1095a03046d583df020600e49c180af127e4de201cc4010cee4e6a00bc01d002e006c0248293000600f419a800f001616140398023007211d42ab81db1dc60a9401a8e9504c618741b7821d0a1e178c01f40398b0a161c10f4017809200740018017007a008c01c86e7014900e6024801d007a1504001833503d2005c084802303ce16dc1498019038606442b2800b00ee122401c92830202096c167804c807300141b792691d5a00e47bf90af12323ba201dc52727ba006a01cc00d000a0f9485340359f1a0032019c00d00de012451f806f001e00cc0368286806701bc024808b001e023a013c013001e08940254025805a00740ee85b70aca079c2de85bb0a8242747d58f792136016c84c8047023605cc03a8513018a1dec3bc8077237612240128f530a321a4484b84ad1d39009628985bb0b7a42642db909b241e00049a6836520d6017c8048461204a00e412686190009003e01d801d00060a7c00780f70065003e0128057003a0a7c01d8003001e0e14027870505220b2cae282251dd24d7c7458035004e556c9ea831d26c9009e16580031506150402881e702963d0c00c8f6f10d61dfc3b485dd004d00d601d804f001e00941128385003a000c16582911dd24d7c745828326220acc17f402580ae007414f800f0076000c1c28041004a00d407b80df00a5010600e829f0076000c0078385009e010402a80f7044a41aa02ac057003a0a7c007803b00060e14a91805395060894028c01b0b0a161c0dc82848083015c00e829f0076000c007828303860edc01a80f701be2a0c2db931c806b00ec019c035001f007401d800f00aa0e140278057071e000c0198041038a06240a58113044a3e747748f6f012206843c4878b0efa1da420390710b8241cc2a38074808300cc01d800f00aa0754a21801a806700ec00781cb0bce006a007c3cb0076013c02e8a21003a0a7c1ea804d001e072c00680410cd6014436080690111003e00e805d00ae014c01d8385009e0e3c03081d500ca018c02b803b070a013c112801b1fa200cc736800e80cb00ec1c2804f00c901860e4806300c201961128ee880c708947ce4061844a02447a18f6f022e06843c4878b0efa1da443584070a8e41c42e0907280a700ec055805280bb00ec001801c80af089401d8385009e41d2028c26b0125010654e8893011500ee1128120806b0894027823e802300340098225002a0044304860b0119004603f8225002a191c979889b2312228441c86bb002632a4008819f006a1bcc34d869d0b3218c43104035844a000497988a50f1e226c878837507ce0f940dd8f7d000a04cc31582ad1fbe0e62016c1d70039008e00e8023005a0f7c112803181320132016c01d044a0f5400a402b80560c4c016802300fe00ac01683cb0136199c138864b293e083c246899b0fd221b430483f107da4ffc01a80f10d1a05540bd847908ae1e6c92481af015100b6011802d071e0f2c037801119d900b633383cb057a00aa011c04900810076006802300922ba404a801d15ca37ac36e8ac1012a191c57292a9114e1d244508839044a00741bc90cd0ade006c0ef83f30d0a499c013c29320e1008e0168ad4803b009c0168095003a2bcc112957100462bf200ec031004e025400d858300920072018c5bd0075009e0168095004e2bc45798beb15fa014464b865312de00c2028c02d012a2fac57e859d15de4b2444d918900ad009e04a8225004e00ee00083b90056003418991a3000900b6016838f00270894009402d80760254016870d1136462456f805115ba015ea65803180622b62028c02d071e019a016c02d003a0252016c051005600b44fd90df012a2b5c96f889b231243c456f86a100ae2ba2016c02d012a01c48f4889b231243c402bcadf071e27ec0cf83950796041c031402d95d202540168ade807700ec04a405185220e3c020404f821e0492026c04f00a2013401540519c06032a026c04d0019013e065805300920ee40278225036d013e1dc804f001a0f2c9fa889b218a454c92886e117ae2f642d58bd30a8208648c192d300c2041411d81e7021901260fa8048809f0894053404d844a0372024c237044a1f1c1e5804f001a0254572804511260484560404585960262021c6b100990036571804519a201ec02b8051009228e40218003007a005c0064057809233ea028cca30092339c03d8cfb0d4228e2024cae3009201ec0288ce70fda01645a3405180b2339c022807b00a21fb46e94051801628e2027c6e326f501260248cc4808b2b8c03d8513008a013c01e8056809f1f1c112939d07b201ac032404580f633dc11292f3113601143e3939d23220f2c0328ce708f6328a022ccfb0a2601ec0048a3880771aec5724033896612fc930906e80630894041401d803a2ba2016c6a113f500764fd80098e3e002401e803080130144004801d15be008e3f6807d15b100760ad801d010a2f7400182df032a4f7c1dc95c50fd60cd436e86bb006600ac999889b2846462431586290cda008c1ba802d06de081c0b58305229233044118cbc805b4eec81b801a80470fbc37a81df00d10076001871f0dba1aec1e58e030066228441c801d00760b7cae281a70046000c16f81a7032a) (q (ReplayFast.packedGroup 4 0x6c039802d0b0a00ac33181d5005a000c13f90e505ee040c1b2835d058638a49df4009800a00041c7801d005e0a4ca068007008616dcaa3400387be16440124001803a000400380050526000c007940d00b2002c9b48011004a00240144011804640cc64f400f815a00f2004c00f05be00c2003c00523de060402c800a800300040028027023a0d5c00387030092007401780c70dca00ea003c02700020014149800707720114004801d007a0134a06936905bd0026005801c800f0074008800b00120272002c017003a01640058007000a008404e4007813600246764005802e001400e802f000e072402c800b00ee122400a81cb038a0f2c0ef854108f6067c3c687e91ec63c5c75f81bd12320fc2003c017003a016400c800b000e01dc00a8029003e181432393e1113646240108515079e332a010c009002300446a84019802e01642c88007800a16dc84d8293213211547a9803702f2005c00e802f00b207a4a068541001601dc00a8519026a425c2568ffb1d3a00640e18e730aca3de40038f410482486200accd7001201e2002c017003a00bc00d925b006a16140398293281a005401085910372001414283e91d2a417a010c013052603b48a5828b2902025c060812d004206ac7c390a6806b005c00e802f00e6008c331801b0b0a) (ReplayFast.packedGroup 0 0xcc0068225000e00141498001071e004c00e802f281a016400593690012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35268 : (runProg 6 (evenMask 217) (s35268,get4 s35268 0) p35268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h46 h64 h78 h91 h96 h109 h110 h111 h112 h115 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s35268 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R Z7512 u30 30),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4743 u15 15) u78 78) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z5258,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u115 (R Z2661 u113 113) 115),(R (R Z5869 u120 120) u124 124),(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩⟩,⟨⟨(R u68 Z171 68),Z3839,(R (R Z7747 u30 30) u64 64),(R u68 Z171 68)⟩,⟨(R u117 Z1056 117),(R Z4874 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),(R Z5382 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2866,Z6823,Z2866,Z2866⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4107 u15 15) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1180,(R Z4992 u15 15),Z1180,Z1180⟩,⟨(R u57 Z2097 57),(R (R Z5508 u27 27) u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7038,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4382,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1418 u27 27),(R (R Z5101 u27 27) u91 91),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2268 u48 48),(R (R Z5702 u120 120) u124 124),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3428,(R (R Z7291 u64 64) u111 111),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3707,(R (R Z7631 u64 64) u111 111),(R u65 Z25 65)⟩,⟨Z903,(R (R (R Z4784 u27 27) u78 78) u91 91),Z903,Z903⟩,⟨Z1761,(R Z5282 u124 124),Z1761,Z1761⟩,⟨(R u53 Z2722 53),(R Z6489 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3876,Z7801,(R u65 Z218 65)⟩,⟨(R Z1101 u30 30),(R Z4904 u15 15),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u110 Z1959 110),(R (R Z5425 u27 27) u91 91),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z2927 57),Z6858,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4182,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5015 u15 15),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2161 u46 46),Z5542,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3232 u64 64),(R Z7072 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z620 u15 15),Z4514,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1476,(R Z5144 u120 120),Z1476,Z1476⟩,⟨(R u112 (R u110 Z2388 110) 112),Z5723,(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨Z3489,(R Z7356 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3738,(R Z7659 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,(R Z4814 u78 78),Z970,Z970⟩,⟨(R u115 Z1808 115),(R (R Z5315 u27 27) u91 91),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u117 Z2751 117),Z6735,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z270,(R Z3982 u78 78),Z270,Z270⟩,⟨Z1124,(R (R (R Z4937 u15 15) u27 27) u91 91),Z1124,Z1124⟩,⟨Z1998,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1998,Z1998⟩,⟨(R u57 Z2950 57),Z6933,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z464,Z4275,Z464,Z464⟩,⟨Z1288,(R (R Z5044 u15 15) u124 124),Z1288,Z1288⟩,⟨Z2189,(R Z5564 u109 109),Z2189,Z2189⟩,⟨Z3323,Z7126,Z3323,Z3323⟩⟩,⟨⟨Z732,(R Z4579 u124 124),Z732,Z732⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5188 u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2498 112),(R (R Z5764 u109 109) u120 120),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3533,Z7428,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3797,(R Z7691 u30 30),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R Z4849 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R Z5355 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2788 117),(R Z6776 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z328,(R Z4026 u78 78),Z328,Z328⟩,⟨Z1157,(R (R (R Z4960 u15 15) u27 27) u91 91),Z1157,Z1157⟩,⟨Z2033,(R (R Z5479 u27 27) u91 91),Z2033,Z2033⟩,⟨(R u57 Z3011 57),(R Z6982 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z532,(R (R (R Z4338 u27 27) u91 91) u109 109),Z532,Z532⟩,⟨Z1329,Z5071,Z1329,Z1329⟩,⟨Z2235,Z5662,Z2235,Z2235⟩,⟨Z3380,Z7181,Z3380,Z3380⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z4637 u109 109) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5220 u27 27) u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2601,(R Z5795 u109 109),Z2601,Z2601⟩,⟨Z3594,(R (R Z7452 u30 30) u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3671,(R Z7538 u64 64),(R u1 Z11 1)⟩,⟨Z879,(R Z4756 u78 78),Z879,Z879⟩,⟨Z1712,(R Z5264 u120 120),Z1712,Z1712⟩,⟨Z2666,Z6125,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z176 1),Z3858,(R (R Z7756 u30 30) u111 111),(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,(R (R Z5393 u109 109) u120 120),Z1924,Z1924⟩,⟨(R Z2881 u64 64),Z6833,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4114 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1186,(R Z5000 u15 15),Z1186,Z1186⟩,⟨(R u121 Z2117 121),Z5526,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7055,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4410 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5111 u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u112 Z2279 112),(R Z5706 u124 124),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3445,Z7296,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,Z7638,(R u65 Z30 65)⟩,⟨Z913,(R Z4798 u78 78),Z913,Z913⟩,⟨Z1765,(R (R Z5288 u109 109) u120 120),Z1765,Z1765⟩,⟨(R u53 Z2728 53),(R Z6532 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z237,Z3880,(R Z7822 u64 64),Z237⟩,⟨Z1108,(R Z4909 u15 15),Z1108,Z1108⟩,⟨(R u110 Z1965 110),(R (R Z5430 u27 27) u91 91),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u121 Z2933 121),(R Z6877 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4210,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5020 u15 15),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u110 Z2167 110),(R Z5548 u124 124),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3237,(R Z7079 u111 111),Z3237,Z3237⟩⟩,⟨⟨(R Z646 u78 78),Z4530,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1485,(R Z5149 u109 109),Z1485,Z1485⟩,⟨Z2413,(R (R Z5729 u109 109) u124 124),Z2413,Z2413⟩,⟨Z3496,(R (R Z7361 u30 30) u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3752,(R Z7666 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4818 u78 78) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),(R (R (R Z5319 u27 27) u91 91) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2756 53),Z6740,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z3990 u27 27) u78 78) u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1128,(R Z4943 u15 15),Z1128,Z1128⟩,⟨Z2007,(R (R Z5462 u27 27) u91 91),Z2007,Z2007⟩,⟨(R u57 Z2954 57),Z6940,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z482,(R Z4302 u124 124),Z482,Z482⟩,⟨(R Z1310 u30 30),(R (R Z5054 u15 15) u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2198,Z5576,Z2198,Z2198⟩,⟨Z3339,(R Z7132 u30 30),Z3339,Z3339⟩⟩,⟨⟨Z737,(R Z4590 u109 109),Z737,Z737⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5193 u27 27) u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5775 u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3553,(R Z7433 u64 64),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3809,(R (R Z7696 u30 30) u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R Z4857 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),Z5363,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2809 53),Z6782,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4062 u15 15) u27 27) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1163,(R (R (R Z4965 u15 15) u27 27) u91 91),Z1163,Z1163⟩,⟨(R Z2051 u48 48),(R (R (R (R Z5485 u27 27) u91 91) u109 109) u124 124),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z3060,(R Z6991 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4354 u27 27) u91 91) u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1335,(R Z5084 u120 120),Z1335,Z1335⟩,⟨Z2239,(R Z5669 u124 124),Z2239,Z2239⟩,⟨Z3386,Z7220,Z3386,Z3386⟩⟩,⟨⟨(R u112 Z793 112),(R Z4647 u109 109),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u32 Z1614 32),Z5225,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2607 u113 113),(R Z5813 u120 120),(R Z2607 u113 113),(R Z2607 u113 113)⟩,⟨Z3614,Z7466,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3679,(R Z7568 u30 30),(R u1 Z15 1)⟩,⟨Z888,(R (R Z4764 u78 78) u120 120),Z888,Z888⟩,⟨Z1726,(R Z5269 u109 109),Z1726,Z1726⟩,⟨Z2680,(R Z6348 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z186 1),Z3862,(R (R (R Z7767 u30 30) u64 64) u111 111),(R u1 Z186 1)⟩,⟨Z1076,(R (R Z4891 u78 78) u124 124),Z1076,Z1076⟩,⟨(R Z1945 u46 46),Z5407,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2914 57),(R Z6843 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z384,Z4122,Z384,Z384⟩,⟨(R u32 Z1193 32),(R (R Z5004 u15 15) u109 109),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2131 u109 109),Z5531,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3183 u30 30) u46 46),Z7062,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z590 68),Z4478,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1464,Z5128,Z1464,Z1464⟩,⟨Z2310,(R Z5713 u120 120),Z2310,Z2310⟩,⟨Z3458,(R Z7304 u111 111),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R Z7643 u30 30),(R u65 Z34 65)⟩,⟨Z917,(R (R (R Z4803 u27 27) u78 78) u91 91),Z917,Z917⟩,⟨(R Z1789 u51 51),(R Z5300 u124 124),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R u53 Z2735 53),(R (R Z6708 u64 64) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z244,Z3884,(R Z7834 u111 111),Z244⟩,⟨Z1115,(R (R Z4913 u15 15) u109 109),Z1115,Z1115⟩,⟨Z1973,(R (R (R Z5446 u27 27) u91 91) u109 109),Z1973,Z1973⟩,⟨(R u121 Z2940 121),Z6895,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z436,(R Z4222 u109 109),Z436,Z436⟩,⟨(R u57 Z1254 57),(R Z5027 u15 15),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u110 Z2175 110),Z5553,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R Z3260 u111 111),(R Z7094 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4546,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1496,(R Z5157 u109 109),Z1496,Z1496⟩,⟨(R (R Z2426 u15 15) u48 48),Z5742,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3505,(R (R Z7396 u64 64) u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3757,Z7676,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),(R Z4825 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R (R Z5326 u27 27) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),(R Z6747 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4001 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1135,(R (R Z4949 u15 15) u124 124),Z1135,Z1135⟩,⟨Z2016,(R (R (R Z5469 u27 27) u91 91) u120 120),Z2016,Z2016⟩,⟨(R u121 Z2978 121),Z6959,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4315 u27 27) u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1316,(R (R Z5058 u27 27) u91 91),Z1316,Z1316⟩,⟨Z2212,(R Z5585 u124 124),Z2212,Z2212⟩,⟨Z3353,Z7139,Z3353,Z3353⟩⟩,⟨⟨Z745,(R Z4609 u124 124),Z745,Z745⟩,⟨(R u32 Z1562 32),(R (R Z5210 u27 27) u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2573,(R Z5784 u120 120),Z2573,Z2573⟩,⟨Z3563,(R Z7443 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3828,(R Z7722 u64 64),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R (R Z4864 u78 78) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,(R Z5370 u124 124),Z1871,Z1871⟩,⟨(R u53 Z2822 53),(R Z6790 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4081 u15 15),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1169,(R Z4970 u15 15),Z1169,Z1169⟩,⟨(R Z2056 u48 48),(R (R (R Z5496 u27 27) u91 91) u124 124),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z3073 u64 64),(R Z7008 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4359 u27 27) u91 91) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1339,(R (R Z5091 u27 27) u91 91),Z1339,Z1339⟩,⟨Z2245,Z5678,Z2245,Z2245⟩,⟨Z3415,(R Z7250 u30 30),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z817 1),Z4690,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5233,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2611 u113 113),(R (R Z5825 u109 109) u124 124),(R Z2611 u113 113),(R Z2611 u113 113)⟩,⟨Z3625,(R Z7478 u64 64),Z3625,Z3625⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,Z7586,(R u65 Z20 65)⟩,⟨Z895,(R (R (R Z4769 u27 27) u78 78) u91 91),Z895,Z895⟩,⟨Z1736,Z5276,Z1736,Z1736⟩,⟨(R Z2690 u51 51),(R Z6453 u30 30),(R Z2690 u51 51),(R Z2690 u51 51)⟩⟩,⟨⟨(R u65 Z207 65),Z3868,(R Z7786 u64 64),(R u65 Z207 65)⟩,⟨Z1095,(R (R Z4900 u78 78) u120 120),Z1095,Z1095⟩,⟨(R Z1949 u46 46),(R (R Z5420 u27 27) u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2920 57),Z6850,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4158 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1205,(R Z5010 u15 15),Z1205,Z1205⟩,⟨Z2151,(R Z5538 u120 120),Z2151,Z2151⟩,⟨(R u110 Z3203 110),Z7068,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z606,Z4490,Z606,Z606⟩,⟨(R Z1472 u30 30),Z5137,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2320 u46 46),(R Z5717 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3472,(R Z7342 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3732,(R Z7647 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨Z944,(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),Z944,Z944⟩,⟨(R u115 Z1799 115),(R Z5309 u120 120),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u117 Z2741 117),Z6725,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z251,(R Z3943 u109 109),(R (R Z7847 u64 64) u111 111),Z251⟩,⟨Z1119,(R (R (R Z4922 u15 15) u27 27) u91 91),Z1119,Z1119⟩,⟨Z1984,(R (R Z5452 u27 27) u91 91),Z1984,Z1984⟩,⟨Z2946,(R Z6914 u111 111),Z2946,Z2946⟩⟩,⟨⟨Z453,Z4246,Z453,Z453⟩,⟨(R u121 Z1271 121),(R (R (R Z5033 u15 15) u109 109) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u110 Z2180 110),Z5558,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7112,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z663,Z4566,Z663,Z663⟩,⟨Z1531,(R (R Z5168 u109 109) u120 120),Z1531,Z1531⟩,⟨(R u112 (R u110 Z2494 110) 112),Z5755,(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,⟨Z3527,Z7412,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3778,(R (R Z7686 u64 64) u111 111),(R u4 Z147 4)⟩,⟨(R u68 Z1002 68),(R (R Z4845 u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),(R Z5337 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2784 117),Z6768,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z317,(R Z4013 u78 78),Z317,Z317⟩,⟨Z1151,(R (R (R Z4955 u15 15) u27 27) u91 91),Z1151,Z1151⟩,⟨(R Z2027 u111 111),(R (R (R Z5473 u27 27) u91 91) u109 109),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2982 121),(R Z6972 u30 30),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4330 u27 27) u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1322,Z5064,Z1322,Z1322⟩,⟨Z2223,Z5657,Z2223,Z2223⟩,⟨Z3372,(R Z7162 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z755 u111 111),(R Z4626 u109 109),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1595,(R (R (R Z5214 u27 27) u91 91) u109 109),Z1595,Z1595⟩,⟨Z2585,(R Z5790 u109 109),Z2585,Z2585⟩,⟨Z3586,(R Z7447 u30 30),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3832,(R Z7733 u30 30),(R u68 Z167 68)⟩,⟨(R u53 Z1041 53),(R (R Z4868 u78 78) u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),Z5376,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2846 117),(R Z6808 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4088 u15 15),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1176,(R (R Z4976 u15 15) u124 124),Z1176,Z1176⟩,⟨(R Z2079 u120 120),(R (R (R Z5504 u27 27) u91 91) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7028 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4367 u27 27) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1407 32),(R (R Z5096 u27 27) u91 91),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2264 u48 48),(R Z5686 u109 109),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3422,(R Z7264 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z833,(R Z4727 u124 124),Z833,Z833⟩,⟨Z1680,(R Z5250 u109 109),Z1680,Z1680⟩,⟨(R u115 Z2648 115),(R (R Z5836 u109 109) u124 124),(R u115 Z2648 115),(R u115 Z2648 115)⟩,⟨Z3637,Z7495,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R Z7521 u64 64),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z4750 u15 15) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5259,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u115 (R Z2662 u113 113) 115),(R (R Z5870 u120 120) u124 124),(R u115 (R Z2662 u113 113) 115),(R u115 (R Z2662 u113 113) 115)⟩⟩,⟨⟨(R u68 Z172 68),Z3840,(R Z7749 u30 30),(R u68 Z172 68)⟩,⟨(R u117 Z1058 117),(R Z4875 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),(R Z5386 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2869,(R Z6828 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4108 u15 15) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1181,(R (R Z4994 u15 15) u109 109),Z1181,Z1181⟩,⟨(R u57 Z2100 57),Z5522,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7042,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4398,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5103,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2269 112),(R Z5703 u120 120),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3430,(R Z7292 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R Z7633 u30 30),(R u65 Z27 65)⟩,⟨Z905,(R Z4789 u78 78),Z905,Z905⟩,⟨Z1762,Z5283,Z1762,Z1762⟩,⟨(R u53 Z2724 53),(R Z6492 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3877,(R Z7811 u64 64),(R u65 Z219 65)⟩,⟨Z1103,(R Z4905 u15 15),Z1103,Z1103⟩,⟨(R u110 Z1961 110),(R (R (R Z5427 u27 27) u91 91) u120 120),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z2928 57),Z6861,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4194 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1231 u120 120),(R (R Z5017 u15 15) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u110 Z2163 110),(R Z5543 u109 109),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R Z3233 u64 64),Z7074,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z621 u15 15),Z4520,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1478,(R Z5145 u124 124),Z1478,Z1478⟩,⟨(R u110 Z2391 110),Z5724,(R u110 Z2391 110),(R u110 Z2391 110)⟩,⟨Z3491,(R Z7357 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3739,Z7661,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),(R Z4815 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1813,(R (R Z5316 u27 27) u91 91),Z1813,Z1813⟩,⟨(R u117 (R Z2752 u113 113) 117),Z6736,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z3984 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1125,(R Z4940 u15 15),Z1125,Z1125⟩,⟨Z2000,(R (R Z5458 u27 27) u91 91),Z2000,Z2000⟩,⟨(R u57 Z2951 57),Z6934,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z466,Z4290,Z466,Z466⟩,⟨Z1290,(R Z5046 u15 15),Z1290,Z1290⟩,⟨Z2194,(R Z5565 u109 109),Z2194,Z2194⟩,⟨Z3331,(R Z7127 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z733,Z4582,Z733,Z733⟩,⟨(R Z1548 u96 96),(R Z5189 u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2499 112),(R (R Z5765 u109 109) u124 124),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3534,Z7429,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3801,(R Z7692 u30 30),(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R Z4850 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),Z5357,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2789 117),(R Z6778 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z329,(R (R Z4034 u78 78) u120 120),Z329,Z329⟩,⟨Z1158,(R (R (R (R Z4962 u15 15) u27 27) u91 91) u120 120),Z1158,Z1158⟩,⟨Z2040,(R (R Z5480 u27 27) u91 91),Z2040,Z2040⟩,⟨(R u121 (R u115 Z3036 115) 121),Z6983,(R u121 (R u115 Z3036 115) 121),(R u121 (R u115 Z3036 115) 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4339 u27 27) u91 91) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1330,Z5072,Z1330,Z1330⟩,⟨(R Z2236 u111 111),Z5663,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3382,(R Z7187 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z4638 u109 109) u124 124),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1603 u96 96),(R (R Z5221 u27 27) u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2602,Z5806,Z2602,Z2602⟩,⟨Z3595,Z7455,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3674,(R Z7556 u64 64),(R u1 Z12 1)⟩,⟨Z882,(R Z4758 u78 78),Z882,Z882⟩,⟨Z1714,Z5266,Z1714,Z1714⟩,⟨Z2677,(R Z6129 u30 30),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z180 1),Z3859,(R (R Z7758 u30 30) u64 64),(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),(R (R Z4881 u78 78) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1925,(R (R Z5394 u109 109) u124 124),Z1925,Z1925⟩,⟨Z2882,(R Z6838 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z377 68),(R Z4116 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1189,(R Z5001 u15 15),Z1189,Z1189⟩,⟨(R u121 Z2119 121),(R Z5528 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7056,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4411 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5112 u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2281 112),Z5708,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3446,(R Z7297 u30 30),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R Z7640 u111 111),(R u65 Z31 65)⟩,⟨Z914,(R (R (R Z4799 u27 27) u78 78) u91 91),Z914,Z914⟩,⟨Z1776,(R (R Z5289 u109 109) u124 124),Z1776,Z1776⟩,⟨(R u53 Z2729 53),(R (R Z6568 u30 30) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z238,Z3881,(R Z7824 u111 111),Z238⟩,⟨Z1110,(R Z4910 u15 15),Z1110,Z1110⟩,⟨Z1966,(R (R Z5443 u27 27) u91 91),Z1966,Z1966⟩,⟨(R u121 Z2934 121),(R (R Z6882 u64 64) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4214,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5021 u15 15) u109 109),Z1235,Z1235⟩,⟨(R u110 Z2169 110),Z5549,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3244,(R Z7081 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4538 u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1487,(R Z5153 u120 120),Z1487,Z1487⟩,⟨Z2415,(R Z5730 u109 109),Z2415,Z2415⟩,⟨Z3498,(R Z7369 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3753,(R Z7670 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4822 u78 78) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),(R (R (R Z5323 u27 27) u91 91) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2757 53),Z6742,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z3991 u27 27) u78 78) u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1129,(R (R Z4944 u15 15) u109 109),Z1129,Z1129⟩,⟨Z2009,(R (R Z5463 u27 27) u91 91),Z2009,Z2009⟩,⟨(R u57 Z2955 57),(R Z6945 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4303 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1311 u30 30),(R (R Z5055 u15 15) u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2207,(R Z5582 u120 120),Z2207,Z2207⟩,⟨Z3341,(R (R Z7134 u30 30) u111 111),Z3341,Z3341⟩⟩,⟨⟨Z739,Z4598,Z739,Z739⟩,⟨Z1553,(R Z5204 u120 120),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5776 u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3557,(R Z7434 u30 30),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3823,(R Z7704 u64 64),(R u68 Z160 68)⟩,⟨Z1018,(R Z4858 u78 78),Z1018,Z1018⟩,⟨(R u68 Z1863 68),Z5364,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2810 53),(R Z6783 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4064 u15 15) u27 27) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1164,(R Z4967 u15 15),Z1164,Z1164⟩,⟨(R Z2052 u48 48),(R (R (R Z5486 u27 27) u91 91) u109 109),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3061,(R Z6996 u30 30),Z3061,Z3061⟩⟩,⟨⟨Z546,(R (R (R Z4356 u27 27) u91 91) u120 120),Z546,Z546⟩,⟨Z1336,Z5087,Z1336,Z1336⟩,⟨(R Z2240 u111 111),Z5671,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3390,(R Z7228 u30 30),Z3390,Z3390⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4678 u120 120),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 Z1623 32),Z5226,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2608 u113 113),(R Z5814 u124 124),(R Z2608 u113 113),(R Z2608 u113 113)⟩,⟨Z3615,(R Z7467 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3684,Z7576,(R u1 Z16 1)⟩,⟨Z890,(R (R Z4765 u78 78) u124 124),Z890,Z890⟩,⟨Z1729,(R Z5273 u120 120),Z1729,Z1729⟩,⟨Z2681,Z6377,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z192 1),Z3863,(R (R Z7768 u30 30) u64 64),(R u1 Z192 1)⟩,⟨Z1077,(R Z4893 u78 78),Z1077,Z1077⟩,⟨(R Z1946 u46 46),(R Z5414 u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2916 57),(R (R Z6845 u30 30) u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z387,Z4126,Z387,Z387⟩,⟨(R u32 Z1197 32),(R Z5006 u15 15),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2136,Z5532,Z2136,Z2136⟩,⟨(R u110 Z3196 110),Z7063,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4481 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1469 u30 30),Z5129,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2316 u46 46),(R Z5714 u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3469,(R Z7306 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z35,Z3727,(R Z7644 u30 30),Z35⟩,⟨(R Z938 u27 27),(R (R (R Z4804 u27 27) u78 78) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1790 u51 51),Z5301,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u53 Z2736 53),Z6716,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z248,Z3885,(R Z7836 u64 64),Z248⟩,⟨Z1116,(R (R Z4917 u15 15) u120 120),Z1116,Z1116⟩,⟨Z1977,(R (R Z5448 u27 27) u91 91),Z1977,Z1977⟩,⟨(R u121 Z2941 121),(R Z6900 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z440,(R Z4237 u120 120),Z440,Z440⟩,⟨(R Z1256 u27 27),(R Z5028 u15 15),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2176,(R Z5555 u120 120),Z2176,Z2176⟩,⟨(R Z3261 u111 111),(R Z7097 u30 30),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z653,Z4547,Z653,Z653⟩,⟨Z1497,(R Z5161 u120 120),Z1497,Z1497⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z5749 u120 120),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3506,(R Z7397 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,(R Z7677 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),(R Z4838 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),Z5328,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),(R Z6754 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4003 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1137,(R Z4951 u15 15),Z1137,Z1137⟩,⟨Z2022,(R (R (R Z5470 u27 27) u91 91) u124 124),Z2022,Z2022⟩,⟨(R u121 Z2979 121),(R Z6961 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4322 u27 27) u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1317,Z5061,Z1317,Z1317⟩,⟨Z2213,Z5653,Z2213,Z2213⟩,⟨Z3355,(R Z7144 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z748,(R Z4610 u124 124),Z748,Z748⟩,⟨Z1568,(R (R Z5211 u27 27) u91 91),Z1568,Z1568⟩,⟨Z2576,(R Z5785 u120 120),Z2576,Z2576⟩,⟨Z3566,(R Z7444 u30 30),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3829,(R Z7726 u64 64),(R u68 Z164 68)⟩,⟨(R u53 Z1036 53),(R (R Z4865 u78 78) u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1874 53),Z5372,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 (R u115 Z2843 115) 117),(R Z6792 u64 64),(R u117 (R u115 Z2843 115) 117),(R u117 (R u115 Z2843 115) 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4082 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1173,(R (R Z4971 u15 15) u109 109),Z1173,Z1173⟩,⟨(R u112 Z2058 112),(R (R Z5497 u27 27) u91 91),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3074 u64 64),(R Z7015 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4362 u27 27) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1340,(R (R Z5092 u27 27) u91 91),Z1340,Z1340⟩,⟨Z2256,Z5679,Z2256,Z2256⟩,⟨Z3417,(R Z7252 u30 30),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z819 1),Z4692,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5234,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u115 Z2645 115),(R Z5827 u109 109),(R u115 Z2645 115),(R u115 Z2645 115)⟩,⟨Z3632,(R Z7482 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R (R Z7596 u30 30) u64 64),(R u65 Z21 65)⟩,⟨Z897,(R Z4774 u78 78),Z897,Z897⟩,⟨Z1738,(R Z5277 u109 109),Z1738,Z1738⟩,⟨(R u115 Z2696 115),(R Z6455 u30 30),(R u115 Z2696 115),(R u115 Z2696 115)⟩⟩,⟨⟨(R u65 Z208 65),Z3873,(R Z7790 u64 64),(R u65 Z208 65)⟩,⟨(R Z1098 u30 30),(R (R Z4901 u78 78) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1950 u46 46),(R (R Z5421 u27 27) u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2921 57),(R Z6853 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4166,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1209,(R Z5011 u15 15),Z1209,Z1209⟩,⟨Z2152,(R Z5539 u124 124),Z2152,Z2152⟩,⟨(R u110 Z3204 110),Z7069,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z607,(R Z4498 u120 120),Z607,Z607⟩,⟨Z1473,Z5138,Z1473,Z1473⟩,⟨Z2321,Z5719,Z2321,Z2321⟩,⟨Z3475,(R Z7343 u30 30),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3733,(R (R Z7649 u30 30) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u115 Z947 115),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨Z1802,(R Z5310 u124 124),Z1802,Z1802⟩,⟨(R u117 Z2744 117),(R Z6728 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z254,(R Z3963 u124 124),(R (R Z7852 u64 64) u111 111),Z254⟩,⟨Z1121,(R Z4928 u15 15),Z1121,Z1121⟩,⟨Z1985,(R (R Z5453 u27 27) u91 91),Z1985,Z1985⟩,⟨(R u57 Z2947 57),(R Z6916 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z459,(R (R Z4254 u27 27) u91 91),Z459,Z459⟩,⟨(R u121 Z1279 121),(R (R Z5034 u15 15) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2181 110),(R Z5560 u109 109),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z3317,(R Z7117 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4567,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1533,(R (R Z5169 u109 109) u124 124),Z1533,Z1533⟩,⟨(R u112 (R u110 Z2495 110) 112),(R Z5757 u120 120),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3528,(R Z7413 u30 30),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3780,(R Z7687 u64 64),(R u4 Z150 4)⟩,⟨(R u68 Z1004 68),(R (R Z4846 u78 78) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z5339,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2785 117),(R Z6769 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z322,(R Z4014 u78 78),Z322,Z322⟩,⟨Z1152,(R (R (R Z4956 u15 15) u27 27) u91 91),Z1152,Z1152⟩,⟨(R Z2028 u111 111),(R (R Z5475 u27 27) u91 91),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2999,Z6976,Z2999,Z2999⟩⟩,⟨⟨Z520,(R (R Z4333 u27 27) u91 91),Z520,Z520⟩,⟨Z1325,(R Z5065 u109 109),Z1325,Z1325⟩,⟨Z2224,(R Z5659 u120 120),Z2224,Z2224⟩,⟨Z3373,(R Z7166 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4634 u109 109) u120 120),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1599,(R (R Z5216 u27 27) u91 91),Z1599,Z1599⟩,⟨Z2598,(R (R Z5792 u109 109) u120 120),Z2598,Z2598⟩,⟨Z3589,(R Z7448 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3833,(R (R Z7740 u30 30) u64 64),(R u68 Z168 68)⟩,⟨(R u53 Z1043 53),(R Z4870 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1888 53),(R Z5378 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2847 117),Z6818,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4092 u15 15) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1177,(R Z4977 u15 15),Z1177,Z1177⟩,⟨(R u57 Z2086 57),(R (R (R Z5505 u27 27) u91 91) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7030 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4373,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1409,(R (R (R Z5098 u27 27) u91 91) u120 120),Z1409,Z1409⟩,⟨(R Z2265 u48 48),(R Z5694 u120 120),(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3424,(R Z7275 u111 111),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4736 u15 15) u27 27) u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z5254 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 Z2649 115),(R Z5837 u109 109),(R u115 Z2649 115),(R u115 Z2649 115)⟩,⟨Z3641,(R Z7502 u30 30),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R (R Z7530 u30 30) u64 64),(R u1 Z8 1)⟩,⟨(R Z859 u113 113),(R (R (R Z4753 u27 27) u78 78) u91 91),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u65 Z1703 65),(R Z5260 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u115 (R Z2663 u113 113) 115),Z5981,(R u115 (R Z2663 u113 113) 115),(R u115 (R Z2663 u113 113) 115)⟩⟩,⟨⟨(R u68 Z173 68),Z3841,(R (R Z7751 u30 30) u111 111),(R u68 Z173 68)⟩,⟨(R u117 Z1059 117),(R (R Z4877 u78 78) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),(R Z5387 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2878,(R Z6829 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4110 u15 15) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1182,(R (R Z4998 u15 15) u120 120),Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z5523,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7043 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4406 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5105,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2273 112),(R Z5704 u120 120),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3441,Z7294,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,Z7635,(R u65 Z28 65)⟩,⟨Z908,(R (R Z4791 u78 78) u109 109),Z908,Z908⟩,⟨Z1763,Z5284,Z1763,Z1763⟩,⟨(R u53 Z2725 53),Z6513,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z225,Z3878,(R (R Z7816 u64 64) u111 111),Z225⟩,⟨Z1104,(R (R (R Z4906 u15 15) u27 27) u91 91),Z1104,Z1104⟩,⟨Z1963,(R (R (R Z5428 u27 27) u91 91) u124 124),Z1963,Z1963⟩,⟨(R u57 Z2929 57),(R Z6862 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4199,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5018 u15 15) u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2164,Z5545,Z2164,Z2164⟩,⟨(R Z3234 u64 64),Z7076,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z637,(R Z4521 u109 109),Z637,Z637⟩,⟨Z1479,Z5147,Z1479,Z1479⟩,⟨(R u110 (R (R Z2399 u78 78) u109 109) 110),(R Z5726 u109 109),(R u110 (R (R Z2399 u78 78) u109 109) 110),(R u110 (R (R Z2399 u78 78) u109 109) 110)⟩,⟨Z3493,(R (R Z7359 u30 30) u111 111),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3741,Z7662,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),(R Z4816 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R (R Z5317 u27 27) u91 91),Z1818,Z1818⟩,⟨(R u53 Z2754 53),Z6737,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3987 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1126,(R Z4941 u15 15),Z1126,Z1126⟩,⟨Z2001,(R (R (R Z5460 u27 27) u91 91) u120 120),Z2001,Z2001⟩,⟨(R u57 Z2952 57),Z6935,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z469,Z4291,Z469,Z469⟩,⟨Z1296,(R (R Z5052 u15 15) u120 120),Z1296,Z1296⟩,⟨Z2195,(R Z5573 u120 120),Z2195,Z2195⟩,⟨Z3333,(R Z7128 u30 30),Z3333,Z3333⟩⟩,⟨⟨Z734,Z4586,Z734,Z734⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5190 u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2500 112),(R Z5766 u109 109),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3540,(R Z7431 u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,(R (R Z7694 u30 30) u111 111),(R u4 Z156 4)⟩,⟨(R u68 Z1013 68),(R (R Z4851 u78 78) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),(R Z5360 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,Z6780,Z2806,Z2806⟩⟩,⟨⟨Z330,(R (R Z4038 u78 78) u124 124),Z330,Z330⟩,⟨Z1160,(R (R (R (R Z4963 u15 15) u27 27) u91 91) u124 124),Z1160,Z1160⟩,⟨Z2042,(R (R (R Z5482 u27 27) u91 91) u109 109),Z2042,Z2042⟩,⟨(R u121 Z3037 121),Z6986,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z541,(R (R Z4346 u27 27) u91 91),Z541,Z541⟩,⟨Z1331,Z5077,Z1331,Z1331⟩,⟨(R Z2237 u111 111),(R Z5664 u109 109),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3384,Z7191,Z3384,Z3384⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R Z4639 u109 109) u124 124),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u32 Z1611 32),Z5223,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2605,(R (R Z5811 u120 120) u124 124),Z2605,Z2605⟩,⟨Z3596,(R Z7460 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R Z7566 u64 64),(R u1 Z13 1)⟩,⟨Z885,(R Z4759 u78 78),Z885,Z885⟩,⟨Z1723,Z5267,Z1723,Z1723⟩,⟨Z2678,(R Z6168 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z181 1),Z3860,(R (R Z7760 u30 30) u111 111),(R u1 Z181 1)⟩,⟨(R u117 Z1067 117),(R (R Z4882 u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1928,(R Z5396 u109 109),Z1928,Z1928⟩,⟨(R Z2883 u64 64),(R Z6839 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4118 u15 15),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1191 32),(R Z5002 u15 15),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2123 121),(R Z5529 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7057,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4414,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5114,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2292 u124 124),(R Z5709 u109 109),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3451,Z7301,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z7641,(R u65 Z32 65)⟩,⟨Z915,(R (R (R Z4801 u27 27) u78 78) u91 91),Z915,Z915⟩,⟨Z1787,(R Z5291 u109 109),Z1787,Z1787⟩,⟨(R u53 Z2731 53),(R Z6669 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z242,Z3882,(R (R Z7831 u64 64) u111 111),Z242⟩,⟨Z1113,(R Z4911 u15 15),Z1113,Z1113⟩,⟨(R u110 Z1968 110),(R (R Z5444 u27 27) u91 91),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u121 Z2937 121),(R Z6883 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4218,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R (R Z5025 u15 15) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 Z2173 110),Z5550,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3246,(R Z7085 u30 30),Z3246,Z3246⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4542 u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1490,(R Z5154 u124 124),Z1490,Z1490⟩,⟨Z2418,(R Z5731 u109 109),Z2418,Z2418⟩,⟨Z3501,(R Z7387 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3754,(R Z7672 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4823 u78 78) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),(R (R (R Z5324 u27 27) u91 91) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),Z6743,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,(R (R (R Z3992 u27 27) u78 78) u91 91),Z281,Z281⟩,⟨Z1132,(R Z4946 u15 15),Z1132,Z1132⟩,⟨Z2010,(R (R (R Z5465 u27 27) u91 91) u109 109),Z2010,Z2010⟩,⟨(R u57 Z2956 57),Z6953,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4306,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1313 u30 30),(R Z5056 u15 15),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2208,(R Z5583 u120 120),Z2208,Z2208⟩,⟨Z3351,(R Z7135 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z742,(R Z4606 u120 120),Z742,Z742⟩,⟨(R u32 Z1555 32),Z5207,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5778,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3559,Z7439,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3826,(R Z7711 u64 64),(R u68 Z161 68)⟩,⟨Z1023,(R (R Z4860 u78 78) u109 109),Z1023,Z1023⟩,⟨(R u68 Z1864 68),(R Z5365 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),Z6787,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4076 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1165,(R Z4968 u15 15),Z1165,Z1165⟩,⟨(R Z2054 u48 48),(R (R (R Z5487 u27 27) u91 91) u109 109),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3062,(R (R Z7000 u30 30) u64 64),Z3062,Z3062⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4357 u27 27) u91 91) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1337,(R (R Z5088 u27 27) u91 91),Z1337,Z1337⟩,⟨(R Z2241 u111 111),(R Z5672 u109 109),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3412,(R Z7237 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z811,(R Z4683 u124 124),Z811,Z811⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5227 u109 109),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2609 u113 113),(R Z5815 u124 124),(R Z2609 u113 113),(R Z2609 u113 113)⟩,⟨Z3619,(R Z7473 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3686,(R Z7577 u64 64),(R u1 Z17 1)⟩,⟨Z891,(R Z4766 u78 78),Z891,Z891⟩,⟨Z1734,(R Z5274 u124 124),Z1734,Z1734⟩,⟨Z2683,Z6379,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z202 65),Z3864,(R Z7773 u111 111),(R u65 Z202 65)⟩,⟨Z1082,(R (R (R Z4898 u78 78) u120 120) u124 124),Z1082,Z1082⟩,⟨Z1947,(R Z5416 u124 124),Z1947,Z1947⟩,⟨(R u57 Z2917 57),(R Z6846 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4130 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1200 32),(R (R Z5008 u15 15) u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2138,Z5533,Z2138,Z2138⟩,⟨(R u110 Z3198 110),(R Z7065 u111 111),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z599,(R Z4482 u109 109),Z599,Z599⟩,⟨(R Z1470 u30 30),(R Z5130 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2318 u46 46),Z5715,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3470,(R Z7319 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,(R Z7645 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z941 u27 27) u51 51),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R (R Z941 u27 27) u51 51),(R (R Z941 u27 27) u51 51)⟩,⟨Z1796,Z5302,Z1796,Z1796⟩,⟨(R u117 Z2737 117),Z6719,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z249,Z3886,(R (R Z7841 u64 64) u111 111),Z249⟩,⟨Z1117,(R (R Z4918 u15 15) u124 124),Z1117,Z1117⟩,⟨Z1981,(R (R (R Z5450 u27 27) u91 91) u120 120),Z1981,Z1981⟩,⟨(R u121 Z2944 121),Z6904,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z447,(R Z4238 u120 120),Z447,Z447⟩,⟨(R u121 Z1268 121),(R (R Z5030 u15 15) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2178,(R Z5556 u124 124),Z2178,Z2178⟩,⟨(R Z3263 u111 111),Z7107,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z654,Z4549,Z654,Z654⟩,⟨Z1498,(R Z5162 u124 124),Z1498,Z1498⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z5751 u124 124),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3517,(R Z7401 u30 30),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3775,(R Z7679 u111 111),(R u4 Z145 4)⟩,⟨(R u4 Z990 4),(R Z4840 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z5330,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),Z6766,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4009 u78 78),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1143,(R (R (R Z4952 u15 15) u27 27) u91 91),Z1143,Z1143⟩,⟨(R Z2024 u111 111),(R (R Z5471 u27 27) u91 91),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2980 121),(R Z6970 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z493,(R (R Z4326 u27 27) u91 91),Z493,Z493⟩,⟨Z1319,Z5062,Z1319,Z1319⟩,⟨Z2217,Z5654,Z2217,Z2217⟩,⟨Z3357,Z7150,Z3357,Z3357⟩⟩,⟨⟨(R Z753 u111 111),(R Z4611 u124 124),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1593,(R (R Z5212 u27 27) u91 91),Z1593,Z1593⟩,⟨Z2581,(R Z5786 u124 124),Z2581,Z2581⟩,⟨Z3568,(R Z7445 u30 30),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3830,(R (R Z7731 u64 64) u111 111),(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R Z4866 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1877 53),Z5373,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 (R u115 Z2844 115) 117),Z6798,(R u117 (R u115 Z2844 115) 117),(R u117 (R u115 Z2844 115) 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4083 u15 15),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1174,(R Z4973 u15 15),Z1174,Z1174⟩,⟨(R u112 Z2061 112),(R (R Z5498 u27 27) u91 91),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3075 u64 64),(R Z7021 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4365 u27 27) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,(R (R Z5093 u27 27) u91 91),Z1394,Z1394⟩,⟨Z2258,(R (R Z5683 u109 109) u120 120),Z2258,Z2258⟩,⟨Z3418,(R (R Z7254 u30 30) u111 111),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z825 1),(R Z4714 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1659,Z5248,Z1659,Z1659⟩,⟨(R u115 Z2646 115),(R (R Z5833 u109 109) u120 120),(R u115 Z2646 115),(R u115 Z2646 115)⟩,⟨Z3633,(R (R Z7487 u64 64) u111 111),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R Z7604 u64 64),(R u65 Z22 65)⟩,⟨Z899,(R Z4775 u78 78),Z899,Z899⟩,⟨Z1755,Z5279,Z1755,Z1755⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6456 u30 30),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3874,(R (R Z7795 u64 64) u111 111),(R u65 Z212 65)⟩,⟨Z1099,(R (R Z4902 u78 78) u124 124),Z1099,Z1099⟩,⟨Z1954,(R (R Z5422 u27 27) u91 91),Z1954,Z1954⟩,⟨(R u57 Z2922 57),(R Z6855 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4174 u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1211,(R Z5012 u15 15),Z1211,Z1211⟩,⟨(R Z2157 u46 46),Z5540,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3206,Z7070,Z3206,Z3206⟩⟩,⟨⟨Z608,(R Z4502 u124 124),Z608,Z608⟩,⟨Z1474,Z5139,Z1474,Z1474⟩,⟨(R u112 (R u110 Z2385 110) 112),(R Z5721 u120 120),(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,⟨Z3483,(R Z7352 u64 64),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3735,(R Z7650 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u115 Z956 115),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u115 Z1803 115),(R Z5311 u124 124),(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u117 Z2745 117),(R Z6730 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z257,(R (R Z3975 u15 15) u78 78),Z257,Z257⟩,⟨Z1122,(R (R Z4929 u15 15) u109 109),Z1122,Z1122⟩,⟨Z1986,(R (R Z5454 u27 27) u91 91),Z1986,Z1986⟩,⟨(R u57 Z2948 57),(R Z6922 u30 30),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z461,Z4258,Z461,Z461⟩,⟨(R u121 Z1280 121),(R (R Z5035 u15 15) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2182,(R (R Z5562 u109 109) u120 120),Z2182,Z2182⟩,⟨Z3319,(R Z7118 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4574 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1535,(R Z5171 u109 109),Z1535,Z1535⟩,⟨(R u112 (R u110 Z2496 110) 112),(R Z5758 u124 124),(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨Z3530,Z7423,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3782,(R Z7688 u30 30),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R Z4847 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),Z5352,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2786 117),Z6773,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z323,(R Z4015 u78 78),Z323,Z323⟩,⟨Z1153,(R (R (R Z4957 u15 15) u27 27) u91 91),Z1153,Z1153⟩,⟨(R Z2029 u111 111),(R (R (R Z5477 u27 27) u91 91) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z3000 57),(R Z6979 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z523,(R (R Z4334 u27 27) u91 91),Z523,Z523⟩,⟨Z1326,(R Z5069 u120 120),Z1326,Z1326⟩,⟨Z2225,(R Z5660 u124 124),Z2225,Z2225⟩,⟨Z3375,(R (R Z7171 u64 64) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4635 u109 109) u120 120),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5218 u27 27) u91 91) u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2599,(R (R Z5793 u109 109) u124 124),Z2599,Z2599⟩,⟨Z3591,(R (R Z7450 u30 30) u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3835,(R Z7743 u30 30),(R u68 Z169 68)⟩,⟨Z1044,(R (R Z4872 u78 78) u120 120),Z1044,Z1044⟩,⟨(R u117 Z1900 117),(R Z5379 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2848 117),(R Z6819 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4105 u15 15) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1178,(R Z4978 u15 15),Z1178,Z1178⟩,⟨(R u57 Z2089 57),(R (R (R Z5506 u27 27) u91 91) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7035 u64 64) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4375,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1412 32),(R (R (R Z5099 u27 27) u91 91) u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2266,(R Z5695 u124 124),Z2266,Z2266⟩,⟨Z3425,(R Z7280 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4739 u15 15) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z5256,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u115 Z2659 115),(R Z5859 u120 120),(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3642,Z7506,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,Z7533,(R u1 Z9 1)⟩,⟨Z864,(R Z4754 u78 78),Z864,Z864⟩,⟨(R Z1706 u113 113),Z5262,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u115 (R Z2665 u113 113) 115),(R Z6100 u64 64),(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩⟩,⟨⟨(R u68 Z174 68),Z3854,(R (R Z7753 u30 30) u64 64),(R u68 Z174 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1919 u109 109),Z5389,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2880 u64 64),Z6831,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4112 u15 15) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1184 32),(R (R Z4999 u15 15) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2112 121),(R Z5524 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3158,Z7046,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z581 68),(R Z4409 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5107 u109 109),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2275 112),(R Z5705 u124 124),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3443,Z7295,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,Z7637,(R u65 Z29 65)⟩,⟨Z911,(R Z4793 u78 78),Z911,Z911⟩,⟨Z1764,(R Z5286 u109 109),Z1764,Z1764⟩,⟨(R u53 Z2726 53),Z6515,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z228,Z3879,(R Z7817 u64 64),Z228⟩,⟨Z1105,(R Z4907 u15 15),Z1105,Z1105⟩,⟨(R u110 Z1964 110),(R (R Z5429 u27 27) u91 91),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u121 Z2930 121),(R Z6873 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4206,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5019 u15 15),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2166,(R Z5547 u120 120),Z2166,Z2166⟩,⟨(R Z3235 u64 64),Z7077,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z639,(R Z4523 u109 109),Z639,Z639⟩,⟨Z1481,Z5148,Z1481,Z1481⟩,⟨Z2412,(R (R Z5728 u109 109) u120 120),Z2412,Z2412⟩,⟨Z3495,(R Z7360 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3750,Z7665,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),(R Z4817 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R (R Z5318 u27 27) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),(R Z6738 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z277,(R (R (R Z3989 u27 27) u78 78) u91 91),Z277,Z277⟩,⟨Z1127,(R Z4942 u15 15),Z1127,Z1127⟩,⟨Z2004,(R (R (R Z5461 u27 27) u91 91) u124 124),Z2004,Z2004⟩,⟨(R u57 Z2953 57),(R Z6936 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z476,(R Z4298 u120 120),Z476,Z476⟩,⟨Z1302,(R (R Z5053 u15 15) u120 120),Z1302,Z1302⟩,⟨Z2196,(R Z5574 u124 124),Z2196,Z2196⟩,⟨Z3337,(R Z7131 u30 30),Z3337,Z3337⟩⟩,⟨⟨Z736,Z4588,Z736,Z736⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5191 u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z5767 u109 109),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3550,Z7432,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3806,(R Z7695 u30 30),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),(R (R Z4855 u78 78) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),Z5362,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2808 53),Z6781,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z334,(R Z4047 u78 78),Z334,Z334⟩,⟨Z1161,(R (R (R Z4964 u15 15) u27 27) u91 91),Z1161,Z1161⟩,⟨Z2046,(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),Z2046,Z2046⟩,⟨(R u121 (R u115 Z3039 115) 121),Z6990,(R u121 (R u115 Z3039 115) 121),(R u121 (R u115 Z3039 115) 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4347 u27 27) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1334,(R Z5080 u109 109),Z1334,Z1334⟩,⟨(R Z2238 u111 111),(R Z5668 u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3385,Z7195,Z3385,Z3385⟩⟩,⟨⟨(R u112 Z791 112),(R Z4642 u109 109),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u32 Z1612 32),Z5224,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2606,(R Z5812 u120 120),Z2606,Z2606⟩,⟨Z3613,Z7462,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,Z7567,(R u1 Z14 1)⟩,⟨Z887,(R (R Z4760 u78 78) u109 109),Z887,Z887⟩,⟨Z1724,Z5268,Z1724,Z1724⟩,⟨Z2679,(R Z6292 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z182 1),Z3861,(R (R Z7762 u30 30) u64 64),(R u1 Z182 1)⟩,⟨(R u117 Z1069 117),(R (R Z4890 u78 78) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,(R Z5405 u124 124),Z1937,Z1937⟩,⟨(R Z2885 u64 64),(R Z6842 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4120 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1192,(R Z5003 u15 15),Z1192,Z1192⟩,⟨(R u121 Z2125 121),Z5530,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7058 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4470,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1447,Z5127,Z1447,Z1447⟩,⟨Z2308,Z5711,Z2308,Z2308⟩,⟨Z3456,Z7302,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R Z7642 u64 64),(R u65 Z33 65)⟩,⟨Z916,(R (R (R Z4802 u27 27) u78 78) u91 91),Z916,Z916⟩,⟨(R Z1788 u51 51),(R Z5299 u120 120),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u53 Z2732 53),(R Z6672 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z243,Z3883,(R Z7832 u64 64),Z243⟩,⟨Z1114,(R Z4912 u15 15),Z1114,Z1114⟩,⟨(R u110 Z1970 110),(R (R Z5445 u27 27) u91 91),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u121 Z2938 121),(R Z6891 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4220,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R (R Z5026 u15 15) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u110 Z2174 110),(R Z5551 u109 109),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R Z3258 u111 111),Z7087,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4543 u124 124),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1495,Z5156,Z1495,Z1495⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z5739 u120 120),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3503,(R Z7391 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,(R Z7675 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),(R Z4824 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),(R (R Z5325 u27 27) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),(R Z6745 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z3994 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1134,(R (R Z4948 u15 15) u120 120),Z1134,Z1134⟩,⟨Z2013,(R (R Z5467 u27 27) u91 91),Z2013,Z2013⟩,⟨(R u121 Z2977 121),(R Z6958 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z490,(R (R Z4314 u27 27) u91 91),Z490,Z490⟩,⟨Z1315,Z5057,Z1315,Z1315⟩,⟨Z2210,(R Z5584 u124 124),Z2210,Z2210⟩,⟨Z3352,(R (R Z7136 u30 30) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z743,(R Z4608 u120 120),Z743,Z743⟩,⟨(R u32 Z1557 32),(R (R Z5208 u27 27) u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2560,(R (R Z5783 u120 120) u124 124),Z2560,Z2560⟩,⟨Z3560,Z7442,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3827,(R Z7717 u64 64),(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),(R Z4862 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1865,(R Z5369 u120 120),Z1865,Z1865⟩,⟨(R u53 Z2821 53),Z6788,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4080 u15 15),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1166,(R Z4969 u15 15),Z1166,Z1166⟩,⟨(R Z2055 u48 48),(R (R (R Z5495 u27 27) u91 91) u120 120),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3072,Z7001,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4358 u27 27) u91 91) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1338,(R (R Z5090 u27 27) u91 91),Z1338,Z1338⟩,⟨Z2242,(R Z5677 u124 124),Z2242,Z2242⟩,⟨Z3413,(R Z7247 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),Z4686,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5231 u120 120),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R Z2610 u113 113),(R (R Z5824 u109 109) u120 120),(R Z2610 u113 113),(R Z2610 u113 113)⟩,⟨Z3620,Z7477,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R Z7578 u30 30),(R u1 Z18 1)⟩,⟨Z892,(R Z4767 u78 78),Z892,Z892⟩,⟨Z1735,Z5275,Z1735,Z1735⟩,⟨Z2684,Z6425,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z206 65),Z3866,(R Z7775 u64 64),(R u65 Z206 65)⟩,⟨Z1088,(R (R Z4899 u78 78) u120 120),Z1088,Z1088⟩,⟨(R Z1948 u46 46),(R (R Z5419 u27 27) u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2918 57),(R (R Z6847 u30 30) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4151,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1202 32),(R (R Z5009 u15 15) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2140,(R Z5534 u109 109),Z2140,Z2140⟩,⟨(R u110 Z3200 110),(R Z7067 u64 64),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z605,(R Z4483 u109 109),Z605,Z605⟩,⟨(R Z1471 u30 30),(R Z5134 u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2319 u46 46),Z5716,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3471,(R Z7333 u30 30),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3730,(R Z7646 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z942 u27 27) u51 51),(R (R (R Z4807 u27 27) u78 78) u91 91),(R (R Z942 u27 27) u51 51),(R (R Z942 u27 27) u51 51)⟩,⟨(R u115 Z1797 115),(R Z5308 u120 120),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u117 Z2740 117),Z6722,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z250,Z3911,(R Z7842 u64 64),Z250⟩,⟨Z1118,(R Z4920 u15 15),Z1118,Z1118⟩,⟨Z1982,(R (R (R Z5451 u27 27) u91 91) u124 124),Z1982,Z1982⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z6907 u30 30),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨Z450,(R Z4242 u124 124),Z450,Z450⟩,⟨(R u121 Z1270 121),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u110 Z2179 110),Z5557,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u112 Z3293 112),(R Z7108 u30 30),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z657,Z4551,Z657,Z657⟩,⟨Z1499,Z5164,Z1499,Z1499⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z5753 u109 109),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3521,(R Z7410 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3776,(R Z7681 u64 64),(R u4 Z146 4)⟩,⟨(R u68 Z999 68),(R (R Z4841 u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),(R Z5332 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),Z6767,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z316,(R Z4011 u78 78),Z316,Z316⟩,⟨Z1146,(R (R (R Z4954 u15 15) u27 27) u91 91),Z1146,Z1146⟩,⟨(R Z2025 u111 111),(R (R Z5472 u27 27) u91 91),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2981 121),Z6971,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4328 u27 27) u91 91),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1320,Z5063,Z1320,Z1320⟩,⟨Z2219,(R Z5655 u109 109),Z2219,Z2219⟩,⟨Z3359,(R Z7151 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R Z754 u111 111),Z4615,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1594,(R (R Z5213 u27 27) u91 91),Z1594,Z1594⟩,⟨Z2582,(R Z5787 u124 124),Z2582,Z2582⟩,⟨Z3570,(R Z7446 u30 30),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3831,(R Z7732 u64 64),(R u68 Z166 68)⟩,⟨(R u53 Z1039 53),(R Z4867 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1879 53),(R Z5374 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u115 Z2845 115) 117),(R Z6805 u64 64),(R u117 (R u115 Z2845 115) 117),(R u117 (R u115 Z2845 115) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4084 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1175,(R (R Z4975 u15 15) u120 120),Z1175,Z1175⟩,⟨(R u112 Z2065 112),(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3078 u64 64),(R Z7026 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4366 u27 27) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1405 32),(R (R (R Z5094 u27 27) u91 91) u109 109),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2263 u48 48),(R (R Z5684 u109 109) u124 124),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3420,(R (R Z7256 u30 30) u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z828 1),(R Z4722 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1663 1),Z5249,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u115 Z2647 115),(R (R Z5834 u109 109) u120 120),(R u115 Z2647 115),(R u115 Z2647 115)⟩,⟨Z3635,(R Z7488 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R Z7622 u64 64),(R u65 Z24 65)⟩,⟨Z901,(R (R Z4776 u78 78) u109 109),Z901,Z901⟩,⟨Z1760,(R Z5281 u120 120),Z1760,Z1760⟩,⟨(R u53 Z2721 53),Z6469,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3875,(R Z7796 u64 64),(R u65 Z214 65)⟩,⟨(R Z1100 u30 30),(R Z4903 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1957,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1957,Z1957⟩,⟨(R u57 Z2926 57),Z6857,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4178 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u96 96),(R (R Z5013 u15 15) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2159 u46 46),Z5541,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3211,Z7071,Z3211,Z3211⟩⟩,⟨⟨Z609,Z4506,Z609,Z609⟩,⟨Z1475,(R Z5140 u109 109),Z1475,Z1475⟩,⟨(R u112 (R u110 Z2386 110) 112),(R Z5722 u124 124),(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,⟨Z3488,(R Z7353 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3737,(R (R Z7651 u30 30) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z964 u91 91),(R (R (R Z4812 u27 27) u78 78) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u115 Z1805 115),(R (R Z5313 u27 27) u91 91),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u117 Z2749 117),Z6734,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z264,(R Z3979 u78 78),Z264,Z264⟩,⟨Z1123,(R (R Z4933 u15 15) u120 120),Z1123,Z1123⟩,⟨Z1995,(R (R Z5455 u27 27) u91 91),Z1995,Z1995⟩,⟨(R u57 Z2949 57),(R Z6931 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z462,Z4266,Z462,Z462⟩,⟨(R Z1282 u91 91),(R (R Z5043 u15 15) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2186,(R (R Z5563 u109 109) u124 124),Z2186,Z2186⟩,⟨Z3321,Z7123,Z3321,Z3321⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4578 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1544,Z5182,Z1544,Z1544⟩,⟨(R u112 Z2497 112),Z5760,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3531,(R Z7424 u30 30),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3783,(R Z7689 u30 30),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R Z4848 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),Z5354,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2787 117),Z6774,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z327,(R Z4016 u78 78),Z327,Z327⟩,⟨Z1154,(R (R (R (R Z4958 u15 15) u27 27) u91 91) u109 109),Z1154,Z1154⟩,⟨Z2030,(R (R (R Z5478 u27 27) u91 91) u124 124),Z2030,Z2030⟩,⟨(R u57 Z3002 57),(R Z6981 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z526,(R (R (R Z4337 u27 27) u91 91) u109 109),Z526,Z526⟩,⟨Z1328,(R Z5070 u124 124),Z1328,Z1328⟩,⟨Z2230,Z5661,Z2230,Z2230⟩,⟨Z3376,(R Z7172 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z758,(R (R Z4636 u109 109) u120 120),Z758,Z758⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5219 u27 27) u91 91) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2600,(R Z5794 u109 109),Z2600,Z2600⟩,⟨Z3593,(R Z7451 u30 30),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3837,(R (R Z7745 u30 30) u111 111),(R u68 Z170 68)⟩,⟨(R u117 Z1053 117),(R (R Z4873 u78 78) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),Z5381,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2865,Z6821,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4106 u15 15) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1179,(R Z4991 u15 15),Z1179,Z1179⟩,⟨(R u57 Z2095 57),(R (R (R Z5507 u27 27) u91 91) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7036 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4379,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1413 32),(R (R Z5100 u27 27) u91 91),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2267 u48 48),Z5696,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3427,(R Z7282 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4742 u15 15) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z5257,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u115 (R Z2660 u113 113) 115),(R Z5861 u124 124),(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩,⟨Z3644,(R Z7511 u64 64),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35268 ok35268)
