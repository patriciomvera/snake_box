import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s27406 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 117653515763717) (lf 155659) (lf 155659)) (node (lf 12550758563) (lf 1144039658134208540) (lf 12550758563) (lf 12550758563)) (node (lf 14027448523) (lf 116554273030220) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 7674584203072756809742) (lf 1859795) (lf 1859795))) (node (node (lf 11476770955) (lf 98964099989511) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1135023664934125652) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788998) (lf 1035944469373648980) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9445872513899808129212) (lf 1153018271696814102) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 117110136283283) (lf 8053850119) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911276699) (lf 9371909855430677545006) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859747) (lf 1144039658134372452) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 846777895753318456) (lf 3309863) (lf 3309863))) (node (node (lf 88521290481808) (lf 98964099989532) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681115941660810297348) (lf 1035926878395613236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941675) (lf 1044959922079203408) (lf 1941675) (lf 1941675)) (node (lf 3375461) (lf 1153024870511509552) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 102265185673274) (lf 1597587) (lf 1597587)) (node (lf 15906349197) (lf 1026916383156109358) (lf 15906349197) (lf 15906349197)) (node (lf 62127843418185) (lf 126451354222668) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980549845) (lf 140752253468686) (lf 16980549845) (lf 16980549845))) (node (node (lf 9961593089371192508422) (lf 1144016568860000314) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702859493557) (lf 10604183648) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287348821) (lf 117654187360342) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249059068) (lf 828750302701617178) (lf 17249059068) (lf 17249059068))) (node (node (lf 3825410069) (lf 138547391594608) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810909) (lf 1144009971320422446) (lf 68723570810909) (lf 68723570810909)) (node (lf 61029942616103) (lf 124809334915092) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473723) (lf 120959031050302) (lf 3473723) (lf 3473723))) (node (node (lf 12148056227) (lf 6040420380) (lf 12148056227) (lf 12148056227)) (node (lf 7896134315035445444742) (lf 7896134307331279798330) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484325) (lf 6789068428839538032652) (lf 16980484325) (lf 16980484325)) (node (lf 3408241) (lf 7674701319752812838968) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1237127) (lf 10604290160) (lf 1237127) (lf 1237127)) (node (lf 91277957943850287122169894) (lf 102265185321018) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430150867) (lf 963883578008715342) (lf 14430150867) (lf 14430150867)) (node (lf 17114783975) (lf 7674638249566820237332) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731956877) (lf 113258624122958) (lf 9731956877) (lf 9731956877)) (node (lf 11437512781245633052694) (lf 1144052854421438588) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 119311374647448) (lf 126450683084890) (lf 119311374647448) (lf 119311374647448)) (node (lf 3211529) (lf 990893083426488346) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 10603937820) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 98963563315252) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 15235514528) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 127558114082920) (lf 3260743) (lf 3260743))) (node (node (lf 1384489) (lf 1144027563506122780) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 963872582355566650) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 6936768482219049484300) (lf 16040911023) (lf 16040911023)) (node (lf 3449251) (lf 1153025970828460092) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1253521) (lf 1026916381478387758) (lf 1253521) (lf 1253521)) (node (lf 7583703087) (lf 138549069316172) (lf 7583703087) (lf 7583703087)) (node (lf 134705007239381) (lf 113257751642190) (lf 134705007239381) (lf 134705007239381)) (node (lf 2072701) (lf 990906277163565076) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 117656670437462) (lf 10134659219) (lf 10134659219)) (node (lf 101716906541208) (lf 927837185985052718) (lf 101716906541208) (lf 101716906541208)) (node (lf 17114521759) (lf 125351842578528) (lf 17114521759) (lf 17114521759)) (node (lf 3227925) (lf 792723705108496420) (lf 3227925) (lf 3227925))) (node (node (lf 10805829787) (lf 1026916379263352860) (lf 10805829787) (lf 10805829787)) (node (lf 175926021685296) (lf 963869284357554228) (lf 175926021685296) (lf 175926021685296)) (node (lf 128108407095464) (lf 1044959919931719728) (lf 128108407095464) (lf 128108407095464)) (node (lf 3178841) (lf 7674674288259443916838) (lf 3178841) (lf 3178841))) (node (node (lf 12416524453) (lf 6443188252) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 1026922977675739194) (lf 13893197963) (lf 13893197963)) (node (lf 974931) (lf 1153035863212032012) (lf 974931) (lf 974931)) (node (lf 3441023) (lf 1153035866970128452) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138821) (lf 9060483100) (lf 1138821) (lf 1138821)) (node (lf 12684976293) (lf 8053981212) (lf 12684976293) (lf 12684976293)) (node (lf 16040730831) (lf 1135024762163740748) (lf 16040730831) (lf 16040730831)) (node (lf 2007157) (lf 7674638246268285353998) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 102263641702458) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 1026938373388664918) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577667287) (lf 1144030862041153620) (lf 16577667287) (lf 16577667287)) (node (lf 14093884496544902529086) (lf 7010609507207108591638) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 954862087250813060) (lf 125353251962980) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224218816401005428890) (lf 1135002771931217966) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280612) (lf 139646433427568) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 120958628397112) (lf 3375413) (lf 3375413))) (node (node (lf 10805772432) (lf 927843783054671900) (lf 10805772432) (lf 10805772432)) (node (lf 8412670170696942895236) (lf 1144013269855305780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859787) (lf 124809335472216) (lf 1859787) (lf 1859787)) (node (lf 3506533) (lf 1153030368069730352) (lf 3506533) (lf 3506533)))) (node (node (node (lf 172037) (lf 113260301967438) (lf 172037) (lf 172037)) (node (lf 1062952877965000844) (lf 927840489888661556) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14027440328) (lf 139646433361996) (lf 14027440328) (lf 14027440328)) (node (lf 16443416757) (lf 6789095454835348815892) (lf 16443416757) (lf 16443416757))) (node (node (lf 113811198828687) (lf 125353251864652) (lf 113811198828687) (lf 113811198828687)) (node (lf 9002857885867424759972) (lf 125354929684580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 1026938369496318038) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105598) (lf 972865490777735194) (lf 2105598) (lf 2105598))) (node (node (lf 10805780631) (lf 138547391594616) (lf 10805780631) (lf 10805780631)) (node (lf 16980091061) (lf 7822257255745224917044) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563297027211302) (lf 140752723296278) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375425) (lf 936857584882286662) (lf 3375425) (lf 3375425))) (node (node (lf 8412526037914533249156) (lf 7516815388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 927843785336537146) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211047) (lf 720660612170072076) (lf 7584211047) (lf 7584211047)) (node (lf 3506545) (lf 1153025970560024632) (lf 3506545) (lf 3506545)))) (node (node (node (lf 335879) (lf 138549069316101) (lf 335879) (lf 335879)) (node (lf 97318524477583) (lf 102265185501242) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 113257751461966) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164312) (lf 7010591491709087449108) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805715085) (lf 1144027564110495822) (lf 10805715085) (lf 10805715085)) (node (lf 466985) (lf 810743596881182766) (lf 466985) (lf 466985)) (node (lf 1558312547387064394) (lf 139646433230938) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3326217) (lf 990895282449776666) (lf 3326217) (lf 3326217))) (node (node (lf 86871821664394) (lf 10604118044) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200551768223) (lf 7896134304032744914996) (lf 140200551768223) (lf 140200551768223)) (node (lf 66528037642343) (lf 1022418281489170468) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490125) (lf 7674638258362913259556) (lf 3490125) (lf 3490125))) (node (node (lf 7046766631) (lf 1026937269984591900) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 102261024571450) (lf 14027399365) (lf 14027399365)) (node (lf 1144045712428351662) (lf 7010591487311040937996) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3187075) (lf 7969930291925018607676) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646745) (lf 1135002772535476270) (lf 1646745) (lf 1646745)) (node (lf 11879702673) (lf 113260301647950) (lf 11879702673) (lf 11879702673)) (node (lf 134704738771093) (lf 963886874530332756) (lf 134704738771093) (lf 134704738771093)) (node (lf 1711436586065690684) (lf 720660612841160726) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10403111059) (lf 117655797940231) (lf 10403111059) (lf 10403111059)) (node (lf 33539064422427) (lf 1144009971320061998) (lf 33539064422427) (lf 33539064422427)) (node (lf 17047404702) (lf 126451354222688) (lf 17047404702) (lf 17047404702)) (node (lf 3162391) (lf 828753601639153702) (lf 3162391) (lf 3162391))) (node (node (lf 10805829775) (lf 1135002771930857500) (lf 10805829775) (lf 10805829775)) (node (lf 4765294659) (lf 98963563429940) (lf 4765294659) (lf 4765294659)) (node (lf 892971) (lf 124809335210040) (lf 892971) (lf 892971)) (node (lf 3391835) (lf 7010609516003201613862) (lf 3391835) (lf 3391835))) (node (node (lf 15637881001) (lf 138546787336220) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 102262635364410) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 720657313769357326) (lf 679987) (lf 679987)) (node (lf 8926461959) (lf 1153040265150922822) (lf 8926461959) (lf 8926461959))))) (node (node (node (node (lf 1138823) (lf 9060614172) (lf 1138823) (lf 1138823)) (node (lf 11879620749) (lf 139646433427484) (lf 11879620749) (lf 11879620749)) (node (lf 16040714439) (lf 8053801036) (lf 16040714439) (lf 16040714439)) (node (lf 8121131061) (lf 1153024868229808142) (lf 8121131061) (lf 8121131061))) (node (node (lf 1155085) (lf 1026922978548154426) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 10603987034) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134471) (lf 9371972926716181774420) (lf 14430134471) (lf 14430134471)) (node (lf 141304358953151) (lf 990896381692985366) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 711652314142883974) (lf 1144039658604183652) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094124061) (lf 95665028595758) (lf 4094124061) (lf 4094124061)) (node (lf 130307497435301) (lf 124805308334094) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359031) (lf 882808891795603516) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 102261024309276) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 102260621803578) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023323630321834) (lf 17181671523) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457383) (lf 1153040263674527792) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1220741) (lf 117658348478550) (lf 1220741) (lf 1220741)) (node (lf 26941189349415) (lf 98966650617908) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912791167120) (lf 954876376740692046) (lf 114912791167120) (lf 114912791167120)) (node (lf 8121147479) (lf 936836693356052500) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842271574581174406) (lf 139646903238732) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 9002857885867424645268) (lf 126454441312358) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103971162662587912732344344) (lf 1135024762163822678) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3252619) (lf 6936768489915630878746) (lf 3252619) (lf 3252619))) (node (node (lf 12416393365) (lf 1144052852877934716) (lf 12416393365) (lf 12416393365)) (node (lf 4228341807) (lf 837768494254080052) (lf 4228341807) (lf 4228341807)) (node (lf 128108608413863) (lf 124806382223408) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522881) (lf 140750777221190) (lf 3522881) (lf 3522881))) (node (node (lf 6912598055) (lf 963883575726948380) (lf 6912598055) (lf 6912598055)) (node (lf 5973286983) (lf 954865381624414266) (lf 5973286983) (lf 5973286983)) (node (lf 8523735143) (lf 828750301762093068) (lf 8523735143) (lf 8523735143)) (node (lf 3424627) (lf 1153035866164822072) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1187975) (lf 139648581034110) (lf 1187975) (lf 1187975)) (node (lf 105015105904783) (lf 113260301500492) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972254741) (lf 113257214640206) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872496542763149099064) (lf 1153022669609173012) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14027071633) (lf 1026937272199315540) (lf 14027071633) (lf 14027071633)) (node (lf 3825639465) (lf 837765194242801710) (lf 3825639465) (lf 3825639465)) (node (lf 12765696388194831515674) (lf 1144040757645852762) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326221) (lf 1153025968546758682) (lf 3326221) (lf 3326221))) (node (node (lf 837756402512576650) (lf 810743593928343580) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1144019321196232862) (lf 9298086853637220974644) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 62129454227529) (lf 124809335046180) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457359) (lf 1153022670682914852) (lf 3457359) (lf 3457359))) (node (node (lf 3825606697) (lf 117653784674332) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 1135009369000984634) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510795824) (lf 7010609501709550452748) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3416479) (lf 140752253845564) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1006739467) (lf 98964972601396) (lf 1006739467) (lf 1006739467)) (node (lf 3959857203) (lf 113260301844558) (lf 3959857203) (lf 3959857203)) (node (lf 8117540287063797563540) (lf 116554675732564) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141304224653533) (lf 855771900197453846) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14161240211) (lf 125353251864666) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 954858784554647598) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 23623114832) (lf 138546787516512) (lf 23623114832) (lf 23623114832)) (node (lf 3326231) (lf 828759099197292592) (lf 3326231) (lf 3326231))) (node (node (lf 105014032031887) (lf 927840484519739420) (lf 105014032031887) (lf 105014032031887)) (node (lf 13624713411) (lf 1026919677798645812) (lf 13624713411) (lf 13624713411)) (node (lf 811083) (lf 140752723574840) (lf 811083) (lf 811083)) (node (lf 3539291) (lf 990896382766727206) (lf 3539291) (lf 3539291))) (node (node (lf 3154468875) (lf 7516979228) (lf 3154468875) (lf 3154468875)) (node (lf 1695823) (lf 1144016568390189114) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 1153003977508569102) (lf 2007251) (lf 2007251)) (node (lf 10604306460) (lf 140752254009424) (lf 10604306460) (lf 10604306460))))) (node (node (node (node (lf 1204363) (lf 139647037456412) (lf 1204363) (lf 1204363)) (node (lf 15906250893) (lf 95668115439662) (lf 15906250893) (lf 15906250893)) (node (lf 1712209) (lf 7516979276) (lf 1712209) (lf 1712209)) (node (lf 7852564565) (lf 1153030365788028942) (lf 7852564565) (lf 7852564565))) (node (node (lf 9887797112474236461060) (lf 102263507845178) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 103915996995733) (lf 138549069316186) (lf 103915996995733) (lf 103915996995733)) (node (lf 16577650839) (lf 1144030862041284692) (lf 16577650839) (lf 16577650839)) (node (lf 17114783983) (lf 1153035863883120662) (lf 17114783983) (lf 17114783983))) (node (node (lf 1253401) (lf 126451354222599) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 1035923579323858990) (lf 68723570860061) (lf 68723570860061)) (node (lf 8707908163813707907236) (lf 124805308383252) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522871) (lf 1044938478381236284) (lf 3522871) (lf 3522871))) (node (node (lf 8338730055520019054755) (lf 1135009369000722460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 102262098198586) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194637) (lf 720654015100207116) (lf 7584194637) (lf 7584194637)) (node (lf 3391851) (lf 7674692312553558081592) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 125354929586181) (lf 188423) (lf 188423)) (node (lf 26941189316623) (lf 102265185206330) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107603027) (lf 963883576398102606) (lf 6107603027) (lf 6107603027)) (node (lf 1040503) (lf 140748226986004) (lf 1040503) (lf 1040503))) (node (node (lf 5435957263) (lf 113258623926350) (lf 5435957263) (lf 5435957263)) (node (lf 3825524759) (lf 138549069316208) (lf 3825524759) (lf 3825524759)) (node (lf 119311441764553) (lf 1135024762163953750) (lf 119311441764553) (lf 119311441764553)) (node (lf 3514795) (lf 1153018271965249562) (lf 3514795) (lf 3514795))) (node (node (lf 14564139161) (lf 10603823132) (lf 14564139161) (lf 14564139161)) (node (lf 8523341871) (lf 927840484519936052) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394278) (lf 124807724400708) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227973) (lf 140751448309840) (lf 3227973) (lf 3227973))) (node (node (lf 8486285992611741450374) (lf 1035941170838618140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 9371900854828492554298) (lf 7047028805) (lf 7047028805)) (node (lf 8523735087) (lf 120957017620492) (lf 8523735087) (lf 8523735087)) (node (lf 3252619) (lf 140752253812792) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1187973) (lf 927837189676056622) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651726) (lf 10603987020) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307530437) (lf 1026933972255146062) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007675) (lf 1153024868632461332) (lf 1007675) (lf 1007675))) (node (node (lf 1543675923) (lf 116557159006292) (lf 1543675923) (lf 1543675923)) (node (lf 12416614568) (lf 837765195719196718) (lf 12416614568) (lf 12416614568)) (node (lf 2064605) (lf 138546787582042) (lf 2064605) (lf 2064605)) (node (lf 3260687) (lf 1153035864151556122) (lf 3260687) (lf 3260687))) (node (node (lf 33537050976269) (lf 954858784151683100) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228325425) (lf 954862085102796852) (lf 4228325425) (lf 4228325425)) (node (lf 128108541542568) (lf 1044959919260631078) (lf 128108541542568) (lf 128108541542568)) (node (lf 3490133) (lf 1153040262869221412) (lf 3490133) (lf 3490133))) (node (node (lf 11879653543) (lf 117655261069340) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 102262098362426) (lf 6107537483) (lf 6107537483)) (node (lf 958563) (lf 7674701295563557027852) (lf 958563) (lf 958563)) (node (lf 3539325) (lf 1153035866567475262) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1812062219) (lf 1026919680013271092) (lf 1812062219) (lf 1812062219)) (node (lf 12148170899) (lf 116558836531284) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 116556286345300) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104127525053) (lf 140748227002390) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 46732801187861) (lf 125353251864672) (lf 46732801187861) (lf 46732801187861)) (node (lf 105016045559987) (lf 9298113871936450363438) (lf 105016045559987) (lf 105016045559987)) (node (lf 843875) (lf 1144052852273938528) (lf 843875) (lf 843875)) (node (lf 3195173) (lf 972874287273410608) (lf 3195173) (lf 3195173))) (node (node (lf 12819095703) (lf 98962489376796) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1135006070466150452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133264657432618) (lf 140752723673156) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440993) (lf 7674674293757002055728) (lf 3440993) (lf 3440993))) (node (node (lf 1532075) (lf 1035953265466703900) (lf 1532075) (lf 1532075)) (node (lf 100949364581849158054887438) (lf 1026933971449659468) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2023603) (lf 846764700405825550) (lf 2023603) (lf 2023603)) (lf 98965106622492))))) (node (node (node (node (node (lf 548875) (lf 117653515763719) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 126451354222620) (lf 12550758539) (lf 12550758539)) (node (lf 14027448519) (lf 116554675683404) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 1153011674090078222) (lf 1859763) (lf 1859763))) (node (node (lf 13624254603) (lf 1135006071070359604) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 1144030864188883028) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419557713788950) (lf 116555749523540) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9335178535360133824700) (lf 7674674279463350894614) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 810731505810817156) (lf 9060679776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150620029098) (lf 95663954804782) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 1135033558256975974) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 855785095008075832) (lf 3457327) (lf 3457327))) (node (node (lf 10805821592) (lf 1135006070465789980) (lf 10805821592) (lf 10805821592)) (node (lf 125908377182403) (lf 98964100481076) (lf 125908377182403) (lf 125908377182403)) (node (lf 1958115) (lf 140751447810128) (lf 1958115) (lf 1958115)) (node (lf 3391845) (lf 7674701315354766327856) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 102265185689658) (lf 1597603) (lf 1597603)) (node (lf 846773498378748044) (lf 95668115734574) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 62128917192781) (lf 126451891093580) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980549813) (lf 1153049057485979662) (lf 16980549813) (lf 16980549813))) (node (node (lf 81605370723237347941498886) (lf 1144016568994218042) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973625493) (lf 138549069316192) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882133) (lf 117655261102166) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249059068) (lf 846764701211131930) (lf 17249059068) (lf 17249059068))) (node (node (lf 5972893717) (lf 138547525812336) (lf 5972893717) (lf 5972893717)) (node (lf 12685107381) (lf 9372080992216517935150) (lf 12685107381) (lf 12685107381)) (node (lf 57731273252903) (lf 1044959918052671508) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506491) (lf 1044939577892864062) (lf 3506491) (lf 3506491))) (node (node (lf 15369281699) (lf 6443073564) (lf 15369281699) (lf 15369281699)) (node (lf 8486430125394151096454) (lf 927843783860142138) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941733) (lf 7231790286609372577804) (lf 1941733) (lf 1941733)) (node (lf 3441009) (lf 7969849224932702535736) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1368199) (lf 10604306544) (lf 1368199) (lf 1368199)) (node (lf 97318524510375) (lf 102265185370170) (lf 97318524510375) (lf 97318524510375)) (node (lf 14295916739) (lf 9298122896727891165262) (lf 14295916739) (lf 14295916739)) (node (lf 17114783959) (lf 990888684977258516) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805715087) (lf 113258758340686) (lf 10805715087) (lf 10805715087)) (node (lf 1515577) (lf 810743595539005486) (lf 1515577) (lf 1515577)) (node (lf 977398781112287384) (lf 7516979290) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3227913) (lf 1153022670011826202) (lf 3227913) (lf 3227913))) (node (node (lf 10404224881745549475850) (lf 10603986972) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 105015911243935) (lf 98964100186164) (lf 105015911243935) (lf 105015911243935)) (node (lf 62129454243941) (lf 127558583844968) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342663) (lf 17181671584) (lf 3342663) (lf 3342663))) (node (node (lf 2751782949) (lf 963886874261880860) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 963872582892437562) (lf 14027399367) (lf 14027399367)) (node (lf 17114718415) (lf 990888684440387596) (lf 17114718415) (lf 17114718415)) (node (lf 3473785) (lf 990899682778054716) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1384593) (lf 1035923580733145134) (lf 1384593) (lf 1384593)) (node (lf 7583703057) (lf 139648580960332) (lf 7583703057) (lf 7583703057)) (node (lf 121510599237781) (lf 1135020364117442638) (lf 121510599237781) (lf 121510599237781)) (node (lf 1711436586065756268) (lf 1153035863748902932) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10403094675) (lf 1026938371710943318) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 963865983540887598) (lf 1531963) (lf 1531963)) (node (lf 17114456223) (lf 125352379449440) (lf 17114456223) (lf 17114456223)) (node (lf 3277077) (lf 828752502127525924) (lf 3277077) (lf 3277077))) (node (node (lf 105014166282391) (lf 1035923578652311580) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926021652528) (lf 9298122882434240004148) (lf 175926021652528) (lf 175926021652528)) (node (lf 909421) (lf 140752723509296) (lf 909421) (lf 909421)) (node (lf 3277145) (lf 990893084231794726) (lf 3277145) (lf 3277145))) (node (node (lf 15637749925) (lf 125351037190172) (lf 15637749925) (lf 15637749925)) (node (lf 113263322349706) (lf 1035930176393625658) (lf 113263322349706) (lf 113263322349706)) (node (lf 974899) (lf 990910674673270796) (lf 974899) (lf 974899)) (node (lf 3473791) (lf 1153049061109858372) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204357) (lf 125353386082332) (lf 1204357) (lf 1204357)) (node (lf 11476967565) (lf 138546787516444) (lf 11476967565) (lf 11476967565)) (node (lf 14027448463) (lf 1144031961552699468) (lf 14027448463) (lf 14027448463)) (node (lf 8389599349) (lf 1153018271159943182) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476885643) (lf 927843786880041018) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 117658348290134) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384919) (lf 8486529211176512684116) (lf 14564384919) (lf 14564384919)) (node (lf 1720444884832141374) (lf 990895282181341206) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1237015) (lf 125353252028516) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1144009971320176686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076771388835266596) (lf 1144052852273938544) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424565) (lf 1044936279357980728) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 954865381221548060) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 9372080995515052818484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859755) (lf 140751984681048) (lf 1859755) (lf 1859755)) (node (lf 3359079) (lf 7969930285327948841008) (lf 3359079) (lf 3359079)))) (node (node (node (lf 303109) (lf 116558836834388) (lf 303109) (lf 303109)) (node (lf 1062952877562298508) (lf 963869286907691060) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 114912791167120) (lf 138546787582028) (lf 114912791167120) (lf 114912791167120)) (node (lf 2023543) (lf 792721505279934484) (lf 2023543) (lf 2023543))) (node (node (lf 6420178585566483398790) (lf 8926396492) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424759956) (lf 125354929750116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332425) (lf 1035945568885276758) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105596) (lf 120957017735194) (lf 2105596) (lf 2105596))) (node (node (lf 12416393367) (lf 138547525812344) (lf 12416393367) (lf 12416393367)) (node (lf 138551150198964) (lf 7896044232040197341236) (lf 138551150198964) (lf 138551150198964)) (node (lf 131407277777095) (lf 124805308432410) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408193) (lf 972886381901316166) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 8053686300) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 927843785873408058) (lf 1646665) (lf 1646665)) (node (lf 8523751535) (lf 6789095450437302304780) (lf 8523751535) (lf 8523751535)) (node (lf 3539313) (lf 990899682509619256) (lf 3539313) (lf 3539313)))) (node (node (node (lf 598023) (lf 138549069389948) (lf 598023) (lf 598023)) (node (lf 131403519221927) (lf 102265185566778) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 1135020364117262414) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164280) (lf 7674674278363839266836) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11879456909) (lf 963886877416013908) (lf 11879456909) (lf 11879456909)) (node (lf 991289) (lf 837765193303277614) (lf 991289) (lf 991289)) (node (lf 1558312547387064346) (lf 125351842578522) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3195149) (lf 1153024869035114522) (lf 3195149) (lf 3195149))) (node (node (lf 102265185853586) (lf 10604183580) (lf 102265185853586) (lf 102265185853586)) (node (lf 105015844126878) (lf 927840485727911988) (lf 105015844126878) (lf 105015844126878)) (node (lf 62129454243913) (lf 1022420480512458788) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359055) (lf 1153018272636338212) (lf 3359055) (lf 3359055))) (node (node (lf 3288670245) (lf 116555749425180) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 1035930175722438714) (lf 14564270277) (lf 14564270277)) (node (lf 62129454063665) (lf 7674674273965792755724) (lf 62129454063665) (lf 62129454063665)) (node (lf 3219847) (lf 990906279847919676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1646761) (lf 1144009971790233646) (lf 1646761) (lf 1646761)) (node (lf 97318457376912) (lf 1026933975342153806) (lf 97318457376912) (lf 97318457376912)) (node (lf 121510330671253) (lf 963886874932985940) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088513050675347516) (lf 747685509140365334) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013723795) (lf 1135024762768031830) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 927837187193028654) (lf 34638576050203) (lf 34638576050203)) (node (lf 17047339166) (lf 126451891093600) (lf 17047339166) (lf 17047339166)) (node (lf 3211543) (lf 855775199403425830) (lf 3211543) (lf 3211543))) (node (node (lf 12819112095) (lf 1144009971319816220) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 98964100300852) (lf 5033730115) (lf 5033730115)) (node (lf 909411) (lf 120958628094008) (lf 909411) (lf 909411)) (node (lf 3440987) (lf 990895283255083046) (lf 3440987) (lf 3440987))) (node (node (lf 1400875) (lf 139646433181724) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386436) (lf 1135009369001164858) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 111830139851395718072385586) (lf 7674512145478718750734) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 10603429893) (lf 140752253927494) (lf 10603429893) (lf 10603429893))))) (node (node (node (node (lf 1204359) (lf 9060679708) (lf 1204359) (lf 1204359)) (node (lf 15906250917) (lf 1144052852273938460) (lf 15906250917) (lf 15906250917)) (node (lf 13893165199) (lf 139646433181772) (lf 13893165199) (lf 13893165199)) (node (lf 8389566565) (lf 1153025967741452302) (lf 8389566565) (lf 8389566565))) (node (node (lf 9887580933094851559428) (lf 1026922978682372154) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101716973740197) (lf 125354929586266) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 1035944470581657684) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067247) (lf 1153025968278323222) (lf 17249067247) (lf 17249067247))) (node (node (lf 7895918115861830975622) (lf 1144039658738401380) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107771) (lf 1135002771931267118) (lf 8389107771) (lf 8389107771)) (node (lf 134705543946405) (lf 936826794463068174) (lf 134705543946405) (lf 134705543946405)) (node (lf 3408183) (lf 936852087324147772) (lf 3408183) (lf 3408183))) (node (node (lf 12013838499) (lf 1026922976333217820) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 102261024456762) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 17181728988) (lf 1941613) (lf 1941613)) (node (lf 3506535) (lf 140752253747248) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1351813) (lf 10604290138) (lf 1351813) (lf 1351813)) (node (lf 34637904994347) (lf 98966650683444) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027391120) (lf 954876377143345230) (lf 14027391120) (lf 14027391120)) (node (lf 991351) (lf 972865490375082004) (lf 991351) (lf 991351))) (node (node (lf 1187857) (lf 954876379626373198) (lf 1187857) (lf 1187857)) (node (lf 3825623063) (lf 126454441377894) (lf 3825623063) (lf 3825623063)) (node (lf 103972048106303450790821912) (lf 1144031961552781398) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260675) (lf 7010555466210603302938) (lf 3260675) (lf 3260675))) (node (node (lf 14563877013) (lf 95668115193884) (lf 14563877013) (lf 14563877013)) (node (lf 8523341883) (lf 837768494790950964) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 124806919094328) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 972891879459455056) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 113255738097692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 954865382027067450) (lf 7047028807) (lf 7047028807)) (node (lf 7449927759) (lf 846764700271607820) (lf 7449927759) (lf 7449927759)) (node (lf 3473779) (lf 990910677626060856) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1253511) (lf 810743599364210734) (lf 1253511) (lf 1253511)) (node (lf 7010555477762724118670) (lf 116558836432972) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308436063486623812) (lf 113257751511118) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1024123) (lf 7010609506107596963860) (lf 1024123) (lf 1024123))) (node (node (lf 14027202705) (lf 1026937269984591879) (lf 14027202705) (lf 14027202705)) (node (lf 8120639541) (lf 837765194645454894) (lf 8120639541) (lf 8120639541)) (node (lf 16913244372) (lf 8053981274) (lf 16913244372) (lf 16913244372)) (node (lf 3162383) (lf 8560181047596826542106) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 837765192095219740) (lf 15944730714125) (lf 15944730714125)) (node (lf 139650795946142) (lf 7896161325630509187124) (lf 139650795946142) (lf 139650795946142)) (node (lf 66527500738633) (lf 1044959919126413348) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490127) (lf 1153024869706203172) (lf 3490127) (lf 3490127))) (node (node (lf 7046832169) (lf 117654187327516) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 1144016568389943354) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488242360368) (lf 7674692288364302270476) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3441021) (lf 1153049060572987452) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1812045835) (lf 98961147199495) (lf 1812045835) (lf 1812045835)) (node (lf 483379) (lf 1135020366399242318) (lf 483379) (lf 483379)) (node (lf 9003002018649834406036) (lf 1026937269984641108) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304224653501) (lf 936836693490270230) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7748434236364146507923) (lf 8926396506) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 954858784957300782) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 193520556769360) (lf 139646433362016) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277083) (lf 846773497706807344) (lf 3277083) (lf 3277083))) (node (node (lf 10671579279) (lf 954862082686615580) (lf 10671579279) (lf 10671579279)) (node (lf 13624729795) (lf 1035926877187604532) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 140749837393976) (lf 811051) (lf 811051)) (node (lf 3318163) (lf 1153025969352065062) (lf 3318163) (lf 3318163))) (node (node (lf 3959775267) (lf 8053850140) (lf 3959775267) (lf 3959775267)) (node (lf 44535523106831) (lf 9372080998813587701818) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007219) (lf 720660612304289806) (lf 2007219) (lf 2007219)) (node (lf 95666437472284) (lf 1153049061915164752) (lf 95666437472284) (lf 95666437472284))))) (node (node (node (node (lf 1335435) (lf 95668115922990) (lf 1335435) (lf 1335435)) (node (lf 12684927117) (lf 927837191353778222) (lf 12684927117) (lf 12684927117)) (node (lf 53331750412365) (lf 8053850188) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852564533) (lf 990906276760911886) (lf 7852564533) (lf 7852564533))) (node (node (lf 79174300680324) (lf 102263642062906) (lf 79174300680324) (lf 79174300680324)) (node (lf 99517816152213) (lf 139648580960346) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 1135023662652391508) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783935) (lf 140752253534230) (lf 17114783935) (lf 17114783935))) (node (node (lf 1677910037) (lf 126452897808486) (lf 1677910037) (lf 1677910037)) (node (lf 4094074909) (lf 1135002771931398190) (lf 4094074909) (lf 4094074909)) (node (lf 9003056068993060733092) (lf 1022407285298987028) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359035) (lf 140750106132540) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 1144016568389681180) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 102262635069498) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389501029) (lf 1152999579327774732) (lf 8389501029) (lf 8389501029)) (node (lf 3457387) (lf 990895284463042616) (lf 3457387) (lf 3457387)))) (node (node (node (lf 319495) (lf 125354929856612) (lf 319495) (lf 319495)) (node (lf 34637904994319) (lf 927843788423544890) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107619411) (lf 8412679181188222074958) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 7231862348601457147924) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 1026933973664432206) (lf 3288473613) (lf 3288473613)) (node (lf 4228177943) (lf 139648580960368) (lf 4228177943) (lf 4228177943)) (node (lf 119311441764505) (lf 1144031961552912470) (lf 119311441764505) (lf 119311441764505)) (node (lf 3547567) (lf 6936804518712649908250) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 113260301500444) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 963869282075770932) (lf 4228341807) (lf 4228341807)) (node (lf 8781695141208057757862) (lf 124807858618438) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260741) (lf 120960775880792) (lf 3260741) (lf 3260741))) (node (node (lf 1035920284480454790) (lf 113257214492700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973352521) (lf 963872581281824826) (lf 5973352521) (lf 5973352521)) (node (lf 7449731119) (lf 1044923083876270092) (lf 7449731119) (lf 7449731119)) (node (lf 3375481) (lf 1153049060304551992) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1253509) (lf 954858787440328750) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715618958) (lf 126454441230412) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307530389) (lf 1026933972792016974) (lf 119311307530389) (lf 119311307530389)) (node (lf 2072827) (lf 7674701299961603538964) (lf 2072827) (lf 2072827))) (node (node (lf 1812111379) (lf 116556286296071) (lf 1812111379) (lf 1812111379)) (node (lf 12416614552) (lf 837765196256067630) (lf 12416614552) (lf 12416614552)) (node (lf 16913244372) (lf 139646433427546) (lf 16913244372) (lf 16913244372)) (node (lf 3326223) (lf 1153040262198132762) (lf 3326223) (lf 3326223))) (node (node (lf 1279055281468424212) (lf 963865983540641820) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4094107697) (lf 963869282344288308) (lf 4094107697) (lf 4094107697)) (node (lf 1049465172316979368) (lf 140752723427366) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359063) (lf 6789194543922755797030) (lf 3359063) (lf 3359063))) (node (node (lf 12416524455) (lf 117655797940252) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 102262635233338) (lf 6107553867) (lf 6107553867)) (node (lf 958547) (lf 990896381021896716) (lf 958547) (lf 958547)) (node (lf 3359103) (lf 8560262132181328658494) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2885902347) (lf 1026919677798285319) (lf 2885902347) (lf 2885902347)) (node (lf 12550824099) (lf 1026937273877037140) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1135023662652145748) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131228) (lf 7674593214670058078230) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 83417800140907063963435012) (lf 126452763508832) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105016045559963) (lf 963865984212058158) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876195) (lf 125352379547748) (lf 1876195) (lf 1876195)) (node (lf 3227941) (lf 120958091526192) (lf 3227941) (lf 3227941))) (node (node (lf 12819095695) (lf 1026919677798285340) (lf 12819095695) (lf 12819095695)) (node (lf 1613893) (lf 1144013269855109172) (lf 1613893) (lf 1613893)) (node (lf 1958125) (lf 1044959921408114758) (lf 1958125) (lf 1958125)) (node (lf 3473761) (lf 8560118009296671146032) (lf 3473761) (lf 3473761))) (node (node (lf 1400971) (lf 125351842578460) (lf 1400971) (lf 1400971)) (node (lf 12322920481182758551566) (lf 113257751363660) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056419) (lf 936836692953399310) (lf 2056419) (lf 2056419)) (lf 102263507337244))))) (node (node (node (node (node (lf 286739) (lf 117656804573212) (lf 286739) (lf 286739)) (node (lf 11879669925) (lf 126451891093532) (lf 11879669925) (lf 11879669925)) (node (lf 131405666967751) (lf 117655261069388) (lf 131405666967751) (lf 131405666967751)) (node (lf 1728691) (lf 7674593210272011567118) (lf 1728691) (lf 1728691))) (node (node (lf 10403045515) (lf 1144013270325116980) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286629) (lf 117658348109910) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384979) (lf 116556286394452) (lf 14564384979) (lf 14564384979)) (node (lf 2089087) (lf 990893083158052886) (lf 2089087) (lf 2089087))) (node (node (lf 954846693886673028) (lf 138547391594592) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029082) (lf 95665028546606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731139018789) (lf 1144040757645934694) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 936849888300892216) (lf 3244337) (lf 3244337))) (node (node (lf 10805821584) (lf 1144013269854748700) (lf 10805821584) (lf 10805821584)) (node (lf 954873085387358340) (lf 1144013269855240244) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1958091) (lf 140752723771472) (lf 1958091) (lf 1958091)) (node (lf 3424613) (lf 1153025970023153712) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7158066364012550996100) (lf 10604306508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877965000868) (lf 95668115800110) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 62128917192777) (lf 8053981260) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443547861) (lf 720658413683654676) (lf 16443547861) (lf 16443547861))) (node (node (lf 9961593105863934074886) (lf 113258623778892) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 134702591025317) (lf 139648580960352) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348809) (lf 1135024762163773526) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249059068) (lf 855771900465889306) (lf 17249059068) (lf 17249059068))) (node (node (lf 5973155865) (lf 139646903238768) (lf 5973155865) (lf 5973155865)) (node (lf 139100906021045) (lf 837768491838160948) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798918) (lf 124805308399638) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 140750240350270) (lf 3522875) (lf 3522875))) (node (node (lf 12148088997) (lf 125351037075484) (lf 12148088997) (lf 12148088997)) (node (lf 8486466154191170060422) (lf 927843784262795322) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2072813) (lf 720658413146783756) (lf 2072813) (lf 2072813)) (node (lf 3457393) (lf 990896383974686776) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1630343) (lf 10604290168) (lf 1630343) (lf 1630343)) (node (lf 97318524510351) (lf 1026922980225876026) (lf 97318524510351) (lf 97318524510351)) (node (lf 14295916691) (lf 9371909873022863589454) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 1153018271562596372) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456911) (lf 1135020364721520718) (lf 11879456911) (lf 11879456911)) (node (lf 466997) (lf 7896017207143898185774) (lf 466997) (lf 466997)) (node (lf 119311374549144) (lf 8053850202) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260681) (lf 7010609509406131847194) (lf 3260681) (lf 3260681))) (node (node (lf 102815008776339) (lf 125354929586204) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866543) (lf 1135006070465986612) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500755045) (lf 17181728928) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375437) (lf 140753058922600) (lf 3375437) (lf 3375437))) (node (node (lf 3288670247) (lf 116554273030172) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 9298122885732774887482) (lf 14564270279) (lf 14564270279)) (node (lf 17114718383) (lf 1153018271025725452) (lf 17114718383) (lf 17114718383)) (node (lf 3506553) (lf 1153029269363392572) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1646737) (lf 95666438012974) (lf 1646737) (lf 1646737)) (node (lf 11216124826914795094032) (lf 954876381304094798) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134704738771141) (lf 1144027563506401358) (lf 134704738771141) (lf 134704738771141)) (node (lf 14020088513050675347516) (lf 140752253517844) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013707411) (lf 117656670568534) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399003) (lf 95663954690094) (lf 34638710399003) (lf 34638710399003)) (node (lf 17047404750) (lf 1135032458745249888) (lf 17047404750) (lf 17047404750)) (node (lf 3293461) (lf 936838893184614436) (lf 3293461) (lf 3293461))) (node (node (lf 10805829783) (lf 95665028186140) (lf 10805829783) (lf 10805829783)) (node (lf 175925887434800) (lf 9371909858729212428340) (lf 175925887434800) (lf 175925887434800)) (node (lf 893027) (lf 1022424879901212728) (lf 893027) (lf 893027)) (node (lf 3342681) (lf 8560118003799113007142) (lf 3342681) (lf 3342681))) (node (node (lf 12416589993) (lf 7516930076) (lf 12416589993) (lf 12416589993)) (node (lf 44535388921925) (lf 1035930176930496570) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 140752253452300) (lf 811091) (lf 811091)) (node (lf 3506559) (lf 990906280519008326) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335429) (lf 126452897726492) (lf 1335429) (lf 1335429)) (node (lf 12684976269) (lf 139646433361948) (lf 12684976269) (lf 12684976269)) (node (lf 13893198023) (lf 6443188300) (lf 13893198023) (lf 13893198023)) (node (lf 8121131109) (lf 7674674275065304383502) (lf 8121131109) (lf 8121131109))) (node (node (lf 13624369291) (lf 954865384510095418) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593337380) (lf 117658348355670) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 1026937271326900308) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884832075838) (lf 1153024868766679062) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10256777027746147745798) (lf 125352379449351) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548349) (lf 1026916379263762478) (lf 1548349) (lf 1548349)) (node (lf 130307766132933) (lf 1144052852273938552) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473717) (lf 140749837697080) (lf 3473717) (lf 3473717))) (node (node (lf 2886000675) (lf 963872580610506780) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276696404100) (lf 927843783054819386) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2056363) (lf 140752723837016) (lf 2056363) (lf 2056363)) (node (lf 3408231) (lf 990906279042613296) (lf 3408231) (lf 3408231)))) (node (node (node (lf 565253) (lf 116558836850772) (lf 565253) (lf 565253)) (node (lf 1062952877964951692) (lf 98966650437684) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 114912791167120) (lf 139646433427532) (lf 114912791167120) (lf 114912791167120)) (node (lf 8523817079) (lf 828750302298963988) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600770206283894702214) (lf 8926462028) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9002839869819446395028) (lf 1135032461027147876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769429) (lf 117655261151318) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 1044923084815794202) (lf 3162371) (lf 3162371))) (node (node (lf 14563877015) (lf 139646903238776) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 837768492777685044) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 124805576917028) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440961) (lf 120959567921222) (lf 3440961) (lf 3440961))) (node (node (lf 3154452519) (lf 138546787221532) (lf 3154452519) (lf 3154452519)) (node (lf 4899528773) (lf 9298086856935755857978) (lf 4899528773) (lf 4899528773)) (node (lf 7584211023) (lf 7674539165976971395084) (lf 7584211023) (lf 7584211023)) (node (lf 3359091) (lf 1153029269094957112) (lf 3359091) (lf 3359091)))) (node (node (node (lf 598057) (lf 138549069406332) (lf 598057) (lf 598057)) (node (lf 105015240155279) (lf 1135009371282964538) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933972369429) (lf 1026933971449806926) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872496543863466033208) (lf 990893083023835156) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14026940557) (lf 116557158809684) (lf 14026940557) (lf 14026940557)) (node (lf 8120639529) (lf 7600896323561772761134) (lf 8120639529) (lf 8120639529)) (node (lf 1558312547386998810) (lf 1135032458745249882) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3244301) (lf 7674701303260138422298) (lf 3244301) (lf 3244301))) (node (node (lf 102265185853578) (lf 138549069316124) (lf 102265185853578) (lf 102265185853578)) (node (lf 139650796044462) (lf 927840486801653812) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500754985) (lf 936838889090973732) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408207) (lf 7010591500505180471332) (lf 3408207) (lf 3408207))) (node (node (lf 3825541157) (lf 116556286296092) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 102262098313274) (lf 15638012101) (lf 15638012101)) (node (lf 13577312605488510992464) (lf 990893082486964236) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3375485) (lf 1153035866433257532) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7379454317793767374980) (lf 837768495663366196) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1466419) (lf 1035941174596911182) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 8412679184486756958292) (lf 134705007206549) (lf 134705007206549)) (node (lf 141304224719069) (lf 792721505414152214) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161207443) (lf 1144031962157006934) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 927837188803641390) (lf 32439015923739) (lf 32439015923739)) (node (lf 193520556769360) (lf 1135033558256894048) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227927) (lf 1044926383753330726) (lf 3227927) (lf 3227927))) (node (node (lf 105014032031895) (lf 837768490630152220) (lf 105014032031895) (lf 105014032031895)) (node (lf 5570601027) (lf 1135006070466101300) (lf 5570601027) (lf 5570601027)) (node (lf 909387) (lf 1044959920468590648) (lf 909387) (lf 909387)) (node (lf 3473755) (lf 1153024869840420902) (lf 3473755) (lf 3473755))) (node (node (lf 3154468899) (lf 125351037239324) (lf 3154468899) (lf 3154468899)) (node (lf 12249124497688531386380) (lf 1144016568390123578) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023669) (lf 1153002877996924942) (lf 2023669) (lf 2023669)) (node (lf 10604290076) (lf 990910679236673616) (lf 10604290076) (lf 10604290076))))) (node (node (node (node (lf 1335431) (lf 138547525812252) (lf 1335431) (lf 1335431)) (node (lf 12685025421) (lf 810743601041932334) (lf 12685025421) (lf 12685025421)) (node (lf 16040714383) (lf 125351037239372) (lf 16040714383) (lf 16040714383)) (node (lf 8389566549) (lf 1153029266276384782) (lf 8389566549) (lf 8389566549))) (node (node (lf 81000833945388945089052676) (lf 102263507779642) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740181) (lf 10604118106) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577650887) (lf 116556286525524) (lf 16577650887) (lf 16577650887)) (node (lf 141304358887615) (lf 1153030366324899862) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 963853893275631750) (lf 126451354222597) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064504349) (lf 1144009971320225838) (lf 33539064504349) (lf 33539064504349)) (node (lf 9003074085041039229124) (lf 140752723230734) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424567) (lf 972880884343177276) (lf 3424567) (lf 3424567))) (node (node (lf 11476983971) (lf 102262098051100) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1026922976333365306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194661) (lf 17181925596) (lf 7584194661) (lf 7584194661)) (node (lf 3260777) (lf 1153049059767681072) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1613957) (lf 10604306522) (lf 1613957) (lf 1613957)) (node (lf 26941189349391) (lf 1135006072748081204) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728595) (lf 8412670173988967317582) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 120957017686036) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140973581) (lf 963883578881130574) (lf 1140973581) (lf 1140973581)) (node (lf 4228325415) (lf 1135033560538775654) (lf 4228325415) (lf 4228325415)) (node (lf 103972048137830297584074776) (lf 1026938370838528086) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3293443) (lf 7674638252865355120666) (lf 3293443) (lf 3293443))) (node (node (lf 12416458905) (lf 98966650126364) (lf 12416458905) (lf 12416458905)) (node (lf 516143) (lf 9297996781644673400884) (lf 516143) (lf 516143)) (node (lf 135805189808295) (lf 124807187529788) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178821) (lf 120960239009872) (lf 3178821) (lf 3178821))) (node (node (lf 127005338427555) (lf 113256140750876) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 8412670162993851039802) (lf 5436416069) (lf 5436416069)) (node (lf 7449927727) (lf 936836692819181580) (lf 7449927727) (lf 7449927727)) (node (lf 3506547) (lf 1153040264211398712) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1384583) (lf 837765197128482862) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651750) (lf 117658348077132) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063486623764) (lf 1135020364117311566) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1040507) (lf 7674692292762348781588) (lf 1040507) (lf 1040507))) (node (node (lf 7674638256168252850316) (lf 1035944471454072916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 8412553062806469427246) (lf 8120639529) (lf 8120639529)) (node (lf 1810644) (lf 138546787516506) (lf 1810644) (lf 1810644)) (node (lf 3211535) (lf 990906277566218266) (lf 3211535) (lf 3211535))) (node (node (lf 33537051025429) (lf 95662612267036) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228358201) (lf 954862083492184116) (lf 4228358201) (lf 4228358201)) (node (lf 108807751456828358694338600) (lf 1022413883576811558) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391829) (lf 7674701308757696561188) (lf 3391829) (lf 3391829))) (node (node (lf 7046897705) (lf 1026938369496236060) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 1026922976333529146) (lf 1663051) (lf 1663051)) (node (lf 13577312604388730732592) (lf 990895281510252556) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3473789) (lf 7969930293024530235454) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2885787659) (lf 954862085975212084) (lf 2885787659) (lf 2885787659)) (node (lf 12550840499) (lf 1144027565653999694) (lf 12550840499) (lf 12550840499)) (node (lf 9002984002601856041108) (lf 1035944469373599828) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224522429) (lf 120957017702422) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1220629) (lf 8926462042) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 8412670156396781273134) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 193520556769360) (lf 138546787582048) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375389) (lf 855780696961564720) (lf 3375389) (lf 3375389))) (node (node (lf 12819095707) (lf 963869282075574300) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 98963563479092) (lf 14161600707) (lf 14161600707)) (node (lf 1007659) (lf 1022431477239513148) (lf 1007659) (lf 1007659)) (node (lf 3375457) (lf 1153035864956862502) (lf 3375457) (lf 3375457))) (node (node (lf 1433771) (lf 138546787385372) (lf 1433771) (lf 1433771)) (node (lf 12322920481182758551622) (lf 963883575726948428) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023651) (lf 8559982882616152113166) (lf 2023651) (lf 2023651)) (node (lf 95666571690012) (lf 1044956074325377112) (lf 95666571690012) (lf 95666571690012))))) (node (node (node (node (lf 1597579) (lf 98966650789940) (lf 1597579) (lf 1597579)) (node (lf 15906349221) (lf 95668115554350) (lf 15906349221) (lf 15906349221)) (node (lf 62127843434573) (lf 138546787385420) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852433461) (lf 1153035863346249742) (lf 7852433461) (lf 7852433461))) (node (node (lf 1171471) (lf 1135009369605242938) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 126454441230432) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 1144030862041350228) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114718399) (lf 1153049058022850582) (lf 17114718399) (lf 17114718399))) (node (node (lf 3825410071) (lf 126452763656294) (lf 3825410071) (lf 3825410071)) (node (lf 8389107765) (lf 1144009971320356910) (lf 8389107765) (lf 8389107765)) (node (lf 9003074083391570215076) (lf 1022418280415428628) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391803) (lf 936853186835775550) (lf 3391803) (lf 3391803))) (node (node (lf 10773348921001831055364) (lf 113254932774940) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023044291) (lf 1135009369000869946) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693645) (lf 720657313635139596) (lf 7315693645) (lf 7315693645)) (node (lf 3285391) (lf 8560136028093227171896) (lf 3285391) (lf 3285391)))) (node (node (node (lf 581639) (lf 125354929586183) (lf 581639) (lf 581639)) (node (lf 34637770743823) (lf 954865386187817018) (lf 34637770743823) (lf 34637770743823)) (node (lf 6107586627) (lf 8486466157483194499150) (lf 6107586627) (lf 6107586627)) (node (lf 974951) (lf 6936768486617095995412) (lf 974951) (lf 974951))) (node (node (lf 5435957261) (lf 113258624057422) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544570687526) (lf 138549069316216) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 119311374647496) (lf 9372081014206750490710) (lf 119311374647496) (lf 119311374647496)) (node (lf 3383707) (lf 7010591495007622332442) (lf 3383707) (lf 3383707))) (node (node (lf 50029725442067) (lf 116558836432924) (lf 50029725442067) (lf 50029725442067)) (node (lf 8523341883) (lf 98962086920244) (lf 8523341883) (lf 8523341883)) (node (lf 9076843046387410583718) (lf 124808529707088) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342661) (lf 1044953871544025176) (lf 3342661) (lf 3342661))) (node (node (lf 1035923583082487942) (lf 113257751363612) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047094345) (lf 8412679170193105797178) (lf 7047094345) (lf 7047094345)) (node (lf 17114718439) (lf 140748226920460) (lf 17114718439) (lf 17114718439)) (node (lf 3408249) (lf 7674701321951836094524) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1384581) (lf 95666437832750) (lf 1384581) (lf 1384581)) (node (lf 8781505959233624260750) (lf 10604118092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785941) (lf 1035941171509903438) (lf 121510330785941) (lf 121510330785941)) (node (lf 2089211) (lf 990896381558767636) (lf 2089211) (lf 2089211))) (node (node (lf 5570207763) (lf 1135023663256404052) (lf 5570207763) (lf 5570207763)) (node (lf 101716906541208) (lf 9297996778346138517550) (lf 101716906541208) (lf 101716906541208)) (node (lf 17114521807) (lf 1144052852273938522) (lf 17114521807) (lf 17114521807)) (node (lf 3178773) (lf 140752253567002) (lf 3178773) (lf 3178773))) (node (node (lf 1279055281468424204) (lf 95663551791132) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1441185969646010416) (lf 963869282746941492) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1049465172316979368) (lf 936845486160740400) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424599) (lf 8560081975002093977638) (lf 3424599) (lf 3424599))) (node (node (lf 15637749927) (lf 1135024762163740700) (lf 15637749927) (lf 15637749927)) (node (lf 6107521091) (lf 1135009369001033786) (lf 6107521091) (lf 6107521091)) (node (lf 958515) (lf 1153025967607234572) (lf 958515) (lf 958515)) (node (lf 3383707) (lf 1153040264614051902) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597722763) (lf 98964972896308) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 116558836662356) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587159) (lf 1144030862041104468) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445872513900345131196) (lf 990883187553255446) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 83418980732527781374738436) (lf 8926396512) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916399648923) (lf 963865985285799982) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892579) (lf 1135032458745348196) (lf 1892579) (lf 1892579)) (node (lf 3309861) (lf 1044931881311469616) (lf 3309861) (lf 3309861))) (node (node (lf 7010483411371519295630) (lf 1035926877187244060) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 55531042086981) (lf 1026919679140855860) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941731) (lf 120960238510160) (lf 1941731) (lf 1941731)) (node (lf 3490145) (lf 1153022671488221232) (lf 3490145) (lf 3490145))) (node (node (lf 11745452195) (lf 125352379449372) (lf 11745452195) (lf 11745452195)) (node (lf 12322920480632667160590) (lf 1135020364117164108) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056403) (lf 120957017636878) (lf 2056403) (lf 2056403)) (lf 102263641554972))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9060433948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12685025451) (lf 1135033558256893980) (lf 12685025451) (lf 12685025451)) (node (lf 114912858267791) (lf 117655797940300) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056518695862450) (lf 1153012773601722382) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11476787339) (lf 102263507484730) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 117658348159062) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564384967) (lf 1135023662652194900) (lf 14564384967) (lf 14564384967)) (node (lf 1720444884832141422) (lf 1153022669743390742) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 954862087049461892) (lf 1035953267547095140) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150619963546) (lf 95665565417518) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076773038304280644) (lf 138546787582064) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 972878685319921720) (lf 3309873) (lf 3309873))) (node (node (lf 88521290481808) (lf 102259682131996) (lf 88521290481808) (lf 88521290481808)) (node (lf 1026930679425286276) (lf 1135006070466347060) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958059) (lf 140751448006736) (lf 1958059) (lf 1958059)) (node (lf 3457381) (lf 1153029268558086192) (lf 3457381) (lf 3457381)))) (node (node (node (lf 106501) (lf 113260301951054) (lf 106501) (lf 106501)) (node (lf 1062946280492531852) (lf 1135002774213197870) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 62128917192721) (lf 138546787516492) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443547829) (lf 720660612706942996) (lf 16443547829) (lf 16443547829))) (node (node (lf 96217938911371) (lf 8926265420) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 1035953269224816740) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 1144031961552732246) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249059068) (lf 936836693758705690) (lf 17249059068) (lf 17249059068))) (node (node (lf 10268893333) (lf 139647037456496) (lf 10268893333) (lf 10268893333)) (node (lf 16980091067) (lf 7600896326860307644468) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798886) (lf 124809334931478) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3350935) (lf 140750643003460) (lf 3350935) (lf 3350935))) (node (node (lf 15369412773) (lf 126450682920988) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489772093574) (lf 8486430117691059191866) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1957999) (lf 7010438364923710062604) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 8560145035292481929272) (lf 3482023) (lf 3482023)))) (node (node (node (lf 204807) (lf 10604306552) (lf 204807) (lf 204807)) (node (lf 105015240155303) (lf 1035930179480633402) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134467) (lf 113256140849230) (lf 14430134467) (lf 14430134467)) (node (lf 66527500640313) (lf 6936804515414115024916) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14026940559) (lf 1135020364855738446) (lf 14026940559) (lf 14026940559)) (node (lf 8120639541) (lf 810743596478529582) (lf 8120639541) (lf 8120639541)) (node (lf 119311240331416) (lf 138546787385434) (lf 119311240331416) (lf 119311240331416)) (node (lf 3293449) (lf 7674692296060883664922) (lf 3293449) (lf 3293449))) (node (node (lf 102815008776331) (lf 126454441230364) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551866527) (lf 1144013269854945332) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273498665) (lf 17181925536) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457357) (lf 7674593222366639472676) (lf 3457357) (lf 3457357))) (node (node (lf 3825541159) (lf 116554675683356) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 9371909862027747311674) (lf 15638012103) (lf 15638012103)) (node (lf 16040714415) (lf 6936804511016068513804) (lf 16040714415) (lf 16040714415)) (node (lf 3539321) (lf 1153030368875036732) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1384601) (lf 95666438078510) (lf 1384601) (lf 1384601)) (node (lf 11879702697) (lf 113260301598798) (lf 11879702697) (lf 11879702697)) (node (lf 119311307415701) (lf 1135020364117508174) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711436586065756220) (lf 1153049057888632852) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14161191059) (lf 117656670634070) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487963) (lf 95665565302830) (lf 33539064487963) (lf 33539064487963)) (node (lf 14362984606) (lf 1144039658134208608) (lf 14362984606) (lf 14362984606)) (node (lf 3326229) (lf 792724804620124198) (lf 3326229) (lf 3326229))) (node (node (lf 105014166282383) (lf 95665565057052) (lf 105014166282383) (lf 105014166282383)) (node (lf 1597507) (lf 98962489688116) (lf 1597507) (lf 1597507)) (node (lf 893003) (lf 120958627897400) (lf 893003) (lf 893003)) (node (lf 3359067) (lf 1153022670817132582) (lf 3359067) (lf 3359067))) (node (node (lf 15637815465) (lf 8053800988) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 9371981919621785370682) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 1153049057351761932) (lf 811059) (lf 811059)) (node (lf 3539327) (lf 1153035867104346182) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597573) (lf 8926396444) (lf 1597573) (lf 1597573)) (node (lf 12685025445) (lf 138546787581980) (lf 12685025445) (lf 12685025445)) (node (lf 13893197967) (lf 7516930124) (lf 13893197967) (lf 13893197967)) (node (lf 8121131093) (lf 1153022669206519822) (lf 8121131093) (lf 8121131093))) (node (node (lf 7453250302387237781643) (lf 102263641866298) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 1135024764445753430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 9298185950421209350228) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249067255) (lf 7674701301061115166742) (lf 17249067255) (lf 17249067255))) (node (node (lf 118208171532435) (lf 1135032459349426276) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124085) (lf 1035923578652721198) (lf 4094124085) (lf 4094124085)) (node (lf 128108474179749) (lf 124805308317708) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522869) (lf 855787294031331388) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 102260621656092) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 963872580610654266) (lf 1630279) (lf 1630279)) (node (lf 1663147) (lf 127558584336488) (lf 1663147) (lf 1663147)) (node (lf 3424615) (lf 1153035865627951152) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1155205) (lf 117658348462166) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 98966650486836) (lf 1433647) (lf 1433647)) (node (lf 14027440272) (lf 1144052852273938508) (lf 14027440272) (lf 14027440272)) (node (lf 8121147495) (lf 846764700808478740) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842263877932630150) (lf 138547391594572) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857884217955877012) (lf 1144039660281905252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 117655798022230) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 140748227035162) (lf 3195139) (lf 3195139))) (node (node (lf 10805780629) (lf 1144052852743716988) (lf 10805780629) (lf 10805780629)) (node (lf 516155) (lf 837768493180338228) (lf 516155) (lf 516155)) (node (lf 135805324288199) (lf 124805711134758) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473729) (lf 1044943975939375174) (lf 3473729) (lf 3473729))) (node (node (lf 3154436131) (lf 139646433067036) (lf 3154436131) (lf 3154436131)) (node (lf 5436416071) (lf 7896161328929044070458) (lf 5436416071) (lf 5436416071)) (node (lf 7584210991) (lf 792721504743063564) (lf 7584210991) (lf 7584210991)) (node (lf 3391859) (lf 990906279579484216) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760605869320014184452) (lf 139648581017726) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131404458762415) (lf 1144016570537721914) (lf 131404458762415) (lf 131404458762415)) (node (lf 46734814781461) (lf 1035941170838765646) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872496543862660726840) (lf 8560117993903508357140) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11879587985) (lf 116557293027412) (lf 11879587985) (lf 11879587985)) (node (lf 8120639513) (lf 7896044228741662457902) (lf 8120639513) (lf 8120639513)) (node (lf 12765696388194831515674) (lf 126451354222682) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260685) (lf 990896381961420826) (lf 3260685) (lf 3260685))) (node (node (lf 102264984453258) (lf 139648580960284) (lf 102264984453258) (lf 102264984453258)) (node (lf 139650796044446) (lf 927840487338524724) (lf 139650796044446) (lf 139650796044446)) (node (lf 66528037642341) (lf 936838890701586468) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440975) (lf 8560118002699601379364) (lf 3440975) (lf 3440975))) (node (node (lf 7046766629) (lf 1144030862041055260) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 102262635184186) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510992432) (lf 1153022669072302092) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3391869) (lf 1153040264479834172) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1138699) (lf 98961147199493) (lf 1138699) (lf 1138699)) (node (lf 434227) (lf 113260301779022) (lf 434227) (lf 434227)) (node (lf 134704470204565) (lf 9298122900026426048596) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224719037) (lf 828750302433181718) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12013756563) (lf 8926265434) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 9298086850338686091310) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 23623114840) (lf 8053981280) (lf 23623114840) (lf 23623114840)) (node (lf 3277079) (lf 140748629737510) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 98961147199516) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 1144013269855060020) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 140749837197368) (lf 909355) (lf 909355)) (node (lf 3490139) (lf 7674701309857208188966) (lf 3490139) (lf 3490139))) (node (node (lf 3959808043) (lf 126450683084828) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 1135009369001230394) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007267) (lf 720658413281001486) (lf 2007267) (lf 2007267)) (node (lf 10603429895) (lf 1153040265822011472) (lf 10603429895) (lf 10603429895))))) (node (node (node (node (lf 1597575) (lf 139646903238684) (lf 1597575) (lf 1597575)) (node (lf 15906349233) (lf 837765198806204462) (lf 15906349233) (lf 15906349233)) (node (lf 8781587041621250719886) (lf 126450683084876) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566517) (lf 990900779202691086) (lf 8389566517) (lf 8389566517))) (node (node (lf 9887797105876965343236) (lf 102263641997370) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915996995749) (lf 10604183642) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430036119) (lf 1135023662652325972) (lf 14430036119) (lf 14430036119)) (node (lf 17249067199) (lf 990906277297782806) (lf 17249067199) (lf 17249067199))) (node (node (lf 963857191877664902) (lf 126452763590758) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 68723570860085) (lf 1026916380605972526) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229092) (lf 140754333843470) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473719) (lf 120958896832572) (lf 3473719) (lf 3473719))) (node (node (lf 12013854883) (lf 102262634922012) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 1035930175722324026) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389533805) (lf 140753059471464) (lf 8389533805) (lf 8389533805)) (node (lf 3359083) (lf 7010609525898806263864) (lf 3359083) (lf 3359083)))) (node (node (node (lf 122887) (lf 10604290144) (lf 122887) (lf 122887)) (node (lf 34637904994343) (lf 1144013272002838580) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839167571) (lf 954876378753957966) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 1044923084413141012) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473615) (lf 963883579015348302) (lf 3288473615) (lf 3288473615)) (node (lf 4228325399) (lf 10604183664) (lf 4228325399) (lf 4228325399)) (node (lf 103972048137830297449857048) (lf 117655798153302) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3416479) (lf 990888685379911706) (lf 3416479) (lf 3416479))) (node (node (lf 14563942553) (lf 102265185058844) (lf 14563942553) (lf 14563942553)) (node (lf 1040447) (lf 9371783757939645825076) (lf 1040447) (lf 1040447)) (node (lf 9076870068535266394310) (lf 124807321747518) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195205) (lf 1044949473497514064) (lf 3195205) (lf 3195205))) (node (node (lf 783718705347707014) (lf 1026933971449659420) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286981) (lf 9298113878533520130106) (lf 5973286981) (lf 5973286981)) (node (lf 8523735119) (lf 972865489838211084) (lf 8523735119) (lf 8523735119)) (node (lf 3539315) (lf 1044956072177893432) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1646727) (lf 95666437718062) (lf 1646727) (lf 1646727)) (node (lf 8781442908838841073806) (lf 10603937868) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510599237843) (lf 1144027563506270286) (lf 121510599237843) (lf 121510599237843)) (node (lf 1007707) (lf 990895282047123476) (lf 1007707) (lf 1007707))) (node (node (lf 1204243) (lf 116557158940756) (lf 1204243) (lf 1204243)) (node (lf 101716906541208) (lf 8486340039101441851438) (lf 101716906541208) (lf 101716906541208)) (node (lf 16913244372) (lf 139646433362010) (lf 16913244372) (lf 16913244372)) (node (lf 3244303) (lf 8560226083593100328986) (lf 3244303) (lf 3244303))) (node (node (lf 33537051025421) (lf 927837185984806940) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228358193) (lf 8412670159695316156468) (lf 4228358193) (lf 4228358193)) (node (lf 128108541542600) (lf 936839988602601510) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424597) (lf 1153035864822644772) (lf 3424597) (lf 3424597))) (node (node (lf 11342766245) (lf 1035945568885194780) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 1035930175722487866) (lf 5302231115) (lf 5302231115)) (node (lf 974965) (lf 1153024868095590412) (lf 974965) (lf 974965)) (node (lf 3506557) (lf 990906279982137406) (lf 3506557) (lf 3506557)))) (node (node (node (lf 5033271307) (lf 98965106982964) (lf 5033271307) (lf 5033271307)) (node (lf 12148170915) (lf 116558836482132) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 116555749474388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664395965) (lf 1044923084547358742) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 46732801155093) (lf 138547391594586) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124557991190806554) (lf 954858786567913518) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 139646433427552) (lf 827491) (lf 827491)) (node (lf 3178789) (lf 936845490254381104) (lf 3178789) (lf 3178789))) (node (node (lf 10671546511) (lf 98962086723612) (lf 10671546511) (lf 10671546511)) (node (lf 14161633475) (lf 98964100350004) (lf 14161633475) (lf 14161633475)) (node (lf 614443) (lf 140754334220348) (lf 614443) (lf 614443)) (node (lf 3408225) (lf 140752253665318) (lf 3408225) (lf 3408225))) (node (node (lf 1400995) (lf 139646433230876) (lf 1400995) (lf 1400995)) (node (lf 12322785372643846045710) (lf 113256140750924) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 2023635) (lf 792721504877281294) (lf 2023635) (lf 2023635)) (node (lf 98964972404764) (lf 140753059414120) (lf 98964972404764) (lf 98964972404764))))) (node (node (node (node (lf 1335443) (lf 98966650806324) (lf 1335443) (lf 1335443)) (node (lf 15906152589) (lf 95668115603502) (lf 15906152589) (lf 15906152589)) (node (lf 62128917192783) (lf 139646433230924) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549861) (lf 1153040261392826382) (lf 16980549861) (lf 16980549861))) (node (node (lf 9961448974183116652550) (lf 1135009369739460666) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103916265447573) (lf 10604118112) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 9372081013107238862932) (lf 1777753) (lf 1777753)) (node (lf 9445881521099734106302) (lf 792721505682587674) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5972893719) (lf 1135033558861054054) (lf 5972893719) (lf 5972893719)) (node (lf 8389107741) (lf 1135002771931463726) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 1022420479438716948) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 972881983854805054) (lf 3440955) (lf 3440955))) (node (node (lf 88255274414891845003001860) (lf 117653516156956) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 1144016568389828666) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501005) (lf 6051198665889813790732) (lf 8389501005) (lf 8389501005)) (node (lf 3375473) (lf 1153024871048380472) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1171591) (lf 126454441500774) (lf 1171591) (lf 1171591)) (node (lf 34637770711055) (lf 963872585442574394) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586579) (lf 963883577471844430) (lf 6107586579) (lf 6107586579)) (node (lf 974935) (lf 7010555462912068419604) (lf 974935) (lf 974935))) (node (node (lf 5436219409) (lf 113258758275150) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544570687510) (lf 139648580960376) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 977398781112287384) (lf 125351037239386) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178761) (lf 7231952423892539605018) (lf 3178761) (lf 3178761))) (node (node (lf 50029725442059) (lf 117658348077084) (lf 50029725442059) (lf 50029725442059)) (node (lf 69823216705583) (lf 98962489573428) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870067985174806694) (lf 124809066578008) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162439) (lf 140751985180760) (lf 3162439) (lf 3162439))) (node (node (lf 1035923583015338118) (lf 1135020364117164060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047159881) (lf 8486466146488078221370) (lf 7047159881) (lf 7047159881)) (node (lf 16040911055) (lf 7010510422517748121612) (lf 16040911055) (lf 16040911055)) (node (lf 3424633) (lf 990896384243122236) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1646725) (lf 95666437881902) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 10604183628) (lf 1450033) (lf 1450033)) (node (lf 121510599237829) (lf 1035941172046774350) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056379) (lf 1153025968144105492) (lf 2056379) (lf 2056379))) (node (node (lf 1812127763) (lf 1144030862511161428) (lf 1812127763) (lf 1812127763)) (node (lf 12416516248) (lf 9371783754641110941742) (lf 12416516248) (lf 12416516248)) (node (lf 14430101663) (lf 1035953265466703968) (lf 14430101663) (lf 14430101663)) (node (lf 3195157) (lf 1153049058291286042) (lf 3195157) (lf 3195157))) (node (node (lf 88521357615255) (lf 95663954444316) (lf 88521357615255) (lf 88521357615255)) (node (lf 175926021685304) (lf 963869283820683316) (lf 175926021685304) (lf 175926021685304)) (node (lf 128108541313192) (lf 124809335144496) (lf 128108541313192) (lf 128108541313192)) (node (lf 3473751) (lf 1153018272770555942) (lf 3473751) (lf 3473751))) (node (node (lf 11879653541) (lf 1144031961552699420) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 1144016568389992506) (lf 13893198019) (lf 13893198019)) (node (lf 974947) (lf 990906276626694156) (lf 974947) (lf 974947)) (node (lf 3408255) (lf 140752253861950) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10403029131) (lf 98964972961844) (lf 10403029131) (lf 10403029131)) (node (lf 837768498751226002) (lf 116558836727892) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 1026937269984690260) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513900345000124) (lf 1153012774138593302) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 83418980840614172431630340) (lf 8926462048) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399583387) (lf 9298122879135705120814) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859779) (lf 1135032458745413732) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 140749300826160) (lf 3162407) (lf 3162407))) (node (node (lf 88521290481808) (lf 98963563118620) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926090784102505085681668) (lf 1035926877858742324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941707) (lf 124809335406672) (lf 1941707) (lf 1941707)) (node (lf 3514795) (lf 7674692308155511570480) (lf 3514795) (lf 3514795))) (node (node (lf 12550791339) (lf 1135032458745249820) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300615) (lf 1144027563506122828) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056371) (lf 140748226936846) (lf 2056371) (lf 2056371)) (lf 113258757996572))))))
set_option maxRecDepth 524288 in
private def p27406 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f743ba84eca0a7414c1f5478f8f1e1f043a747878f4e1e1a050c03701411b0e3dc86c3009d43d63c287c10fa5091e12381b8a1e71d84374c7c90dd143c63c8876c8f5f1f443d785ea916f0fcc23f88b68dbf1f2c36f50ef8d961b02876c0d9021943ae09681108e2b1f0438a47b18f821ec42f546d38f921b4a874c63b0902417429246cb8f961b2a873c0cf00d9439601c86eb02191be6027819d0df21b02871c03f04b91bee3dc86fa92272444489806ca1c33fec1ae414d827201b20a5c14d0032052a268cffd0c2a159c331447985e61c94268447188e217c423c50938cba171484947258e4a1ccc3b850df8cba19042de869ea02b196419e9014a1bb13c4358c6b10ecd1a3632b83330d19436e0678186a0b3416434f475d8f821d723cccfe10a0a3d5a2bcc5ad083a15e43cc83f48ea71dfc3a950d98e661c9286bc7170f231e9c3c850578cb20cf482b46898caa1a242f182eea1ab1ddc27750d38dea1f32868c25f04a9433e32c832f20ad43363ba84f0a19705840c150c98cbe19f42f98302a18f150c6c750c58fa21dda861c7cd0e971f743a5452989f214a2860c6350b621a1a85fc0c5015942f612f8360a1770e4429250b983ca0b8285bc43b09911b16362804ea16b078c2af47998f321f443a650b38876120a858c6bd0d0d41662fc83028fb716ac343479b8f3615e235bc6b70f9d1da620e85d08d7b195c3ed87df0d7a1adc3e6876920b2159c334506f8cae0f642cf906ea15f07fc2c850ad8fba1d9a855c6550d1942a60348180a14f1ddc278477d8f9e1f4439546b98d721df2852c5ab214718e434344c18c4211ca25ec4bd00d21302850c443088a009284fc7670d7a1e7c2e8509d8b72195431c83410d110f7e1f083df0049426e32a8663209a426632a86350b621a2284bc1e70ab9425627e85bf073e191429f5093868a1a7a848c1dd03ae145a847c4fd0a0206e23cbc6bd0f2e15e23b7c6b90edd42362cf908b8caa421c33190898f9a1af43b387db0e61421e1ed85b70caa175c2ed8687085e1322842c7d10ed141c62cb85ab20e21a1a841c687085f10bc3b450818c0e0dde046837701e2009283fc3270b4a089283ec24704d541ee27f8501004941e631b86868e8f1e9c3a350778b9e41d63e787d10f4141ce62e879ea0e30f6432a906f8fbe1adc3b487db0d7a1f3433185db099141b62d5906b8caa1a22834c4fb0c3e168428b50678f9a1af43ed8686a0cb02a40ff834304b1418e0ff8258a0c313ec2d19038a09b41343ed505f8f821e3a16dc2db0af114a61c88528a0bb1e443d3875ea0b715e43b687a70f35416632b84c90bb6199a82bc27305dd1a1e32a8686a0ab13241f690538ece1f743a2505183de0984120504f8ece41363ee87cc8e071e9c381504b836e17040dd5049808606dc2e090188d8b1e74362452d86de0e8a125c0430a5a092c0dc42b18066075c0c781a8854f0a9c2f982b0a08b033c0c440e781ce03943034f3384ea0c0a795d0451e560ebc7994f3da08e3cf41de8f32a08f0efc1dd8f36a08b0ec41dd8f28a08700c4098806ca08314c41e390308a6713f42998590a07f13ec27f8386a07b07640eb8224a07710341b983a09ff310347fc50398cbe07e42c8502d83ea40b2818c043206140de0e981cf1dc140d60718102a067038c0988102a06306ec01183a4a05f12542488606a05b170412b502b9e8a172c79c50298d2e3bfa813c4fd0cba190430346f98f961be2804c043201140660eb9018a04b04d40c350198086063c0dd500983760034036473f8f921cfa335c6bd0f9a19aa667c6530e361c8c35e86b90f9a1dbc26584cd0bb6159c3354c2183f208ac112830900fe032c04d49198cb6168430f867c922b0f4403647058e0a19ac3e686bd0e361eb417785730bd51c162b285690bd60bbc3d887c10e3d056e0ad8cce8deb1f7438d46b18fba1dd2217c6b70fbd10a62148065085d061620d83d707d9057620d84f082b7280c68281850d7a1ca43e6815b027605045f1865f0caa40940fc8309064e4064681415b9a0a280c0c286bd0eea1ca437a8c2117c6195448a891906220ccc27884ef02b605741b0835f0776048c05e81d1009e1b0c358870504ca16e40f7868d20260bca610cd051406061435e87cd184240246814c219a0a280c0c286bd0e5240941938655200e0cb480b87df0d6e1da426683d91841409613a8b7f06360cdc811c2c506bd408632f83270b4a19f20c2c7db0ece195431c868b0d0e0cb42b68185099a05045f1501f84ea0aba28ac4fb0a29407637687b90dad1cc632a85b707b61a1c2f084c88d771aec398501b98ba1dd2804c655201219a42cf8c20a0330c34333861706462dfa80bc655202b18e4345500d85e2177480650138fbe1c763e8871ca02309c4177500f883613b2806c2f30ad21992805c3cd0abd402618f8a02963319543b387690d7a1adc3e687df0cc6158c34341858cbe195434381850ada16e42668b19027607fc18550078cbe07e41815005895a193216dc7d10f310b6616d806705b1400e13d81baa003129c3188fff8c220b4c3264ffd8cae10e42644ffb8e5231763ee87da9237188434141858c7209ec48d868b0d0e0cb41a085a70b6e2ac458c8c5d03fe02a412e825903b206ea0c1c18300c206127fcc373075115661eb839107e9155e2ab806b0ab1) (q (ReplayFast.packedGroup 6 0x19a28d4c0610865469e13a82aaa34b08742c851a3825204428d0c6df0d7d467e0d3919d8b4614728cdc061098d46662b38662a32f1dcc38f5195886e114a8c9c2750c0d464630a84a10cce1f3c277518f8cc21aaa8c6c76f0fca1a2a8bfc62d22fd462e3ef86b70cc546262cd86130cc5461e0fc8f328407080410190a0a30b068411244d1887213428bfc60b16332c6426485670ada419c33144d18c2a134458c84c90fbe45fa8c1c4a709dd460662e84c922ff15b4343517d871e12028bdc541071e14da8bcd04d0cc945de3ac87d6a2eb0dbc1d050c5a266106c86251738cca45c686982f0a2df198c3e690ad099145b62de8641078a0f4c29b516b8b7a190429f853703ba15828b4c1110939459e79c8f3107e637fa8b2c1dd036d458e84284c8a2c30dfc393804ea2bf168430f867aa2bb1efc20b515b8efe1eea8accf3f1e6211fc73c515783fe09728aac76f0f5944e62d091388157021405551538d6e1ef28a8c60d0a8a192a8a7c1e90abd435625084d121a945363b9876aa297096412d81fd0375452624091478eba1daa8a2c1ff060544fe89f84cca287039c08151419e8a3cfc3238f0ca16f42dc3e8513fa09e1992268d0850d6e134289ec6e90d6544ee3128514a273187c28a5137810a02b289ac6b109dd1e2622987590f1144ce2cf86628ab3106c2ac51318c1644be2cf9101225b413c331512b8ea21db2894c4ad09d944960688180a23b121c2625101887643b61ec84c8a1d3106c7f850bb87b6132285bc45320b31d5c3b550558c1e12b4324501187b21332806c4a70c913ff60f3855e98431d3c3ae84808d5b1ab435947dd894619223e8c3d91ff90266013809888f3196423c457987ae15e23e5c65720a91f2632f8c208f83194c38247bf807e44923dcc4fb22391ede27c90e889a3194c26847b58ca640323d9c63b21751e9e32e90588ab316cc2ac45b189f216c23d2c65920211e7601c90ec848f010c12347958caa44023c5c657216d0bce32c82f28a0f13dc28340fb805203ea292c4f90a490676015819c833f00ac0cf437f805a0dfa1c0c02d0701025e01380968127009c0494095804e0252086c039021903fe01480fe813f00dc04f40a3806e028a052c037014906ce01d81b281fb00a407e4395807a0e521cbc03d072d0e4e01e83928d171954345452789f2149a3aac7d10ea91e0e3e887828d8f1f74363477f8fba1e2a3adc7dd0eb51c463ee8710800f1e74003473b8f3a1cea367c79d0d9d1d063ce87948db31e7436c47398f3a1d02399c7b90e711bb63dc86ec8dc31ee437047198e661c62387c7330e1d1d663bf87588e931dfc3a4479b8f4e1e6a3c2c7a70f491dce3e087be8e171f0438547578f821d5a39ec7c10f091c9e393873c8ecb1c9c3b247438e4e1d0a383c7730e0d1c063b987008dfb1dcc37e46af8f961aba39bc7cb0e6d1ab63e486ac8dff1f2437f45eb8f6e17aa3d6c7b50bd51b263d985ea8d8f1eb42f5404f8d92013a360c6c7009d1afe360804e8d671afc02740078d66001a35ac6b5000d1abe3578006a24f0df42ce861907de0244115819b0a150bbe32c82ee85ef196417b42f18cb20bc217ac65905e9198e32986628cd3194c33444cd8cae1332264c6570991132e32b84ca899f195c267450989ee1422285c4f70a150ffe02283fea23f00fc88f50eb808243aa85fc03f217d092e0ec824aa093075c824504b8086412a48dc65b1235424627d90908a5b0114296507f83f241fa832c5c720c93cce32f8f329ff301147fc503b808a40ea819c031206541060ee9040a06b00c481a41b7808606da0dcc043037106ee02181ba837f010c0df43a5808a0e921d4c04507510e8e02283a2874301141d043a7808a0e9a34fc65d0d3d06f602181bca007010c801430b8cbe0c2a33fc65b0cfd026e017809a833314040cc437989fe0de2083c031020d04160188104820700c408140af807e02ba29fc4fd0a7d044e0208112822b010408a41178082045a058c03f016102ae01f80aa815b00fc056411180820442084c0310211145e27d85168a3713ec28d453d89fa14f229dc4fd0a7514e627e85388a6f13f429b41a9806606a21c3c035070d0e1601a8384871700d41c54389806a0e221c6c03507190c0e32f8302860b197c18243078cbe0c1a184c65f0611146627d85188a3b13ec28e46838cb61a0a340c65b0d0119f632d867c8cf7196c33d508f8086423a81fc035207d1ab63568006a24b02ac0438e69811216426d2cda51c4a054c73444498c0e03cc89144478b16080c1008607088e112401251238b161624047907aa243008400c83e28b6316c429343ff87fe0dcc1d1511f811202b288ec5010b1606a411343fb87ae106c1fd511b9c2608e47b95119888211d288bc137031137ce09c82d69bd337cc6cc81531bd144560088013029119ae329866aa22713e42da863d2225431627a87cfa18a1f3a889c1b10a4d4446309859b0ccb194c332510f866e3ea2886c3db1ff9442e0a98d2a9ff73fec1af510983de433a333c6530ccd40460f79010a20f38e40a98dbca20b081c2c851039c7236f40a98eaea20310ec26547518f4e1d4238dcdb302a63a8a335c66b0e3543fe3ec86bb06b943f6138828ca1f7435c877c26f058a0af204cc04f21de026287cc6f50e5143de018803508ea127c27647678ece) (ReplayFast.packedGroup 6 0x454c324495192a225742c9895b12be10ec8e889670c62129c193891912c2153c32487bd210a43b44aa4951864e25444b345938b2625ac978c4e1126525462d28950a5df007c0db454b839e152a976cef71e3a0d64782477f8efe1f32969c7d50f0a1732963c3d707e925662a786488b2718e44b385ab0d0e1f7c35b92c712d21f843b986850d520c9c48c89610a9e16942d5862d12be47444ab8649095a2564310867d12aa4b4c2c98950a5af43643f3906a92af1e7c62e92ce92a31aa44a8866d12ad4af6324915b0a49258e13c80e7055d255e4af92bd12c2255c2a0851506f62554211859925ae1d1c4b1495792c6255c2cc895492af1e1497685cd0b5a255c2718932a5db257c2118954a57b257c8e8854f0b2a255421189630f0e1e1428485cd033615b495e496392be47444b152bd8e8e1e141f685d501224af24a8c95f23a21a0c48d928d0c3e25644a88961095a0b4c2a785950ca21f0c3c3850706fa2552975d06b0ade0bba226c70b0ee61ec4147844d0c994ba632592e78ee61e8a87ec2d321f94b962a785ce85db15cc17687ae8d931e6c36452e3a4d209bc8dd52e18f0e1db2968c26f0d8d47464af91d125a14b7e85d92dd8ede1f5c33452dba09e132a8e8d1d10b4225843068966a3a347444b352d9a1f20d728e8c61112a20ca44aa895d12ca108c2cc83d90c2225442ed860921da47443b652d787d60f644ae52d58b561664969c4230b994b464b4860b12cd258e3e1896312b6424631884a723d1258e32182cb0c66192c2a0854f0a9225844b185170b7a14e4848818f036d4b3e2d592bf8c5a1a1a8e8c7870e8e1e141f583ed06f602448e889610a9e18342ea92bf0a114b3695c87e2a03f09d480f82a902620412965c59723554b260d385a304494b1e2cb91ab258d499e93387e0a58f165c8ee8966a58b153c28487830c954b0e22084c4a583153c28347838f061ef2901c78724054afe0cd92bd84be08b295dc3190cd14ae63c285cea56f0cf456543178c2e0c5c332501ba0361a1a839d0730d0d4ad61898668a3b3168c8ec44478cbe111a959c6150cc5056e0ad8ce8a563039c37f40ed822a030607680eb0c0d01f603e80c101351b6e3a186da8e0f09ec10083088dff04bc08246f78b46145a360c12b03b60b72297c50d070d1236297848d074915463a186f084cb1b0438382648a9700ec015818b0a9606cc37f86f70d6615440ce46d186fe1c9c36852aba556157a957c0d308654ab603592ab80ce131290cc067243149f603c927d24a94aa609a8188874f0f1c1d352a7826e4a8c952c06503114a8e09b84c4a5431bd437cc72906bd152e015854b0a861be294fc13905bd4a76067826b2537019c0c452998192445a94bc463098d41de2cb9076a52b01ac1355293a0461df4948c597251f185c18e86648e5f1e14397528d8b4a188c3414465839a00ac01c811d0d89116622c84650c0d4a2e0778606a513036407e5287832606a2942c1d7036d03ee2878560800303ec0008092a507123c08a528181c6041293fc0db02a603f293ed275012d49ee2018497074149e603f809aa4ef022c0a452758d961b52939c0fb24660432938c463020949be03084c4a4db01f406080ac8d1319642ef879b0e421f8c34445df8bbe179c809d06b20260bba935c1df035141de83b8662a4630f7c918526984de0b1414652678ee6192a932c6190c3618345ac5263887610dc63d52618c62129c240525f8c52428423a525d8d8e1eea92dc2730f81178e2f182eea4b302dc77b525782620a7c170525580f20282929c0b91bed38ee014802d005638ea928c131055d493e034806b05bd491e0319246a49b018c03082e0a49704ac16f5249a2a6199a923c06105bd491603482dea4871dcc3f04fdd9fba3ed41ac8f90a48342ac356d01b09e106be0d786aca47f07e491c9020a47b04cc084523b83f20c1a91cc5f3061148de13e8308a46b413433340b1818602c2919c6df0dd548c62df8590a45f01fc0a4522d810a0522915c70b051d48a630e9227858a09bc912c0f9051d488e20d8c04a443073c362521f868a07fc84985f9061548763058666860b0c1418385f90b0e1a7a90dc6cf0dc54866030826aa42f07fc185520f8d8a483a90ac5b91621484e316868aa42304ec18451b5868a46d2907c763096548362cf8668a41717842b684c8a4132ea420d8b98a40f169433e52058c52181a901c19b0a1148062df8645073e14da8ffc3d30ac147f613787b0a3f715dc17b51f9862e1e928fbc6150ccd46de311867c8f4f46dc3d3867ca3eb18bc3d851f38ad219928f8c1f504b147be0fa8590a3db10e426551eb834e0aba5a6cb4108362d32223c275088e3cca811c31d204547a6165864ca3cf0bf430351e5863e3c6a8f1c663209a1a2a667c3190282333a8f0c4470611477e2b884c8a3bb182c33151db824e04428ecc1a70a2d475e31e81b12226435e86b82bca3ab09d418251d38a8214e28e8c1a70a39473e19091cd8c2e199a8e5c7730c99472636387cca38f120c159864ca38b182c89951c3a09e44028e0c58f045146fe13982f0999f333c17851bd825a045a8ddc70f0bd546e60ed81bc8f4f15ec2c087a6a36f17b42f9869f0b0e0c0a8dac5c503fe1e9a840c6950d22420481c51b380ca061a8d8c44108e546be82784cca35b04d416f51ab863e))) (q (q (ReplayFast.packedGroup 6 0xe943dc822b045200cc0f080d30ec61fa40364d5189fa13fc6a8924f074535462d286c10b1613f42808d51207a06ea6a8c6c11aaa35426acd2e70b9d355630185ef1a6a350c68c890102b2343c10882af05b135462098d531aaa3cf469f8d431a3234f46988d2f1a22048c01480bf0b9600ec6a84d559aaa35840e28d589aab074c0e48d549aa70f146a950e780d2439a6afcd7f0b96357a480c4fb09fa2402873c06b05c1144e02c8512a0b304bc0844c93991a150c64944b1821a43cc258503181c6041a480c901206227e62a4854f13f12e0e5c08b7d0a862e0a6c6c50516f9126e093849a921b13ec27e890d0a26062403480670aba0b2c6b6474189f614043a04ce18a8a15246704d718032026a6b4c09b0032040a3f4c12b0bea180427e84ff093a100c1d146c18fd20ca427d84fd0b4a4164360890d0a26445c0c4806900ce15746b486751ae135a66c78d890c8e35a26b8cd971b1a191c6b85059a0b23512863c3d30ab9416633a8d40a06313ec27e8e23940615144fd4e1f89fa14040dd4e1989f613f42ab4e158d2e1aa2709c2f50aee133a701c1e3044d115682c84549bdb34e42288d3e9acb10ec2654d5b89f613fc22f83889aa713f427f84870749354611c82649a9318f419a9113036243ea694c47509a91fde3fb87f900d91fd63f987f500d934861e483868fd31fa433a832909fa14042d28d450d8224342898d710312019c0948d2903760ae46ad4d1582ea052a4bec2c516d51fa62f785a50652180427d84fd0a0213fc2ab8d410d82243428987e9031201a4033812f035211cc1c4897d17022df48638b8292fb13f427d855712fa240468a8d509a2f13f427d8557192a32345ac8c930a8625f268acd2109f603e4144887b191925f66a98d23051235b2486c05900b60622480c4fb09fa23a64fe8a090a86281246dc1310211234e27d84fd12fe25f42a1897a91030f243dc487b9a9214146b247e98a26445a360c6c1026a01640c447b9819a10ca3b1c13900da07940f082268e8307840d4473b8c36141414646c18a264aa22aac1e905ad14d627d84fd00d2019c2ad451380c6033c06487b88987018c0c4448f88c648f2237c3db09990e66069843082c7187c34140eb8b5618b4835404b8c4e4762023c039008e37c2024c57b0b020962023cd151a2e00ec703803d1c32123c29a80eb0182011c2898e1e808f11bc28181630076381c3608e0f1a2a345c01e8e19091e14d407580c10a62388c28f804b0092191c2aa87410ec6011c1cc811488df058c01d8e070d82383c68a8d17007a3864247853501d603042988e230562380c2378e1f0c8e22049808289020637b2237c03b1c0e345468b803d1c32123c29a80eb0182144a075c03d1c3200ec703848f0a62388c29a816301d6345c68a85f30c4a1b041588e0f1c0611bc70f845908d238543f48dec8927168c28a448f8076381c01e8e191a2e345424781bb003e065c261849320620452261c03d1c3200ec703848f0376007c2898e1f2032380c0b180eb0c4a1b04707846f1c460f1c2ae446f8c4a130c3238e15110211bc1448dec8a2704b4941448f8076381c80c8e03007a386403580670a26387c24783a500420452289c03b1c0e076c70781dd1c46019c0b1864711020a246f6849b81c2040a0b1c03d1c32125c1cc816301d618a401d8e07007a386468b8d1509350e660948dfe808f03ac225803d1c32011c025847b091e12cc70f416382c600f470c83c5078201a4075862908ea1104222811482c701a40758629007a386468b8d1501c2058c70782950731058e075803d1c320f14035806900ca18a40b144c38c8e141448640eb807a386424b80ea854b1cec3b140eb8076381c01e8e192082388c2618e1f01d601a403583c1022a38540708ded08a2236c32382df1c1d03ae2618e1f007a386401d8e072082388c07581150256383c32388db11d2128448040eb81d600840708ded0a26189c1c48e1508a2236c46986470a0a383c1528e028a2703ac01d8e070d82383c32388db110211441448e151c06144c1c444c3807a386409683c509851fa6144850510f503ae01d8e07007a386468b8d1501d604b424783c50937045401080c10a6a0e920b1c03b1c0e00f470c8d171a2a058c0dd801f032e0e66249811482c7387c01d8e07007a38640208d171a2a14c429a8e230182191c08a87e9073201b2075cdff0252387c01d8e07007a38640208d171a2a03ac29885351c46030408a81110732058c709849b235a383c1ac86471c161fa487340eb8076381c01e8e191a2e34549828021003e03ac0dd849300d60e92982c1290076381c01e8e191a2e345408a81110926058c0cb8e130376126e0ec81db1c160d6470744938926126c303503180d2019c818530381c2049c08a5301824e04ac6f682891c1d14f60ec81e70a79498621d9260a5ff09ec1008302a5fb04bc08151658a7e459429b52fb8a3a078c28a4ae18846107c57052c18c1a4b0280dc4ad0c5a406c27752f9819e445a97bc43b099d472e19b90170596472c3f045938b26259297ac17509d5481627e864522df11049025129a2f21a1a58cc43b12a125ae21d863716311ece27c87b292a3198c82790ba8d631ac48944593a3a225742c9895b087625444b4859712d645ba979c6b7252125ae4ae83d912a9258631884a70cc6) (ReplayFast.packedGroup 6 0x14ac20283a2a69709dc012534983ce1582942c18f25094d1e063842aa68b167c1ec83eaa327197c8c953438b8a0d2434f5341863a0b4c888915322a14cfe13b827907bd4cf61eb83eaa67741d42e8526f84c2173a12dc06524dd094e12d858704a54ce653484e118714cde2718ba482c716840b153358fce42aa1c4c4ff09f60e22999c60b2251023e0fd808e8f6f0e442a287b6a513046c9445331a05e45d2997c105240a040a945c497022549c61d09271074903c6078928a8987019c261420b84161642996c02d076a1b12995c07924893386670815aa4f70f0c93d532982ca0602993c41302d249b2992c743009d4c8e066809a8aab0a142258384845b04e42aa422384461604116532187a6131a92fc0190026002c00f925ea63f0a0407f531d826e476298dc53103754c4e0a99312a6330f4c2625317892606a298ac36f07820e1225fc3cb097d025605e83e901294c4e0398094a6230ebc1c9530f83d201b2986c1370186061a985c071016a0282427c851109e01b2984c3cf09894c1e0718d8ca60b002c009806ca603064c13f529b80120044036529781ce0412000c6cb000143ae06090eaa51b0dc41c3528383ea4862149c293035149c62df8538a4d702040418590a4a308fc04f524587e60282910c239013d0a16014828482e300a409183bb050902ae0b880aa812f01c41f48096a3b300bc064806ca26f0f3c219511f861e0cc43d250fb869206da870c60b0cc9425e31c8337058a4384835507b86524a3279ec47f021903ee1e680fa9c3f00ac08f8039077e48826f6c40f223d363609992709adb04dc8d992a29aa3104c89b4245810e09140574d4b8782104c8ba491581a6245269cc2490372006c0574d29805a0edc3624d2380f2027a68fc17b0f7d3476311861f0351346e112822b0196026a68bc08520f52e062c58b80984700fc028825d04d52e0e1978a4e970308ac43d822895cf172c69e49a78a92322a469c3cf255d1b063c2876c850b1b1437180fc82db00cc017822a826301cc049409989f613f404c8d51212e04c42d285ef0d8205b43418d510b16180c04c8287055621ec11580cb222e0a146a1487b89f61404935428782664a5a04cc4ff09f616942f786c10d0605b412381310b16180c280806500d201ac04c8229044a026c0d4801924e20aaa04cc3cf078a0f4c1d5806900ca144c6998d351a72350c69e8d3b03aa00f41428211134e343c23180bd07d20a1c0828d2501c60474695815701310a1669a8d330b16180c2f7822b055234b493c848f050a34ac68c815511a5144e03492a4848f0f2c1c3416d826216942f786c10d0613ec27e850109fe05b4289838700d621ec123838b09fe13ec1c383c1079a01ac03480650c0613f428085ef08d606241558d331a7e350c6978d3b0352308c3238523170121ee27f84fb02da0e1c0348065026221ec0c48d3290f7169436085ef0d0604c40b685130b16180c27d850115ce08ac43d81df055606a243dc4fb09fe11ac1c4806510f52b9e36085a50bde1a0c098816d0a26032c81f887b80d2062469a83551a6d144e2c5860309f6140427f85ef044a358481f82ab00d606a2143c12701c204120b6c1310b4a17bc360867d050e18042f784750b161aa40b6887b21f608a20b6cd331a6a34a427e84fb0aae350c69c8d331a7e191c6c689011a6a18042f78475006214040ef82110352343c08081571a56387c0b6826b01a62b9a0b6c5830b16144c020907b010a09740b683450295144e6978d3305723492143c1310b4a17bc360867d1aa221ec69f8d390c0617bc14382a9055606941088513019e243609781888a2713f427d85570a0234cc69a8d431a1e24040ab8d2b01c604140938d25057206ec697428789f61404289887b1a6634d414382851a3234b479e81a890f7160c2c5929d03061aa413383491c3e05a412e4513921a21ec289929a90f7243482c84fb0a0206a443d490d89fa13ec2ab8d331706350a43dc4fd09f6155c43d8b831a86348c228890d1a2d2e0e27d84fd0c8e2e0a43dc4fb1a3a35b4228887b16ad2436323890c9847308c68f82851a35308e14382891a952b9e28084fd037234cc69f8d391a8634f469786471b1a084468783e9184606c45734d8d9a6a34cc30184fb0bde34b415482851b19354609885a50d82162c1148ded1aa243ee097903d8192062279ec067034a04226f6c5a50b161b0411281310bde180c27d8501055606a40318067031235466998d351a530d6c6984131826213f427d81e9248a15723b1c2d924a20b7a098c5a50d82162c3b1813080031b7c00049a789f613f469a8d431a1e346469e8d3902b20fa44d589a70a8a26923b1c1350312033c064822882631694360858b0ec634a411281e51aa204c416f4d6188d60e2a6a8c60309f613fc2f782af21ce0b8409c812b070e18042f784750bea127430182af1a6a346469d8d2d1a4a37b469f847f05162d4a694c5a50bde1b0434186010e820a8c6a88d6111021ee41e78d289aa31d0415186c11aa208446b0cd351a8634646878159120135460f087630b4a17bc360867d09fa14040dd84fd1a6a350c69e8d3b1a5e34c429185cb02b61a5c1ab8d368fd30044028809a8ec71694360858b0ec635443f482251aab0a8c3a047e98b4a1b043b18d510262079416f4763808a162c27e84ff0786)) (q (ReplayFast.packedGroup 6 0x505e2c78226a82b0b2c197835ea4b718cc92d54118c665042a09c3d907d95046137844ca42f09d490b45278b5215243178526833307f40cc540f8b461462a06c5972565502e1ac8f20a8131524317864a95af2b34567920115ad47b685687d0a0b31f3485691ec9c9b4ee416c8e4d20b23c22a03c0e7020d0bce0a082f28adb15b426742f3866207bc17953f385a64fcaa02c32f237d1d6622987590f59500e27c85b30f3550060a093f10e4a0bca3eec60f0fb94ffe842871d27fb133c9fdc57705e54ef630793bca7f316b49f54e139c261c229fbc08907c54fd69f890ad0e114fce1389224a4b30df492c53f182824f22709d0ad0dea384a6f1cfed07d2378a3eec6310fb94fbe078814ea7db16542a785cca7d710742e653e99f36236c72b53a9a37e4fac38f84cf0ae21ec268dcec1206239321c2c1a7070a007468d539182822a6a9c4d04904494b8e29c93a90a7d4b661879388a1a306ac868835c81ef1c7c07b90ce9ab316542a78d5926fd474e38187850482173c0d591d2a1fb07bc13092d905dd17ae2a0804a8a9709dc9c842ed8b7a190429c4263865e0c3c9f4835d04c64db4138860f0a9503de197830f27d20d7413190fd0c664db413886590c1e15cc17685eb25c61c4c3de870f01ed43f69b6830f04e2183c19793e9237e0d7438f82630a971c2c38a877321fa03de14780f70a954fae32c876b0ee21ec486c857305ed4fa6319830f04e20b4c32c872d0e56113438e8573219d1136307844c8a9718cc9b8854b21dd4f9e18889e8a72307dc9c853e58afe163c11553c389f6168c8cf93c307094f8e95091bea7c300cc01782228f07183c1be93950f0649629efc5bd0a714f760d58538a7b71dcc9b84385a33e012c1e68384a5cb165497251eb8c4e47aa9ecc3d5099d47f631991fca7af068411553d582b23c5a1b8c37107c54f4e55c8261144d4f460d590eea79f0c6c51a53cd83f209d41918308a79715246a451878646461a8adc3db099d1da62d687689d6f06c48ad4e4385960b145c34cfd99fa15146814dc39c863adc0a98dc2a42f0d1490b53c988724f1a962c59525894f1e1ec84cea6c349ac04d46d38da64d829e2cd1b00fe08aa9e1c3710b214b8630c85950a9e10e41be83d90a0e4b8426753c18b5e173a9dfc34327493a7e74f81571b5d4ef631884a30c994eee2a0819b0a2d4ee616582c5171145762c3858b0b1e4572089c12d02253be678383591df135ae6b58d670d8d4ede07881489f573ecc72684511f554ed6114807d04a54bee114807d23e10f1e1e38514a17f095485f825ca1c7010c8714515a5f6157c28a53b3866a289a8adc62f0b521524293915b0c954ec63de865708721eba7fec5a3041e145c28e83cd1ff94ebe16f82aca75b07fc1a1830aa75741e421d91630fbd465e3069395232e46fa901c54f0c1a165496680eb04be1f8c9018224a7530f1c2b053a7857a09043818716a30b07dc8c24bb9865e0cdc5dc53a583fe3cca9d1c26125994e860708112a73f184c9ce92e727294e762a7926ea73718e462e86f520d64e662b790cea72f166c3098508a72b153c9b8526f8b5e49ba9b8c63326e14e4e019805d0062016c16f82a68ec71d8c1545391834206629c7d37d0e0d4e362a7938ba4ce03aa966c5ab0b2a03ac2a792cca7130b141978f96a70f0b1419a8f96a1a70c4c0f7911121a6433a9c2c3130cca1f3437a83330c72433c2b79178a7070f1c1d053818b6a150c937537f8c36153c9ba537d8036007c0a4513f87b244fa9bdc6550b7207bc19f879b0e421db417b85e9099d4ba697485cea6ef006c0fb8d1aa19316940fc90c8a3f30d049ba924301d545e68bc906a862f0c5c86991f8934f153c4d35375858e18cc32552d786224b5a918c4fd2461478632f91e0a317165c8c553338b2e4dd2998c3c12661308e02a8c22a39718b48e54b83866e2e0a2bcc5990af11f2e1ec87ca854b0ec415251958c2a4652937c59724dd4cae3169332a44301e4910527d82d6060a8edc0b524f915d607091da85db15d417652ab87a64aaa2efc56b0bbd42de21c90b6a63716f49bb525f81724caa922c0b924893cf608f8f3c812f02e404b4d39818a34e28a8c62f22a114be1e8852e880b0f1c20241018202497a149c1e1052503ee0f180faa583077498d52598b2a4b025c0c57d170135460b98d508f6716cc3d9448d87a6123291fc327247d494e05c92588c6b02fc92945b18c6a16c23cec11b0f39254e2c98952a6f304bc9404245818a0912023c037008d356e1e58d5aa33f189c8cf5175878245d21ffc3c307fd41260c790488a5b0f0429653778c8245929b6c30f04c24db287fc31d04c243fc948518ba31642aa9a5c27926954dd68bc90aa9807320c2cc8c02a6e71aa481053718596192a87ec61121f94dbe34286a8a6db0cc496c911ea6d743643ec8666a6d3050426651b7865246da9b3c56709994b5e199814125ae0bca9b2c5630ad2404a0a6c1e5029914ee2e0853a854b047c1b4847f07020a9425953638f5e1c4c15e5361877602fc359451b8c4a146a9afc01f02294d7601c811f0d8539a606280af048a39a2051c00301454d6e2e38416a6b3079490c82dea6af0494361535581a206229a9c0cd24f14d468b58556922b034488b408d83ce2452045c08d011616429a7c0d108654d3604683e2880b) (ReplayFast.packedGroup 6 0x40947a1468982ce183c663859f0cc61f4c3b993710a82012ca17416782ce307c225844d167e0b4c68d84d511b6268a226c32301ed059e60f80f70896059c59f82d3089a346c8da891915ca30546ac8c18889b2cfc2698c1d063a50b20b3cc1f01ee461c1a38a5881ef059c5e480f7089a16ac5ec444d972618b484187d082cf03dc3168333089a2c343848167061a1b245b384390d1251d2364c16706522c32344c14128024ffc173c56f28ed059e07b8b0d0e121134199862d0c1e059c21c83d90e1e24642d2867d0c462dc427b859d05ce2b240fa920316e90b9e32a81ef0b724dec34482e70d911c3e9b780f682cf11340b38b668e13113459f8329089a2cfc0b3c62326de481a07bc16701ee33245ef8709065251c2384cc1f08961aa448c8ce706fa169433e862316f60b4c1879362871b307c22581631f36339c873837d071a3f0a07bcd1b01ee2f2432b843919ca2cbc16982d91ade1c2207bcce50e1e03dc7094ce599ca0ca40b34e13967e384c4d14ce582ce346c48c8ce50c464ea45e493b117b14ea631193a8a78747f45b853a99a36112c26a945f1fa14d8e7cf8fc521ce0e32672c1670eab346c22584d50cfd059e3078167061a1d5460f8cc917be33e433387cd215a4fc44fb475586560c343078b0d17ba2f243aa86670f9a42b4a2c4b0da82a331c9d4945482cf112c269816717be1a9467c83131fa1059e22584d302ce0b641658f9b03d351bc597831d17b9059e22584d32916346ca488fdf19ca0d2c1658fb926b23e4c7a191ad02ce07a40ed8e211fee012c5868f7699cb197422585c503ea4f0c1a494310626331c9b18ce4a9230d5c1aa8f931e863ee4a47c1e523592c3611c8b0ca91b0c7c1888bdca8ab27d44c8945513c1522e22584d30d563f42a44c0c92551521e345842f22195216a2f8b2ea9070c6c4fb54819f5219d47d2545da8ba2de418d89f4a8ff112ca3ec4d71f7151ee18694798d5219f28b1d1630f614d969b29384a8ab183ca2a518da31a1e52586cb110a9e2c32a3bc7df20d551d64c8844d12f115ce18f8666889b0ccc316865505a609c41878573089a177e38f87e125d515ce2b985dea8e70ce4569547196f6384c4fb546f86260c3c5bc52358b720ce418f923520d551b67e78fc508a23962a35c3cb098d2c561988b14a15f19742e290aea8d30cac7cf54678c3e14723aacbdd177610dc3aa507784c241daa32c0652529518e16988db81f23ee446d8e64a8c30c8c7e85415862651843ec86bb282951863078666a8bf0c3c18889788efb1df41af545385b20b2c7dc47558cc2183c5dd84a30eaa514aa2ec31f063a25e2a2dc1f90615516627084dd221a29a2a2bc1ef26d6433aa2ac43924b54ce699c8a6909ba2a1a99cc4e326714d8e27b84390cae183c31982cb24ba0cbc13984a30d8e4d8c65887bb0356190c9b891510a8214e4676545397ba199c8a991e88eab183c8f487bd0eaa1adc229837b233e514c189925d09ee3392a29cbdd23122f528ccc439210a1adc9e484cf233230729f9c94109c22742709c311028210e430782711c264fca9d4c60f08724ea2a28c2cb065e1f1c8f4544f8d2e05f2a26c7c50d72460a3e3c7c70d760d7aa25c439095a183c8f4925d0f7a458e2b89162a89312b43079447a3d24fd63e286b909dd4fbe2718936a74b0c949d253a98622050432c8633065e09cc9d453bd81164fba6d4c1591b514ede1bd919ea5c3491c954522781164eda8ddc347230d3ece19691869a37112c26a94471a3612b422582d905963ecc7849117026e01942634d1b889613548dd870f01ee268c59f814105a603e416c8d1a8e1f183c4f08b6706220b4c9f9870f0f8e4ef465084e1152103de30780f716ea27c418d93f527e503de21c80f7062205049f892258ee24364a0240f7859603dc4bc51bb889613549128cc313e2195c21c8b7506360b4c30782d91ace18cc13791bb244d489622584d50d5648944d18b3f17260b4c9705225a44a1aaa9f4c327200d489622584d5059648944f08b6717924b8607c831b064e4fa2912c2cb05b2195c21c8d6725c21c263078b2f13224b44137831b0e124892970c5a505960b6419381f90d0651242f9921125c151260b18f9b16e20c6c4f6544788961354a22d07b0d5550fea1f91e88d63107c358910ca29b45348865443826e061aa20d2e727814ec63078b2f17aa4dfc13784f70c664ec2a1fd2d10f7545161a29144a5a318cc968525d8cb209cc319925d23d150f62de8536a3df169404c91eea78309849e0543b8ace13227e4cfc90cea3fb2a1cc7850ef550de2d0851ca4b30984a1b4789895a183c92c854f0f121e1c2f087c30c91098e169936c81ef0c3c13180f6a86f16bc2e85435806a00cc28e53a5868a4e923c4c60f06fa1e2492c54338c661932a18ca3914921e0c52251e98c6647a284fc2610b5e427a6acc2610b5e3562a17ccbf0f06330a788cdb31e260fa47884e4d81f23932a16c2d91f3547d627c91f4a4b70c4c197925aa8571504a1547058626194c19782730c7e1c122f3c6f50bcd1f0613986150f8150ae0258a008bcf15cc2f382ee8f8310dc3e0542984be089aa13c335161550960a98db8a84707fc1a18306a84309d49d6541f87ae1e6aa0ec5bb0f35489616292248f8318fc3e0541b8dea42b421c814127f9506602180450a7d)))) (q (q (ReplayFast.packedGroup 6 0x1ef48f9c71d0d6e47cc867508389f6420a9d1c3392745488605b9220a937185489951ef8cb647ba864c32721910a4e0c98292a103197c84054998b4a246aa4bc59d28954d8e1399363221152560448370a9170f3c215543d8c8250f28bec64122fa50f2a3cd0850f1550d62d09434a8a3153c80a544b86fa50baa18c0610855466e032919aa85f106c99e53ed8b2a49ce2a7895925ce40562d6841f0b99362e2d485cc92e70dec2a091388f5f2ad42a48ab88ed3036493942ef83de0bba27ac5990ed1059e0b380f712e651dc3e286b90f5e0c4425689b313ca107c27a4ca58b5a107c9f641678fce512c0b347af8c1e112c31982730cb2405407b86ab095a51dca2589730f7a0c4ca1784dd097a362c3d78437194950be07b8973202a1f9c82b5171862645c4333505786220c4c509501585961f9c07b84ad289625cc186830f202a415a9b7d45f1309415e225905709ba12f47da82d90c46481a82bd45f16dd405635480f7289625cc18884e3128125ce256860f28a11f9e80a87e7285e16944b9860926de19f24b9c7e10ee625cca3b80f692e7415c3ef871d0fc21dcc19e93710a8225cc0259431273627249ca89caa86331cc9ca8c76a36f16949b791b692e70b2c82b8973285e0b649b78f9e92e70c441878972a7ff1aa448c53e798e2129c63450578fce1694a178685199b1884a3c47e78fce0c4ca1847e78fc20cf43ef871d199a1f9c9cd89ff0c1a415a9cdc3110e01415e3b989ff272a282a3f3cccd0fc20b2ca4587df210a1dcca17804b0fce150418893710bb643b44d64ccda736183466682cb291650bc9f387e78fce1aec3ef871d067a415c9ff835ca7371f84a45877326e21504025939aa92711f4258539b8fc21dcc19e82cb0fce1aeca49939514160c449cd549393fe0c441af549183ee06daa45d42f0d0a0b64165948b0d463e7aa45c311061e260aa41c36f070d47ee38e908523f551fe3128492a8ef183c25691e8a00b18cc64782cb0c1e40122f2c5e521d951d620f85d0a8e3108c2cc85d0984f107c61352c788364b1a258c11f096147ee8fd84cea83f167ca0f546f8356094a9bac61126e9518e0d093768ad709cc32c84390ad5256630689588bbf1dcc2ef4bf9883e108c5fc4b3988462ce29efc65b27bd4bee0fa92faa8c30dec23b545f8b4a46da37ec5c70df951661658fa8833b171c8f8418b83160672a2ac4a709d9514e16582be8adb43643f387230ede10ec2b6906aa86318cca1851a1a34203faa18c60b28391ece2a487b28e0305048df46fd8152095a0d9c5c704ad067638086fd036645440ce542f861a4e6e19e82cb27361be2a16c4ad01ed50761399365867a4d92a0ac1f504ad504632285c10a71081610282130b2150060ab8dbc8eb313dc1be8758a7ff07ac9f8c25f25914f7e2e391eea7bb1bd43d253c382822a429d8c66b05dd4ea62a081ab27bd4cce2d59332a45b16f432093dca08705cc916501f8b2e198a0f2c1e520850abe13a82af01c6407a8e4c4f7239246229d0c7d3239d4dee020803f02f948ae91587d2a64b131c24e5311a64a4c429b1c1b10e3e1c5415e52eb8a9218cc82f87730a4e0ad4325517b87ae17348bd83f4a3bf1f4c3e687b1215a477a08ac12b022948461e8842aa31716ac8c551e183de1e5a2b5d015224e1f842b587b0a36b16e43cac795085e41e2223c623064a111a8ccc5ab20f1458e045814ea24f195c34387e122c61f7a841c4fd0aae365a809c33f0b7207bc8094fc38b1e09627d9c09d04b91e5e2dd83d70f2d39361ed941c9c271a7c2e184e69b23161c1144d7398ba1bd497545b18a8a16c23eec7dd0ed53566896910c99bf153c66f4d398d56437a3eec631094610dc3ae8773090245ec3ee4ce58b2a1e6a59fc1d91a7102b606180ac91b7236c59f4c1d8326181a5b8c6751f312c367e78fd30c8e3e7a46dcb75083a2d2a3aac6430c0d1c2601a80311f551b2614b86068d131b6404f4127824e4e821c6c6a9247d03de0b38685089603dc26a86a928a503de1c681670d0a03dc225844d864a188c3aa438d82ce1a1407b844b09a61a941c6832328a50e36226838d0896134c0b386850d4a364431680f70c1e1a240fc86c922662de416982d91f711a26226838d0896134c0b386850d4a364431680f70c1e07e48c393cd0d920cb409d913323321f7c8358aa30b724efc589444d8896134c0b386850d4a03dc663844d28c22d9c16988db13c1113618f89e0871b059c34286a50896134c07b8c1d071a3f441918b3f28c6268a1c6c31f1345059e07b844b071a11340b3832509aa27dc7268b7a82cf059c2268cc90cae0e3418680f70c1e112c26986a519f2364489987d306462dec1699410889b0e3407b844b089a0c9468d84d528a511361c6844d05b20b2c68d947e871b1c245868689089613545bd82d329060e32586c7090d12059c07b860f1a36246416c82cb1ade35cca17843907b207e42d2923f02764f243b6876b0f0e1d1c89393c28e131a2422586230e121d5626a867e8e1f19148f0467f8d5219fa384c6890c461d52344c44b09a61a2438482d90596346c7dc47098d4a33e45bd831d1fa11b2621c86570fa61f343d890ad04da48449e4468981ee3ecc0b380f70c1e1a243648cf90b3e198c3e693cd215a04ec9e446c981ee112c26982cb1a363f7c7dc8347248e) (q (ReplayFast.packedGroup 6 0xa8431491bb14f92be622985650c1216542a78af9278232469ed87a2962f153c304907695f3322c15086230c522c5c57c4c8b88a615942a78c92962f0d148c342a1854218a458b89cf0c46327c64584530aca182418f8c9122213266318900c98b716b462d4c958cb24782150c2a1162e188c56085652312114c3198c8b0c12114c3e98773285a1922150c4530aca0a846458c938c124624648d3db0fa50a8658b84530c4632542b28623162e342c2ca8c8b19221e8c9e082a11645324664584530c124f6a150c62308a618a49df86a305420b2ca3e4c8b88a615942a78b17192630a42a28d050c5232642a08c8b197648046488c64992f29fc8a99476992b059c5f94c93962e188c22985650a9e342a648c4530aca166c8c487d50e8e512c07b45b18faa1f4c3c887730b620ad48a84c8b8946322a647c313066645e2645c37d293645dc8ca4c6d8a8a4af2633c59b0a9e462462fc5ab0c5a1f543e987cd0f0a1dcc62e85cf0c960d640754c5b8a9e4faa61ac31f138d2c5e2298c350aca166c3168609162d30de2a78c92986b114c3048c35285a472a61ac4530c4e188c3148609226a325c1658c92985742b48c04be1a21a2ed6217921a962f0cdc8f141af8b6e16e456641ad835a06ba583c62d259e490c4ac4af7866e405a57ac313132d29fe2cd92b28fa3052c93c81f90451178e19e8ada8adf42ac345856f0bc513460f78e4c88a7134466987d108a6182453f4ab38a862aca3e8c4d10c463362268c4530c521f4457a84d119292bd622987d10aca2bb63e0918889a318e426847d18aca188c3148c9b1a0e33d4615859506fa0f643e8842320a515ae31c856a94ff0cdc8c547c18f9a317485244538f822bd42298a710c5229fc57684dd15422a3486a8a9695eb114c54b84530c5229fc57685650b3618246ac4aed88a6188c55e47c1957e114e22986231a1a1f045908aed17e20c4c2b291110f9a0cbc5088629193a506c66d4aed8c4634343148c9d0aca17cc9df93ad061a336c09d905922211f062298d090c4634342b285950c52327467b92b30faa1e1492c84231859114e2b286230c5218242f686ab26861f04271845318c23254683895188721d5e2cd895088a7138c2b286230c5218242ca8453190a33d46ac8c5288a715942ca85ed2686188c31484e309c212f42298c9b163e319c20f909f2219114e27084e30aca16542f693430c5218248c487d50fa61f343c28757215a2bd421c910d15da31049c093c10942317c2a084530b7a14e428292851eb12bd657b8c37083e49623e0ccd919a633142cd91890faa1e14583925909c6107c62447ad873645922b2c6270aca323c3d6831f13f91eb63d686270aca323c31185ed15ea1f043ea878519c61aac67d90930b2e2c5c92c841f18b6138c5554af58c4e159464786091a020cdc9998cfa8f5b159464786270c122f8418987ad1a0229ee31c941c8f5b189c2b28c8f17c218a43d68c8c8f83323c30486668f5b0c4c19787c1196a13845554565991e189c31486090bda33fc2b28af50c660b2c19a87ad192229ec5da827323e60c4c9b187130f7a322c15e93a926e129ee3148cff0c4e1eb46489187068e29ea3d6c62919fe189c2b28af5191e18cc3049235139115ce82785728acb18a43138cff18e6189c67f862914f618cc67f8c8f0ca6189c3148609261e32442708c6d09c610ec63f8c35094e42ec4a8876b0ede15943ae8773238e1eb2987c7e7176a0c8c9df4cff99fe03da971c7d30cc5401631186aa99ff12b43049446834b4a140d292e28eff4f24827949a8a4f165c293877f0cc5323e313862319fe18a464780f7191e12b49fa9004a4cf0cdca2c521b8b6e1a1a649c62d24ce4b3a4d3c9a7192544d664b8c9b0a9e323a896c26109e92f962cf85e10bae44b48764bd78eee1dd48428c5d21da17843454bcba4364a225cbc3d1261d291e5238b9717ad2efe1ec93aa974f0b4c308864a972f2e9c5df8be5094e2e5c5e59135220152be2538ffe97cf1dd42774be3883e165c27687cf0cc52e9e5eb84e1174e2f9a22ad10d01f210e422a4ba7974e2f8c5f28b970c5a1a1ca53c7e50d7205725d3c4df174d2f8e5f185ab09c22f9aa3dc4cd085e405aa34c071013d05361e58035007e03140a644519f2239142288f86a7771844385877324d24eec9ba5449864e52628d0c12f2069036e09180db2341455637180fe8efb1df48884fb78cea3eda379d44901ed050e32b910108764552003c0070de6050aa15c43b21754dbe3bd84eca543066c2a090688f8f0b8c16587c70fce415c35292a1065e50ac1af872b0e3a1adc867939b0ad24aec66e52a185b251a23e3c7e7294e1f1c308936f28f60b2c19786a928be4a845b7536f8d524dbaa3dc5a528f552a67868cd19e0219d478447c7a95e52cca5482cb065e1f9c354945f18260b6466b8cc908461f1c7d891e926e2502421484a70a8233449008ca6a9671f9ca5882d913ee0b2c19782e30d5228347d489af069a108c7d8842908024f7aa58c6a928bd52be2d294a728f71884a3d54ad8c1652ae165832f23e61cac1af542b8fce2834509860b23e61ef49b89395285552a6165832f25434a849cd54a785960cbc3f38167139e0c441af872b0e3a4e6c63e54a581b20a12a51c54126e947ce18991f2a9430f643cd549f88761c12a4ec60b23d2) (ReplayFast.packedGroup 6 0x4c2267ecd7919f702643554cf780fa105a67ac169030533be097935480ff140427f802f00fd33ae0ec8ce58492423a126c58b0afa089a0bfc0d102fd02ae12680aa99c700ec0e486be99b3180c2f7820f055621ea669c5450a860bda662c5cf20ea2a822a9c553110932de9c8894e996b1f1c4cd4caf89f613fc690462f8c5e4d0264fc1dd037132768858d18992f119c64b417f825205fa2adc4fb09fa01942ad4c9787960e22649c5cb1ac5322e6af8d8e95cf350c5738d30990b03a468b455b80c6156a637d19b291531b65088b8901f23272630c5972115317e07b862687730ee489e445580160024006800f11ae0bdc58d88f3101e21f4a16845498a750b43264c259e4219d47874c1ba4561992451c43b22fd222e2cf860b0a924b4c8994889a10a1adc87685db226518a6314888b00a6015c26284df104518a6314888f093e226c4518c1b113e182c86288889837015c1f8888f00a2004c008915f050e222421587e90ffa053c20d8bf39bc23b640a98e629147014c02b84c50d52138441148938b6e4afa314cbf31146127c447889317b6291c44b862911352fce449849f113618348e54be980a6015c2624bdb8b7a1904a0c4bb78c16165c2d5862d176e2f6c1aa835725d12f6e5db860b0b2e16ac31680eb27161f8c1ad92b8976f165c3058c5f21c10ace13082b324b12ebe1908aa0833f44045e6919917a5001607f8005033d2dde31c833721dd2dc62d181a326ed2c6e45f88bd00492ade5b88fae94ff19d43554a098b4a1a0a3accfbf1bb6056472e46198c321d6217bccd3141229fc68486a915ee1f7c84286b705ee341c55b813b028248fc5f44ab7899a0f646124a7f8c4e2adc2718a7f18c242b43ba815d18491d0e0d58fb2872b493495440a3809e1b0c3a186d701460e522b6c5a5064e07e491c868285ef0c7c334859f18490b9e21d856d23f60b9c17b4a7f89c2138c6698cb7285631824f9c43b22b5189e3138cc48a5318ec29446c18c7a4d8a313c6c117b627cc0a08a7f0ede189a58bc3330c6e10ec1888141099e15b49fd45e789ee3392268c6590cca1f543e685e709a119ae33582f495f32be46774afd8c264e1257cccf70b56165c3608bdb067a18e483587df0d6e27cc36092bb17b52a862cb866494ff1c8c4f98cc50d822f6c4a8c31112070504a02456f8ede1f943b890d9066615ba3eec53f0a720dcc9c147c985424a140db81db0551080613d820106151d6e35486808a5316cc29446c18d8233d4193875a820f041c81892368d832a844f987c919ee1b045bb83210c2e199c3e68c5d214a33ba3e4c6c116ee0c8430b8cc50cce1f3485684e318a650ac2708cae8eb71d6c3d8c5a50f0f1aa43bfc67d0d02188426a475b98361b045bb82d9058a27cc18d8aa109c6314c2148cef083a3e62397c33521fd1b0660d8cc519de461c19693cd02760a841ec86c10afa16942d18cf519c6184c8c487cd215a133c21a843b232632bc321918b19ed1b0667793cd02760c8c13a81f90cbe1cbc67a877f190a4f140cd81a719c646243ea87cd0f0e42b49cb93c70a8610ec360472f85420c8c9e6918704ea240c47f809928be1f240d090810d5101fe03f80248d8333ac9028cae8c4f13341ec8c1a8c4717a42f085db06264d922b2d05713360c7c5f94553854200cc01882ac88a70a8402e80330062016c9d742b38e5e0d82150c6090aca114c36085530c6210dc25187dd0cae0a848c491c90fa61d743b9864d056642ca150c4530aa61b0425184370c620a842b286270c4618243d885410a9e33f48be875b0f7647a23d8c4530aa61b0425186310f620a842b286230c1217b432487c30f0a1aac55c85952782289c8498950947b0e3c93047dd8aca114c2a986c10fba18242cd87b125c6128c318877312b22a524a8c16714991f763d8862315311ede2d987b68f631ec4360855308a6159407b8a7f0fae1ae425184ee8f63114c2a980f708a61b04318855309460a842b286230c1217b435584e3268628f43d889510b7a1f7251ec5950a9e49cc4ac944115dd2546631910d19a91ec66818c6d18c51b062a984530aca03dc64b86c10542138431187b114e6114c2a980f70c462a648a694768f631b0426e82a08d83154c22987b10d8225423d8ca3d0d83159422987b10d8216bc58b4a3d8542461c1a38a8a8f63188c22986330d82159430482cb197216542a78c6e8d83401436085530542114c2f687b115fa424c4a8c16717811ec6229855301ee15943118a3d02ce0a8426e855308a6159431186090bda424c3d88ba912a22f3251ecc9716351ec60b38bea8d83322c22985650aa60a8431185ed0d5603dca1686c115fe18cc26e93ed15dd1b06a1680f70a9e16549a187b109ba1b04625863324e51b0621c8a7321761b0480a47b1a6862a3a314c62f27d9154e5db856508a6154c8c487d30ee628f457c82a10c5218243d891e9094e13845d747b1976e114c3048c928aa72edc3298af908a6159427b86290c122ecc18991110fa61f3438a87730dea18cc139832f293a4dc4a2994050f62154c06f9492947b2edc57c84530c5218246498a3c99370c4ca4e4c93862652aa637c2610b5e4ba25dbc6230c520a845db84e115012ede311862908a6159427b8c8718de129c57c8bb70c12498c92e4c6d8c620e442d98c6c8efb0c7c3be4af995f2))) (q (q (ReplayFast.packedGroup 6 0x188440e883b1096166c33187d30ee61374800882e91671d5c02d805f09ba1312413c05b006200d402f85ed11651d5e02d8031006a017c47b87570882131426c84708eaf1d5c47b88eb00b600c401a805f08ea127c26284e1108a209c41b860b17c621023abc8f711d618243128c8509c222ec45a88e71182242c3ab88f49177238447788b911f21d5e21d8756916b321427088b51176238c2538be3121122d68c487d70d7223548c188b491ab46243ea87850b36514446a88f2990b211441388371076166c8c487d50f0a514442048f78b8a002400783e323dd1ede0058009001a003c47e82f7163623944848917094e1eda475c00f00be212c48288c5125213841d088eb094e18c447b942b0ed61d743b992610722247ca1e85410596193a62cd0dd220123fe86e942a91ab2c6447248cd88764b7a465c5970cd122ce2fb8643098a11d2450c59f227d20ae16582c510fd208630284768d8f17b42fb84768c330d1401880350c3217cc363860508e91b1e2fc9093068a07fc2e2805b0012017402f84c509ba121c85f9003287a1aac3a085608c3307fc005800902920c2a21bc14110410c1e71a94251d55070e18381c311410e961698faa83870c1c0e1800b0012053a0e1c30700b6003c02f81c3086e236426388cd105613841a488cb21be138c25388d5074a18644594437886e189c07b843780b6017c26384368c330e447f44437886e12b402d805d05be0b2c7da44379132186426e88e711ea10dc4948615293d186630c88c100b2017c25082f70862107c7f741c3860e070c363889911fe1aac21b861991ce138442244378e82242c1398659086e18fc250861911591b1e18381c30d8e059c44a46c7860e070c07b83070386017402f86c70fa6503462c85610a06240262cc30703861b1c3e9940d00b6017c26384ad1202153c62c8ff4913b059c44e4c598d5619d432346c783861dcc363854f231e24060b386e591221d0444e46c78c6641520e1c1c3069220aa0e1c88d045e236402d8031005e00cc02e8633059609cc19782df1b923d347248ebd0d8e2374189949d0c1647cc09187130f7a49fc15e86e50317070c0c546c791b2017402f874111ae23442b0854f1f4d0c1e0ff88df068a24043638307064e3164363c34503fe1b1c02f805b00ba016446c82cb05be1aac3a088d711a215840c4854f1e15240646f834503fe24043308c59231e1b1a62cc6ab243d240646f834503fe2404183921f064e1aaa480c90118770c9c323490180ba016c16f805f12520b2c26390cb285a3c1a363c5c500b6016402e805f21be4024480825c889f1eec22786c692c3182c4b04ae791060b1c49449018016410a46fc8df0de624b2450c8df125a059c45048b780e202d468294688ed324b422987c704ea22823a0c61f2869191e0fa85a502d917ee021803f0b1e161412e44ff8782520a239c14504fa4eb21c5d04b23e206da14ec0b92659093691e82a1252d091e32d865f0655078622d84690c0d0386181814a815702cc0c4409d86d20e4a03fcc810a8a31fa01dc7e71319000667e8c3b19fa01fc6888d09195e000427d84ff1a4100066a18d3d077a346403e8d0f017a03840008121024634cc0a68d3e800300046968ceb1a5e00ec6a181cf005600d427d84ff0d7e1b7c0558d2b013a49fa055cceb1a5e031401f8c851a4a0aec0558d3681c301f4000824c813b112c1c540019a82350c0008d33195e13ec27f8d5b1a7e191c04e8d6119b1027657382f68003350c6578d3d03c21d046aa8281053a346404e8d3f024601f40148d35077a162c2be8d0f045202f40ac800119c63394697409d89f613fc123407f80fe027467e80e109fa0fc429684fb0aae24046c083f31af50e263fe87e7102503866578cfc81b7046c3b4409d80fe038467e8caf19fa342404e85830b120e2420b8d7b09f613f406d438989f613fc1c440e180fe027467e85830b1213ec27e838f01c2386465784171b02036e4dc80db136d112608d94a488330ec49ab40e1871e01fc04e85830b12106420b80e119fa13ec27f8d0309fa26e427d89b701b6350a070ccfd116e01fc8658cfd071e16242c1809d0832105c3ff8035224603842fa86010bde180c2fd8c3d089103861c785f50c0213ec27f8c9701c212744d88d611b1211fc6934265870e0f2c23940db8a8a26f203fccfd00fe345c6958c9d1a8232bc69e80b9006e02742c1858909f613fc6ad8d611a7e342468c838b070e411c0918d431a8a00a40aa844b078234d420b8d3b0cea086c10a83f31a5a34c481b8ae701b631646318265051208ec3be4c9d89f613fc6878c9d1a4335846a04c939b2e324c6c24d17987633f2620c053031130f60b28182987730ec952903e987713ec27f8069070d22de27d84ff070e01a481e407f99fa32bc8658cfd00fe356c6a0407f813a33f42c1858909f613fc03f841707130f041c3407f9a7a34fc45b8cfd0bea180427d84fd0a5a34ec1f9838900fe03a424e8d2508fe30ec61e8d091a8615146204d0989f613fc681c3cd070d0e261c48d191a1e056469a8d4114fe35121c4ccfd01c60e242358d091a8122de69e8d3f013a160c2c48041008a340c6928417116e34ea684c4fb09fe0e1c09781612365341e097816122490e261c480690209341693a80929a0717d43008d018082011424e4cff8266) (ReplayFast.packedGroup 6 0x9fc0db805b05c2173c32d802f001e00cc41384330132089c30385870b1e10d4220869f24e2347c20b87b710563eec119890b19a62472119c233051510de30c83a502a2016402e826b064e016c17085cf0e8200bc019805f098e1694113867b0b0e17b4304869f0696138c22a805f00ba15744158fbb0e12269a1d2c15100ba0c9c02d82e100be19d43378437098e0e94415870910b6236443a826311ad14e62de86410ac214e230cc621086d173e07585cf0c3222122e7c0eb102e0c6c140805b00b206242e7805d125a0b84323c2d319a1173e075805b00b20174496945f110a0b8416981891e1914660d885288467153c2a2891681d7146432380eb046618642e7423382a2016402e826b0a3200cc83f40eb8c8e054402c805d04d6146411980eb00664e8c3c1907f0dc91e0e1198647274614643a082630c3221e2323c233213a14640a8805900ba09ac019864720fe2262323c2330a321f7c38e911f0c3221fa2e7c62d0466225443e8505062a203a28cc0eb124208cc13085188aa7054c75c451981d624a40758921046614644878341259914660758921046600cc01a85a3233e147428c88830c1215048fc450584e2404a1d2c05d00b60b840188035113221b41d2888c87cf050442e423382a221940a8805900ba09ac0a880eb10d221742a985ab00b60164017803300ba017c2d2907f0fea089c42a81eb25ad03ae119833901d60f9c8c585ce87cf182c30a88d88467173c0a8885701d6191c42d40eb846603ac3e68c5d0b9e154c3ed42338f0603ae07585cf203e182c45640eb806a03ac3ea91c52266056c238919f121503ae02c805f0b9e10cc01787990846198434286a11bc200d47f083e700663d5c6c185ab0fda165c32a81510f0a1e6c2e685d10a82141428d890b10c208cc07547ed8846165c3f187df0f0a1adc2e8866904be0c349f047998d0a2be40a8885f0b9e182c80f87838f9a317484e45cf85ee182c316815110ca16e445590672265154e0a8862d10cd11c6305861710fd113e3ed904d203d11262d585ce85bb15bc876428384be41920b6c0390891056e309913282a3056c0a882dd0aa61984342805b006a0174351878302da168c455890906fa0b7c1658fac82db1e0c0a8868505ba198435181f502b6154c305862d0caa00bc019822702da097c1868283121244443ec86bb08e10a0e02d8031006600d402e8519233e1504170887d05a639443258d6f1f5a3d44141844e8f0707d40a882dd0aa6182c31685ab0b2e1e0c0b6830d22511e0e0a882dd0aa6182c2d18c6702b6054416e88a90c8f1f04a4d415b8aa60b740ad8151006600d446b8bb70a82153ca0788d08aa70b740ad88d90aa6526c456455385ee1f040a842dd8aa622b416e8c3b02b60b743a085530c8e21c43c182d300ba016c170803100be224444688950ac21fec2a780f91c9d1e0e3f381508c8f0b7430cc3292725178619992cc8aa70b742a987410bc2242c61d89008bc3054401780330bc207d417b86470b4a089c19485ab061a097c84b887e8bc3154c0b38783187622522a9c74102b6054431c88d911a218343f3888d0b6221d41638337271a235a16ec15b11ba24a402d805d113a16c416e8ae702b6016c02f84c709b61c220e1c5ab177d056e2f0815b02a21f9c44385b110e20b1c2a9860d186e22aa0adc5e10aa6140c0ad81c30c311da6137828c8c33154c28181510d0a016402e805f0ac210cc354802f006a379c7f183e91fe516c613a845282b7154c2f0815102b616c424f8b0711f916c63068151006200d430c88b90ed244cc45187cd11c2317422084750bda1e6447d85b121311e6602d800b073e137c8b4476982a200c401a83d90c5a24143108475086a13243b787e5066e1a2a30cc031006a0f642db908d2756241447086212231056e0a885530bc218640ad87688c3316742d5854f0c311da60fa85e100b6016401780331242188432385a5086e0ca411381890cea42e443e875785a63c320adc1510aa61784306862d0a061a1402e805f211a44bc8379071218222f42b0815a8bc3154c0a886850c4e1784456850300b200cc01a805d00be0bdc2b084330d42108c3cc8ff28bc322b40a886270c4223d41ec82f70b56108c9d588e7088243dc3bb8775210a317487685e10fb5154e01980350aa61d5c4854553806600d42a9875711f1154e01980350aa61d5e312919c8aa7154c0a888a9121216ac2cc86198846255c2e6455382a21a1402c8033006a017c2a0851b115223e448484330846242c02d805d0d520b7c1658fb088e30cdc165835c85171524483415b91ca48040ad41c391e6153c47841518386054414588b0886f016c018803500be11c2145c1c302a2249402e805f0aa61d042b0892d0eae10dc140892d00b600c4019805d05ba0b1c7a78e4f1f760a2c7db8f9c886f070c0a884368aa718640e18151124a24b4497860b0eae44cc3e987730c6622141508031006a1924325849f058611d430285528c33070c0a88925125a24bc305875722661f4c3b986188eaf016c02c8033006a017402f85410a9e146c4894619838605449ba892c88e311c49618476886f1da444241518eae138c422875709c620dc02d805900160024459881d088220cc41784a70c32061c0a887ed086e3aa240ec031006a22cc3ab84e3106e11d430482a10c4a)) (q (ReplayFast.packedGroup 6 0x436a428c7e5202d0bc62f482f089a30cc4268484b83361572422c1ef062616bc130859723a61c843ea82ef0bba2a82268c31309a1210626c8d7c8f4b4074985436186c243e43d2483b8c4211d241bc657294120ce19890fc905f17a417a450b8b4607e419193cd034e4f121d1c59b222243d4015802d0c26142a035c1bd037e01ac01183a28e1f18ec1c885b307b610ec61083f48013002438744478012111a416c009267d20ae004934a811b002404642038012080a413c0092461207e004908086ef00241bb43df80120f7a40ec00921410096004802480db002403645e38682178a000c60128c200022e7d3750b9e1eea3aac65d0ea9205e12d9136837317142de81b8901f347433e47fb866e51ea126c1330499106601e841885cf18dc17347f58b2a316a384c63328a51b0630987088b1b16343604191883a064214ec03705391fce2cd8afc8fdb04a499447dd8b0a1f723dbc617175d149e30585268a8718342a1409d875a02723ccc0b528d11e5e15091a68f1f0a848c942a985420aa2155c2a105551e0e308943e8efb07d49da4741865e465a384c65323911b9632b91de8d8316048ae43858b460e1230cd42d27cd0abe15082ae8c13195c72645cf8c224b422d8c60b24b5163e30891fc8abb18349624559a8163bea2a1c62d271914e630693948a4b010c611451b8542258a170c4e910a200fc02284eb0932211c41a882500a6015c316851b109a0b8441684c7285a183c3f48de3216d146e83790c10d0e20fc2d3851a85c30144029818100aa246c3f38823064a207c17082d31e11146e322941889eb014c022804100ae17b42f88621264912662bd857f082d061e0298051030d1056880912b0ab10876104821d081f10542078590855b0a841564111891646f2060c12b0222045c24c80c0872700245cb41e18266078412640038db21ce40508003072512be1b483ad070111c6233813328d5115604d821924d5114e01e84af09424c4221bc39124c10fe603280630abd0f9e31885ad07221524292878f07e90e9605485c70686455a1bfc60b0c2a31e218bc029004e367216bc5950c62129c939423d8c62129c4ac42398b5a1e143a8841d22f508ce3b987150c660b1c9ba82bd0a8248b20c8c3d70b5a0fd20a8c423220242b43ba945481d70074010814e80bf3c941ac8f0c80bb0edc1bf405b823e043202cc423083a2e9201ac72321b21dbc3ec84cf0ace19a2019c5a5044608a40c881a8801b4e6c39293c6801702e41f980a480130544019800b00122182005c00d02a200cc42a827300b2002c189859b0c2645cc1f387f28013002401a919e80b300340a88033065e2152019c3350066003401a8009233e224400587fb11320b2c3be40338016002418983310066182c229826d26d60bba019c0350012467c48590d3001500362d88008801700240058035233e2484005815110d20984005890f02a2016402e805f0ac209ac005805d02a200340db886901d624bc176891f0a8606c47ae4009801600244578151001210dc1d288571156229494885970faa1e1492c841f114d00c62bd869e801310dc0a8800910b222f42d7800b118a167c1d2929104c21f543c285d1084622e2004c455006205440048865083a16b400588690b3e0e94006805d00661f543c285cd0a8208ca019c59f251d00c60a8800910ca10742d6886300160544434888b10cd002611c8009083623f2004c239074a016402f8437085a00240a880af00b600c402e8033047a37ac14482d71c1908f611c800b1242167c1d286170ca6016402f8437085a210418b823b047a0fe43cb87cd22650fe60a8805900ba09ac6ae4317801624842cf805900be10dc2168455074a016c18b8895068e062478e4033801624842cf83a50c2e194c2dd805900be10dc21684550012054405780331a9a380442091330faa1f34a0f8c95047a22541a38f548473016402f8437085a11540048151015e002c006803300ba10741fc84711a9a353c700884b09ea3d5487d8f4704d608e47a444f58b3208ec11e84f50f2e1e7a238c47102a20164018805d04d609847204471874a054402c805d051211c413582611ef111c602d805d05c10fe62cc83a50ca6185c331841d0b3216ec1eb805900be10dc216845500120544057800d00ba1f543e687510f0a17442e6854108e20fe4689838f0f2e50f411881b91c0911c620e859902a2003402e823504721e5c0db8d56886f10dc22ac0eb124a002c497815110d60e9494887d50f0a49bc2a08033006a1154488851b11bd1156075815110d6002c49792910faa1e14937854f125910de0a8843708e2219a21bc43704c21152238c3a50c22115421b800b02a2003402e826105a621a494887d30ee6502443181b729460bb222ac4e3108110de02e805b05c2054402c826b001620ac3558f7c874b002c0a88033006a220c429887d0b2e16bc130887f08e220ac319939f25d221e42a0940e805f107c1c88fe68017002c0a88059005e00cc02e826b0445002e194800a85170cbc3604233836e0bb2007c5a50cf5002e2e7874102a2003402e805f036e14e4193805d00b60b841d2800b046620ac0074233912a0bdc0b388d6801f017c3a0805d0aba003c1198fba801f0544433889926da21fa005c4370cee19e41d2815100b20174135805f0e82157400683270016) (ReplayFast.packedGroup 6 0x3bdc46ccf0506b63c4a317ca7314da29c4514862f14d523162e2914a90970ad47354375918a23620b6c16d10963ca47398e3106ea3cda0e5c1cb03a23b8a425c5cb1095231605f88c491df38c42318f349097212c1d78f2e8a03140430348eb86e60e8243dc87b03be307498b41c980720722473c1ff068a097224ec16f0939072601b8dee82db38ac7738efd039205b22eac5d511af235c31348e58242046c73746cf8dc61b3c98940c5807e0312471c04300d923866d780bd1ded23766fb80b51b5d0ef646e83bc91bf108c20f8a5091bb02f405c8d98877b36d405a8dfa82db3bdc77e8e6d077a05b246cd2530c6a382246bc54919bd175638d854f17f1174e2ea85630ba523562cb860b198901c67258dcb1c1a01c474148d19e360d6c786486790ce392a443cae1110e2b92462c0b71bf523062af8bdb00d90f0602283c100d9228e05b80bb1b310dd61d9816c833345d41d0837508ed024e01f80af03322072038c071012521c673388371d39219e1ac8e5a909738dc0b68e76906f1314263847b089620ae3ce923325110a7614e86ee8f53196c26c47898cba13a2368c3b506d21b4236dc3f324be1b6c04e47799b6e055c754476785420a6c30345a18b421d9c0e981c51ec91d9e2d08f5b03923dea2d0c1c703aa07447ae40a3806e0fcc1d780a2878f187c2d083c722711d26451897e8e370bdc211841f17f50c0e322849c859f16fc32f8303104e17e4a0c42bf859e0afc08f864c8d8305540ab8d9c8b771c6c71740939796024a2a9c16b0d3d0fde70583f31f110e167c78de11c3a3f645f9887085d3154c6e242798b320e12060c27704f220444f889e5135203044dd83df27be259417b8383117209b431987c705960ba426e918313b10ba63bc87770e2a421415e9101035606c44ec909514050a5e3f38a0c818341ec14b89cb28be0fc421489a913e2106c4f288b905d2283417b82cb09ee2764060838f09e2106c1ec877b0e8e1d4496383f70ac616ec45b818489ef129c3b3942a81830bdc45c80c1093e117c25c84ed233e1de44fd916b0ee6454450140c18c0a180c2fc85ff0be6127434b84e101823e82174cbd702b90a5e1c1816705ed050e8db81431422069c4fe89ab052e0ba427b860d8eda279c880855d929613844ed42e98b4a517c31388130bfe180c1c188b904ee09e413a81ef05d2259c2e291ef07be26ac214888522c61a5c76642978706517c3138813052e22e413b82790aba07bc4b385c523de0f7c4d58429110a1a5c7de455d8706433c39089ab09ef1e1417b859509ee1694313881304ee09e430185ff084649644b381f50b8a279c2c8883707be16b44de41438c1a18cc0cd814313520b2c2ae81a713491836319819b13e20b2c2ae81a713d9050e1c187c70c66066c13681a70d8213dc30682cb0aba25244f2814309c22762360c9e313f625140a884e113a90e160f785af04c20b6a1c1c275132a09d44c889970d8226643fe8987070a263c1ec87890a72264c21185990652012c8cf854106f60e0c1f5882b0e9207ec3d492c904be219a3c4c3d90846166416586330f861d1c3c2941307d6496419485a501220dec4a9919f03ea264c425822a870b261c2118599131651dc3c487c313261e1492c8329070a07d44a948b5a7de266a360c27511721b044cd90170fbe1adc3f087732312264c0258541132e182c9b846c184ea263c13688b509c613844c4898d13220f6c31f843b0f161b043b689930e8e09d48cf837b130e167ca1748b9865e09d445c83371336263c4ca899109c226344cb8151130d22f620f85ad07b60fd4861901e91770f2421948b9865e22d2372c43b0dc922d613a8936916710ec8a4942a9163529c44948af8b321e143a383eb12e617321c9c13501a20e4a364c2a10d9122b62e091ee8bcb22ac2f28a329157252c5258a9705020b1416c8183115305040a58ea08bcb0ca42f28a96914f110425c84748bcb292c4a5818302960c440a08ea285b7195c21183d90ba21e8484285e505b512d6a1684b48247048c0928e2c8a1f16242c18416800b0484144800488570f2421543cd849239a2125c18f04960f34287928d0409215618f8c2b0f9a2152452c56f162d0d86198830f06c1228e16382f685cf050417340a98b8e02a2445c01b1115065e0cb81ba913b15f433d48998282292244accb7149d224600f8102818b0314036488d92864f0c521488b803209fa054c0a92295221e588841d15d52216211841b1375220e4f889a3083a26d243fc05924122f6202cc0591726107c5c6487d9d723b642e58ede90f316042bd90e290eb21d458a8bde90eb0cf4a394871847622da436c639057921ae010802304fd20be94d9305029d1f3e38e908502824da42658577105d1ab618d90968993159c2ed84c88a0b108c3564315862a1412387c4a70e1d1cf615083250cfd192e27887cf0cd1183e20f88fe8a13183c62942c38c1a1cf43b985090c96066c16182a890d30b1ca1948678b32108c2ea47fb87b21fea432c0692351218e2cc84231b1521862cf92dd2201217e9328b7d0c3a323242ec1f52921216e1d8913c90b3030c6a844b5823e12d4879805a90af0cdc7fd8af68af313e41c885788da302541f486d090ab19a433385630bae42c2345c8510d1642ac3b7920a897f04cc23384be824f0594093485382d6))))) (q (q (q (ReplayFast.packedGroup 6 0x13f427d90c71925145e4418ff08a0f060c1f2c4d91e85028e0c18635205237fc7868f3103a2028a1b5c88700b207bc44380591202110c17786590b2a1c8428385e7076a0f941b591608a2b39846ef81531da910868158efe877b0214287808a85cb3d042ea8f3485ab3a9c6da815311dd0b3e1ac8ef285273f5c7e583551f5d09260aa8eaa84170aac15386030415072646f8905083a29a2000c001097906e60c781b88347085c88240939bbe22dc70d400199f6000412d809b010607ec32e86930b2216943554001834600040e4916d098a04e495185bd0c8213f4230865d0d2e0a4c16a8817012603c426c8671125e4a0c97f82cf110623da049c1a30d2e48ec16a8293000207248b684c5025a4a8c2de864109b248648f7903b0a7e0924a27809285ab00040d18463039245b495182790c82118427e865d01e21a5c14984c5027216f440b84d90ce224bc9418f3325fe0b3c16a8f131c6205646da42d592362404169831b1e010a4e34b81a3000207248b684c502724a8c2de864109fa118423182090d5619c481c892f102e09e4976888309c6249213cc5bb0d8236a471341e186220c7c52641c9a556000422f947f03924be4349868f0d2e068c22b846108c6197446981e1230e1aac32780990ce207d48f785fb0c0e24bc115882d028616ec36082e51d4d078600086930d1e117c22b84610cba21ec9f286ab23de193a0e4c6930d1e1a5c0d1800108be115c23084630cba109410482230c0e2444a3f829304b61aac88b8671207224bc48592ad0a02050c2dd8e9f0d824bb42e58eac834729fc00040fb81f607820b6c5a30a2903ee14c8650814b3c5c6dc81571d55024e05285e4800b24fc0a889388003024c2e1800501f617bc2c48d53000233fc67b40fb84b6170c32e86ab0b4a4d82002c68f0cba1aac310809920f601c4328800480e304e487384c4800b205c04984e30d56188432e868f013243aca2485a50d061a5c95383f1089601c41e988ff0a0603ec0b6864f040e08bc20785e5000a029649c8941128600ae0a8893e800b052c1de802b1bd2068c052804d08421b5c7728e311e0a1b8437d8004834723940e48de9014a1b5c36182d51e1105b6a24878127be05b449c89331282250c13c893682db3c8477d826106b2285c4548a1c81f718842d286830132170c32e80fb12420f844704071902e024c27186ab0c421974347809921d651240a585a50d0641ec95385c3089605b4327820f040e47bc834840f081a0ef4a1e85e5104223ac49a892500e105b640b809309c61aac310865d0d1e026487585a520f6096c34b92a702da068c3c0822727be07ec0fb858d008a13fc40e847683470ac442e416d81264a9c27186210cba1a3c04c90eb0b4a1a0ca24814b0d2e170c225857d0a2e019c02981a3043a24841ef91f1081a4bbc0b6450f9aa6143a492c9390846250a47cce4102aa3ad247bcf051e3a0d54789485d9df63d042e588f68b4307640cb458b9b6a055c753409381265264355457da63213141e5947e8a67220c47b44598baa23da221cbf9189a2fe420e8c14884b15f42c58228841315fc8e041998af636420a6caf5141d02be71a93d51b71024e32e868f012611a40999445020633ec073409384b61a4c32e88f9012608849b040a7a2da14ca049c8f904b61a4c34786ab0c4251242d29117125a24bc049916d098a0664033943d22d614fc05380af01f61682053c0930d1e1a4c355862122da066429f84c5027223e4a2485a5125e24b412d911720f6522c34b844b0c9e09241de944f0bca029c49a888300e30b4c03840a79e422174197805881271a3c34988f90d561884a2485a5125e24b412d91170cba4aac049913920d208242c884e7292a513a049c68f0d2623e4355862128921694497892d04b6445c83d865d012602bc1e58459098a019c94380a7289e139a057c5a50c4223e4349865d08ee110c273944f124a029e2d28781044e47bc0fd80ae81271aac31094490b4a24b410784e70c9e4aac347869311f224bc12d91170d2e513c12480a7012605342128f2311e639da212c92911d1024e212809308ed24be32e93bc925b188447c868f0cba04b407648839106221420f899c91d738dc6dd81531d5923a64fc88e890bb23ac71845a18b462174113416d8b4205b4494cda511e63c82492c20927ee1642490c209234923ae75381531b69194609991428c9f4864a3284c48a671974176943d11d614ca2ebc64f0bae194248fc6250ded087e1ef84168417087c105491da24209fa3c0c57f282d186e13088868a0f186c28393dd0f01246e38d862686c309841b04917804a20741bc4913a872174211ac235116d24461e990b4921f44e41e981e2805b00a401680271b4523863128515034611dc5ed881c8a034c5c943850082db23840b6490b902e242626e842891cb2394712811d1c59241e26e84e108f6237c482841d2671241646f8a589203236c20f8b3891ff0f4c2b0935100ce23ea470c8e1017e02ec6da402b805200ac0138d9e91fb0b2c313482190422aac2a48aa691f70f1488e48f98bde000247bc8f71f423a3c15c8f6e91ef23dc74182b51cf523de15b82bb1ec123d615b82bb1ec523ce15b82bb1dd120862a78ab2884b17cc4104421884a108452c42e58aae175402c8f191d5a0b9479141e38abe155c0f1943691e3) (q (ReplayFast.packedGroup 6 0x26f43f389888843086c28e43ad805a0f4c05182870916094425d8eaf1c7239e48838836872f0da41d68396862f1b2498042d59e4e1b6c798402d805a2454245802d079e028c3dc8287118a0b5422f847b062e39e216ac02d079e466c219425189aa028a016c48b118a00b494c8420805b231412880a3005a234416a84b90976118c2a98421106e05840a9887c85ab23148cd82d491a3028c462802d0912121412888d108c212e425d84630266154c43e8153106d23468cd94430841231653f80a28f5f1ebc55e43b98f3a000c3774317862e00e46de8e391e8a3bfc793811b0f3a074c05d83b88b9747fc2ab81dd2129028e05185cb1153060c7a145cb8146172c3548183120e3cd244ec62701ee29e2443c94b129e1f9c49b45cb92121aa213dd1b90b9505160a2827a90bb076483e481f8b2e4052280c31b2451075e06485008373075c0dc46ff8b5e474a37ec301103d06960d381a48d9f185c60d464f98ae107460f458d83923ce2099c6c30295028e05192990dfd00de01e80371c2d028e327885d014611a40998d951b261bf2099c6ab0cb6119c23484b90d9e03ec27e81e31915028e42e864f0266163444393210145221e355858d90ba221c32781330b19221e3278133264221743678c8b110d17be2f7889c910f196c126485d89be10a237ec48901f5193e37f86c10c9e217425c934f09be221a158c22705621bf2438c8e910e1228e4418e61106e3a5a327c4df0c9d1636990858c8c9f193c360885d110f3fc4070888290f70344218485d8d8205847a147a5a22e3d0a37fc6c11e851bee6f28e651c423a6c3d2879c8dc305d402fc05f1dfd01ae298806a8d9f190c35446c789ba1aa2361c65f23cd1b0627086a88c9f137c63742b5856e0ad473e4635817a1b3a301c5c71f864d6a2f1cfdf1f720d647c941cb83963b840e68ef08677178c301833b17e1180e2f18b2087130e2440c458186724ada12ac57b0b02095206ad1f104a617040ee900b03c5001606a80048bdb09a4133806c849338d41248f168bab0a9c0a182aa8b974a140df827705510f861f0808e8b2b41cc2e845338036026a280cd710dfd116e068948a817f02e405f8e0a877b3f8c1f48de685cb165c2cc89ac8537165c99d8aa084cb228c46e40e19dba39940a98de4800b380c0364001800a1654002826502664a0440b800504ca038c099800111f6410c27185c301c6197424c83bd02910006002800101c213ec2c185f51aa614cc34f817509f613f44108d9681c3099423484670536190407080f3922203ca070c29b0d361a642fc8265000a038c22d82e524ee0382172c00504ca19040b0930708ce205ca3f82e488b70014132813301c6040c40b9307000219748c39163042e163214dc26508b61974234860701f6099422d846908ce001409980010cba4ab498c84e702ea1a7c2bd8587227608ac14d85008b773a647ba82b91f61165612d92788afb13fc94684168a670f4c9a84265800a14cc68a80050a66052c0008005102e14cc2be83e521be4aac25e84e301d6099422f91391e8a175479c42658c42457c33d857b0d3e17dc13286c68afb05846b64533800212f4299857d1ada00047a1457d800200140b084bd1e8614ce26c8461204109ee0a3827b0049145e30b8b188a0f3c3473c82b91ddd134e76b8df507e63b4a262d0df1189124e0ac8dac88b3054c0aa8dd688af20847a243cda55610821bcc8e91e890b5688b842084a33a7474085cb1d31064e0fb822682ef0aec15c8fa8814f3a4c73f82b51d0d028e269858c800b12f40518461000a0004053412d91a23bfa051c001014635b47a140a3800a000412d91170146193c9a185ed1e86029e90384d88147096c88b8817000a00047a184d9123223fc2104005897a00140518133098a45b498c846308d2119c000849310423fda051c0a7102e00142718133098a45b498c92ad04b611a423380010cba193c92b821709264d0c2e283490bea4c0c88b80a3079a11647a2411988d203ea079d19d0aad029e0008817000a04cc98c84bd08c61632016cdc51bce172c6f04005814e000401692f9042a440c00240a7805a141c28b800125f2205c27180a7014605ec0bb90df167e000410a92ad065237cc8818532814f386410b859481474ab43278217040e17141a4825d014e05f40dd812d26bd00b628384bd08be115c956825b102e000432e857d0a2e19e42dd91bd09ce170c016803f081e37b420987bf010e07f41bc8251004a384c2fc80f2805b141c25e845f0cba096c00092ad102e15f428b86790b76139c2e19361005a11849538457000a0b5421088ff25564c6428e851f21be409c08c81390326248420680a3045e4c6a002c943128200144a545e7928a24944a5854f1fe516ee95385070a2e19e400092ad102e15f4210859589c612f422f845708c2197447f92ab0a3a437c2de8641204e1b240c98347123a24822a9c5bb1c89145e26c8507897a00042f280010a0e085428b8553060e165228bc0010a0e154c40b84e30a2d1796310800e8a2f085418385168aa7154c2e2864e8a0f141c000915f102e23fc2c64553a546096c1e586c70aa6510a2ddce670b96398a2cac94b128224e449f91311299141e00085950b76000428345bb82d63d0a2cac25b226e000486f92ab0b1b3fc47c985cb1fed16262e291ee8afb) (ReplayFast.packedGroup 6 0x32b46788cc30c62182c372921c875b2f64661814107590ef6075813b0002189c6788cc3063e0ef490e438581d60004313849f07090ef600088d719590eb66788bd91986182c18c88a1183103ae07581c3838627da075c0eb097a1a8418bc62126e503ae25e86a10c4203ac186867f0d4212f4075830d062e188432d825b17d24a9c22f846304f2026c00d801903f6169427288272556243c3638ead02aa38da18bc6a101d60c3495692a7062e189c0b191ff08c10c5e12d84bd01d649e495384630d52234a075c4bd0d42188495380eb09ca1aa400784bd1e36118c8818679102e196c12d8be90c4e127c04d8215003600640fd945f104e0f341d640eb8d424a9c35484e502ea05cc7a1825b097a1aa493c88170276188432d845f1e723c6c7928679062e0ef489d851d041e03aa1dec6a9255a189c24f91ff091a307c673854f0779123658384b90ade2f52075c50f01d64aac2df93bd091a180c43a48dda79a5172350c6a1254e0f9246bc43b25b5234e71c81591b790916122817c91a30c1c33a8278918b2c0c5b388a384c21ab2442c5f901d921f6193923a90e32eec5c99101179120de2d592148f7f0c9c50447a988c63f42101c60504051e961888bd88f033b1472981531ba11cc67498fa905723dca33ec6210cf91bee6ed81571d9d1b266e38e4702a63aea363c62711ae338235ec8cb23ee29f2101c2030615193e7bf8fbd06b23e62212c4250ece088a2f3cb6b094e2d6a256c5e7095a12845b045e796a6129c5ac45e19e2a3c7c1aa8f0680b3237c02c45dfa3de1efa2e5c07300f2366a2b0cef91e3d0b3e2b08f0f059e3c020e1c9d313e2268c0e189e0897332a465f8c1508764f1a230c4610972153c7a044438886189a2e4c4ad0942276a242c47f07710ba64418484807700ec4ed429d853a0fe203bc2e9157501d603b80750f35095e0c7825c836b06d412b448b9332122c507439b8736245a29ec53d1579169e2d5879485bb0c3c21d82dc8b430a74679406980d250c22c6c1f7004915862b0835706aa3bc22b0cf0306b63bd22add3cd02ea461a2accbad08362e7229ec7e714990a5e14b82f68a6b1f1c5e944fb85ee1f1c5f64297852e26521d6ccf316ea0eb45ec44bb8f8e2f7a25ccce70fce2f52245c7e71425121644289a888c333cc3f38bd8888727dc210c7e713210fe6614841b18c90f4e2ac8f08875b18b419982710bbe3ffa1c2ccf119362f6218bcbd9066633ca13fce951d3a148c73f419384fe0c5c0c943798f02089c0fd891686d7436499a42e994920cfc51142678662288a10bc59f0836192a0f1c6690992199a0eec33105dd04ce84390890ccd046662e8730821f0b1442b40fb8f9e0ccc06240d58d7a2bda062c7df0d15016652e841b14dd0016002805925f2028c04c84fb09fa1aac27088212105028e3548d4480b30014062865b00b2028c25c84410976188497c80d5021e457c10a85cb0916122426f920101f604cc8818870821f1b1c02c40d5800a4be406280a30c42110425c80590cf219d4231845f042a035489c92010912137c099910306f1028e02c84dd000a4be426a86a91e850166062865b01460014242848b09120164270810f03ba12e425d8621023204cc97c8215060e228a0eec10f00b2138424480c50cb6028c002824d25f208548cd81e3042e081c193822f0b8a16440a58ded060e220c049410f80b213842448485018a196c051800525f219dc33c8675026603ec26a84b908be085406a91392206179a02cc10f018a028c002825f064e1aa48af80591fe1043e06280a3000a127c97c86770cf219d426a84b908be035489c8f3912360a74583844281ab4d24107851c80b3246c14e80590bc2110a062c6ab000a031417483e4818b137c062800525f2028c26c810e818b121c244800525f2077435584bb0972138406a80c504ce14f410b836a81ab121c244848b000a077435580a308f6085426c8d95023203521b5cd470b9239a2116c2d3145d0776002822d05d2028c0ee42e9826e436a134c5c503fe168412e422d845a138435384db000a09a43d2429d853a193c20f8bfe85a31a9c7a1422d800a078e90c9465098d077626d810f83923cd206ace211fd63fc41f986fa8147234c002402da7be4862002c0a314fe00140168c93122a3512016c0050a6a156c0c48d44800b028c53f80052196028c0ee846308be11042308005026e00b41e9847b122a4a640c4818300c6030c3d483f923fe191430384d90cf21474364822d247e137c08781e302d60e1406a861a821f043c18b429d8846193a11bd11b046e08ec70342518dda1e720f1cf7d1f1e3a047228e0b1f0e240408d879d05a20a720eec005005a04dc99040f39cbe37740a98ed0810b0ba4722400583ba00b40518005010a118422f927900c6088410d851d23fd02168cd9278800b028c016825108c2117c07982510146118401684bb088207741e986450d86136432d867901e24ef40a785870b7e00440428429000907760518a7f014600b41d6825108be11841e987b903ba078c1b5867908410dae26c80a283c7172c2c641dd805a0f4c05182870a820c341d687b909aa112c230844108be122c03e84d902fa0dd424484df008e196c33c81e3065a181c136821b05f2147471d856100c607040ee9361205a517c2d382d90b7623941b545539382))) (q (q (ReplayFast.packedGroup 6 0x4f7c97f83de85e71524165833505e50d76165835c877b0ef41658b6a86bb0cd41ae43fd83620cd413782c5274d0f9e5da846e879b16cc1c887510f220ff43a18528877b0b4c4be42598b8209621c2c7e718f10dde18888a483fb166421d93c10f424214876400d828200320f3c85d03ce0bb20dac1fd03690036197800c828f0cbc0a3412b8c161922076c12b01d90dce31b843b10a9051e305814685e305043118333006a1ed482782f085231f9c58f41dd8e4207720c8c19112a1051e1398147193509a63f38c06838714d466d41918e4a1232083d06d0fbe1adc96540f981f2138c08341478e0a47cc23e87130e11041e07589b513a627c408389ef0c4e1ecc3c6908528562782083c0f90c8216f407589b513e2274c4f0942b08f2268a07ac331108903ae07c84e301f2070c0c88347219203e40e1819101d603d419385c5068e4514a11817304d2418a07ac0eb01f206441a391870c4e051c31382cb01ea2c446288ce916ea09bc1de40f58c4e0d1c1e681070eda1e443c280f50f6619e48968c16828f32b46558afb27962d7207acaeb189e4f2c5a540eb8c4e03dc07c81c303220d1c1c28373274a0b640758c6b0596135407b8147186503ae07c81c303220dcc9d282d9068e0e145ed84fd0c4e03ac07a9448828f10a421d86571ace3ebca1588db0b1e1daa07ac1ff274a0d1c3388675215e4bfca11842907aa0ddc09d814702c213341b8876b10761c2c07a93c503360b2c47b88db0c220c6c148437381f2070c0c883470c4e03dc1b98af309aa41ec16c8b5506360c9c9c34373a89216f427e86710cea4bfc98d887d20720dcc9a643858c8216f43138c47198630341e68239274a1c343e18b670a720e149ba92a1197d0f366618b0304c20cd431382cb188e10a4606841d1f424d647c1419181f2138c0c842f3a3ae177475b419185e6070c0c88cad177632ac65081410c4e0c444a8832f05961d0438f86f50bae32a429b872903ea2d741ae832927e106461798191079a2f645238ba507b6189c43f83e6879b0bcc0c8843b0282189c188850f09720f3462844b9828210ec25c8141065e00345fb450f887617a462744b987b612e20c8c62719863304623850f07221e4c3a98191181912e626790f10f650bce07c82f317763284271814118722544391876f08dd0bce07c84e301f2070c32085bd0c4e18c417984b90876173c5ec8ba50cd6180a2f4c3db244a133a2e7c14112a21c8c456876f27b112e65e48cc3188e0b2c139832f115a1f740d582bd0c3a1c5a179c6a10d8e10ec17985e915a50bce2e782f30e461dbc25c46c79792330c2b98b028d431e941888ba510e219ae5c9847984721db2179c141066207bc17984790e42159c1ed8c5104c21bfa2f4c43b0bd21c843b682f30c0742ec5d245e9820e1dc486c82f317b22e9411c8b928ae709cc165883284fb15cc13e45d7977632ac1458afa846709bc11942f185e24ff22e7c9030c0509f60a093670bd1070e07c827d068e189c0e18cad19e2330c3358ce90b9e461c5ba45cf89f2194c21d858f2741070e07c827d068e1b1c0e18ced230e189c2a484f9198e195c658843b0b9e2de20e1c6c70c4e03e413e834709c6165c30581c3230e175a0e1c7b70faa1f4c3c8877303861a82363c0f904fa19ae1a38d388c3b08e460643bd8c7e06c419a90d70a510eb6162872e84fb03e41d68bdd09c6331c0a083bd04f90eb607c861d0692523431383ad0b2e182c3358bbb17922c6499b466b89c6189c69c86c68bd319943e690ad0282133426585770bd219aa363c5970c1619943e686f50faa1e443e9850f0d424bac380461d81f2523430e8bbb17b22f242cb88cd266d187631383ad0c4e182c2cb86650f9a42b437a82730c391a862cb860b0a1e32ac58c8c4e8cf32bec3d98b0e8c3b180c0a091090cd62bec2bb92f68c07442458145d796ba2d9c58c8b4a8a6f1dcc0e1c54926e903e607c81c2870b0b2c18d86110ed103e61c280f9085f0c9c3d840f981f2332460f8cb319f233cc2cc91c323550c261ed905b285509f66588cc713e63152083c43b285643b45fb40f9870a14dc07c82a126e503e607c83850a6e32b45ae832703f209bc2d285ab214a0cdc16286ad0fc2097c130871504522bec436807d068651ba07cc0f9198610ec60c8af7085e43b207cc5ab0c6e14dc1c2865f064e07e42d285d7020e03e421d90790f2a4eac3f1813b0aee0f6c381887d0e0e508c184832d04da09f489386030c3a21dc5648b4b04c2090441381b116e5180e2d58b5511462bca07cc5ab18e22d9c46280f906360cdc1a18e528baf0e1418b85368adf16946664537870a156ca2e86390d4e0e1429b834309b20cdc7ef4537906e14dc8588cf116f2228c5894537906e231466142398b3208e21c2c38517be2eec31b8bd90b561a1c3ef908510e10e161c287e70c4d14768cf846b23d5143e6508cc10f66311a25ccb0315f62bac246c14113e512062a488d4870b12ec31340eb81d600044f880eb070a12341a3887d01d600046568cc30876189c318849f0276138c62883db099e1dac3ae877309020e3c1c88ce90b7a190429b85410596175a246c0eb0002138c6288cad198610ec5ec8141079b0f6c1e6446195a62cbc6a48a46879b133c1dec77121b225421c2c0eb070a0d1c1de88dd0002189c0fc830b04da) (ReplayFast.packedGroup 6 0x13963138b7b0fce2cba249c493095112e64258e6e892723e44338155092512b674482b91ed112a67638e5502a6374a0cfc58b033d123631c8be0872b0e543544473866e3222218c09908e5109e12981f5271247c21fec5050d150a7614e85a087bb3a9c0aa8e3086bf0c6c1af43c3891a3a2a1cac4e100e10c1621388da842f0f0c218407180e203aa06ac2d91d5e3c341de814105962cca038c0d509c60c1410b8071072a0d1c0ba83dd05b23abc2548f0c872b035427183fd042e4324182821700e20f741978f24860b03ac18280d507fa085c03884e302c20e5418692a7095a0c9c1ee44ad895a179c3e78777084e13c2256cedb09523ed2182c0d5072a085c03884e302c205ac18283dd06223b2c7cf84a982820ef21fec4ad01f212a4038821701aa138c195834721be0b6478683fd077a0fe4307942b228e159a256c4a9042e47940388b6d16c603e406a84e316a250ac856877523062e1a254c0f900e2085c06a84d909c601a42138ff088e707e42d2819904121642237c37705ed0ff61658b60842f03ac03880d509c61a5c3558217061a0c441ee833905b210a421388f687bb2cc45958b270c1e2cb210bc0d50d56138c07580710852109c0cf81610d5601c407580d509c610a4213819f254e19242568621072a2adc34b868f0cba0f7453f8fd71afe0d6410b8f8d042a14521eec6ab00e203ac06a84e30852109c0cf92a70c9212b431083950d2e1a4c347865d07ba35d4338821707f9109e4808b4c87fb193c72a8ec7019e054c9b08dd287f30b2c5a743dd9e2e0e540b28f9b1f7e0adc74541198d9204641ac878086e7054c72b43658eae0bda141ce511d86054c6e74217825e450a08cce3d1b82054c758407181d6046403882170852188c141839506e5085e0388119042e0c6c2148623033e0e541628ab6833f3cd433a8f1280e304641b2842900e20e540cf871b06e70b147d8407188523ce438d82d3094e3c340388f3e86cb046410b831b01aa10a41b28395033e0dcc38d8675058a3e621b9c3950852067c38d82c51f5d0d96214831b07ba0dcc33a8f1306ca3c521eec31b000201c432382f686e710a479a8f3b06cb129c38d42838852188c79c4217823203e4214831b09b2085c141832b1f96188c2c78364850703e408c821709b210a406a83470506302465c8623188616642d68ff11e6a1b94349816904be09848318afe8507085c07c84d9023210a41b2858f05050d966258c6306ee2ff210bc0f909b2046421482170c460a0e3558ff080d301a49aa421781f213648e787cd0fa61dcc30b81190636400416c826f058a18fc6b5843b1822085c624411989c6035608c80d505062d945c5831f17162d1c4308b6e8507035408c80f906360dcc6538cbd239e185c3ec86bb04fa2f1c6058cbd042e3114162813f06ca0a0c5804373823203e406a831b06e6473c3eb86b9230612e21b9c0d50232337407c8c2f06ee342a09fc3352045035608c86a101aa04fc18f8373167a48343e683d598ba2bda09fcb45027e2db206ac6a102322d8c5ad831f01a90d7e188831f1669046608c80ea835b18f40d6433982c205ac43e42b380a231020d6c5b507f9067e31883d481f70c4407d413d8c5a0b4c13883331ae61be208cc119027a2e145b78b6506ee2d1a09ec119033e06b465d8cd7185244043b890ad0d761dd418d84f107f204f458e82c5066a0d7a09ec92708e60d0c09e41ad863604640cf81ad06722c04605859908460cd4159433991da11cc1a1813d09c906b618d8119035a0ce41bb8ae904c218fc16283650e5a1dcca578c2c86ef108c62c43399616304c2cc8423284e0aca0d6c19f08e60d0c0ff84e50b8e4194292813d864e11ba08cc19f0d4204f45af8b5b0b5604645a481ad158a0ce43458505167506b6832825f167616641b0413d8d4204f45b48b41027f44043b787e515ed04f635085ab23321f8c3f287030d7219e41bb85a727562efc27784f1027e04f42bb83dd094a12a4213887310de2b0c19c8261035a09021bbd1990fc61e142d58ac704c20dda33cd1990fca1ae43f187850b561a840cf8679177e460c5a146798b561394832825f06ef51c459e436188461b920cfc19f06c22d945e38ca7063619e21b0c19f06c22d7c5e08ca3063603ea1b0c19f0b561a845958b5b06221f3c3ef868c8233107c27887770eea421408c42b190ca4d520cfc377033e2e1459b8b4716de0c4421187cf214d067e1bb819f06ee0c6c363837706c20c6c2728701084613c43bd87770e3a1f3c1588b0a8e030c6c33c8c1286ef1a841bb43d5a89a52ba0cfcbed173e067c21190cc85634e643a3859908464f7c1ea83ed01221e140fa85a528e222bc12f82b08dcb244c27846c799ae19e60a086788d430c6c0874679865e0b149f1466b98562f9a1bbc67906ee2cc43358b248cf32da459e866b8a0a4662324cfc91fdd188e3118bf5084630fa311c41f244518760008fee8c07107ca2a45e99fca11fc74b45d78a92407c83a881e8b9f107c27b456785ee10dc5bf436b993225843de856728f10cfe2a0838f287a291a177c33f06d60bba2c7c41b184d14de2a488628a6b1844434450f8c5a182c227426984d22e3a27ec7e7179912e66168cdb10c23432148c29115b9067e62e90ad033e2e7a246c2b91ed511f68648175247d11e616c805e88df)) (q (ReplayFast.packedGroup 6 0x91c1958099073201dc00f82d90b8611ac24d85a500d2060c091820f03465194a33840d22d6043a091c06903060d2c02f401f80ee0e6422e832b08d6123c24d85a500d2060c27481af003e086c1a6946724ae0c142ab914105ed007e1cc8077091e117424d806909d206bc19586770b4a02641238183003e07d4207834f024605bc7fe8304803f01a41a8839900ee123c22e849b09d206bc235832b0cee060c00f8ffd06ca05b2116c39900ee0cac33b85a50132091c2148409080247bc49081a30852123c24d80690306219426a914308d61174a33801f0d3611e200fc0690306007c27481af0609045e0348183111a189c1168a591b563c141f48ebe821f16d428340cda286039c029837880ef01a4195839b00fa08542d28099048e060c066837500ee16149b08061249a099c79c8f0d01aa103426e825b022e4564087426780d2060c1a7805e80ef091c1cd832b013216940668069042a060c10680770b8a170c34e8eff1e723c9430d826710fd01de1cd8247065602642d280cd00d2060c27593df1e720d44792807710ea108c2c08a6281ab035448d439b872a01a40c19102873301a4454439580d2052a1b2d0e700bd0d6678d86011c710336066842908124d82124c40910f5040e0309142804b040c029839b0049047641c83a31091007e03482f7157618b408e401b8036007c12441c983922a7a1a6c06300ce35a218ac31514950016002800086731de478a417982f23c6a18ac141152d0c162ab8456844308843c4936085f314cc1c542838332082420b426582b21b220d7c39f060505be17b8abb0fce292208ec0691576288c51883151491043e7958e391bfe39e48b383b91e6101a616c806881e73af472481551f2d03561698304813f00b4096406982de035419c806880e30aec7b3406980e2138403484e50c4e15ac08784ba80d30e540b7807109c2137c06a816b2196027c97c9045025e01a4079811d27723ed4728942d18d90476246910e81e72ee42b38fa880d3411409785a50cfa01a410a8bf3006e03ca04fc39502de01c427080d502d605940b490cb08f604749dc8f7d1d863a1c7d48e0f01be0cd405b8079013e1b5c376879d00b639442348fdc823b05bc2d2839500e2138426f80d502d605a408e81af061a215c19b8639077906be48c8427066e101c7e0411d82de02642d2839500e2138426f80d50566144c261816b02ca05a4865865b0882188433e811d04ca032404d81af111618ac3034265810a0a0c1ac80f2835f188422080990b4a144c261865b01924a6410d809b26c211d400e801b11160e1c998904b0dee0c0c1298541066e06bca40411d825e4bf48ec801f024606dc19b873081ab05bc1ca847d072a05bc03884e109be047423080d482f717f433e903081ab05ec78681792772043c06a417b842a169433e848d1e1905e6a008eae823b0e64345807102de196c1ca81791a8a017c0bd817505f2011c1328f43220619dc817811d1dfd05e60b7868b013216941cc807109be138432d839500be05e40ba834d1e86440c0fa86770be211a4113864f0606406421486a106ca16ea1ccc39502de11f41ca86e10d1601c426f816f072a3d0c78686770a2a3ce41b2c3f911fa107c1b280d48493040c0bbc061013505be0bb807109c20594363817702ca05bc24d84d9049105de0bb839500e2138426f8399061a08541f280cf2196062409785a105050f961cc807109c21b1a1ccc07109be05dc1ca847b07ca4a740678513219605a40b5822f03120e64346812f1cb23a347088fcd1d961e7405c86da87cb0e541f244618276118478643bda7720ef41fc94870acd05de36984c3072a01c427084df219605a40b2816b0df20c3419582010b420e2c74381771ecd1be61ca868d1d1a3e7c15b8fc08db7407469146d3872a01c4270812d0d8f01c4186839509be168478646a1872a3c32346d23b06bd1a2e1ca812c8cf34d4c2fe460182aa3aba2fec8d31e3517de7328edd02aa3f422f7c6791f1d16d60de81bf00ce2242234c65b247a11a424785ef0b69047624d83951d5e3cc473c8f0d1b7a1a2c08e80df03a2009c79f885b1e790b5675782d51bfd17c62f885fd0bee180422094068d170e542478f42846f08dc7c28f5f047e382a33ccf891c163e1c36d8eb88ca33a6c7bb82b91f71193e24a902f01ce064a323c65b0132188e0659360891b0ef49dc83f9091a159a0acc62302ae056471446239b4205546d545e78a62327a23bc44108ed16d62448650856b23d415a8e8485230a4459145a7819a4d82292cf9b1d82055c6e64461a77218e429241af877a4ee41fc852502820cdc0d784612482106c1658b9a8b1f163c6d845a1877a4ee41fc81331c8512b6256833b866e0cec19a87c715bd101e2038311063606bc59b458f82ae3a82203c31b0622101c59b901b165112b62568f968b170c6c182456b86365212106c20d044216420cbd3ad03fe094c12c819686e737541b98ec88acf0b141658b58824707d409182268a4b0ef49dc83e707f10a767d28e9105723dc201bc87f06660a72005cf35006e37f411d8f2d1c6a3cec00580290da50fe616283f8842f031c10b45158f724c8c44084d510ca006408188a6824747c482482528243048c090440796b22e245998b6b10be15aa10bc407042d141676681571bb1048678381211c65) (ReplayFast.packedGroup 6 0x4aa400e8083010204bc96482ab04160e1c302869308ea13542fb408f83f6197415882b30986475410482230332023c0d091f104aa20740db91ad04ca1364a2f868f084a124c43f831102310996292829d06aa0f0a12ac65d09860a8426a8265025e0a8c12a81050d1e4bbc32842659b861d641ab837283f7197428982a125f2523c822929d025e171415382ab034e0844102860504ca4a3423a84d50eb20d541b940f383f60d6c079439b86761e021ccc1b7095907ee71f81551d65055e19d81fb02ae369c15c8dbe82af055c1ad8eb283f737240ab8ebc839f18e431f89de829307ec2c6400381720fcc00140f1839e3d4a045c08b01e205221cac39111650e361508762870b06841544379870a2ec21bac7c713010836106898686e3260419b921286cb0b7c3cb435f86223a8a0efc06303be1f421a8c67906b10d364b4895b12a64744a4f895c8697252c0a3893e82cf276c4e181671319026628589e280cf02640334077813201da06ac09901a90cce04c862281db0264076430781321d9a0c9c09903250c1604c86c285fb02649b041a38132068a177c09927790b6e04c892e8497026412542d58132458a168c09908a9081604c8204859f02643aa424d81320932045c09901150afe04c90ae855b02643c7429f813249aa078c09901e1099e04c916e84af026428d425581324ac2123c0990df908b604c902e844302642c8421f8132181a10ec1b11ddd079e0f382f68437413c886420f8b2e167c4d4420d8fce26aa103d1511561079e27e8cd683c3493c8a741cba126164a0e4c6f3139d06d649a831d129906be2d585b71375067e18f93ce82f70264106413d861e04f20bcc06303cd05de2dc82ee81470c9c05141158b5e04520b7c5c1036905b68378be50fb504e61d78452824718cc15f41218b320b6a08bc2550ef904561989050821f1084313409999f6364c04c84d882130ccc4cb410383c22534189893681ef01a40c140ef80ae0144219407f8c4e03dc03f40e7829649dc79940e18dd2016a02cc0590391029e30585d680e3029c15b807081ab0a8444240cd88c612f204fc01b06521aac04f40a5822a513a04fc0a5013d02be09c92ad05bd027e04f82151e86060ca44816b0bc5027e052809f003602bc1078f4303064114a47812f055a17e49a1929c815f027c00d8f432196060c261816502d205ac26290df01c20a7c0de8650813f027c052c01b0652136204fc0a51e86432c04f40a580360ca405284d91e86060c0b580e1053e178a052c01b0652136400d90cb06520b4204fd045025e0382033c5ff01de458a00dc01b0132009200dc00b00360094033809f014748ec34b923e813f002c00d838d0049019e0128327001500b60c182d900ce3c3200dc01b0016197c0348025005a48bc193809f014619b434780f0814716943bf409f801610bc012402d804a169400583270d061a042f98e1527d1009626c802c8037006c034818305b2019c784802514fe060c7864077821211b48a14067858a0b2c51940258b1e3c0200dc00b00d2060c00d85830bea35040518b8105f629fc34f401b8016197c034802500ce006c33686710d521a3c34992268037019c03b80690306002c00d87a709d617f40bd9035206615fc04f401b80ce01dc03480250306002c32f8301014a1a6c00d806903061884303845d0bf90296005830100ce01dc034802526fa44540c1865f09d613a42fe817b01c640d4818846d0af62194821902f043d01de005832700cf1364012c0690306002c03380af20625124012406780160bf417d93e9005b01a40c180258d563d0a00dd0310bf9002e03481830016033400d810f0cb61694012802d0d521a4c347926b00ce05dc08440678cb61884081936080670484781402d821e1694005877e804b043c32d801b00160e540348183014a03543368077021e0e5400580690306029406a866d0036196c23586a90d2e1a4c34782d901ce450c033805300c221940cf8123022e162c1f08025005a4a0c90c93e504ae0f7a012c5a504520824141803303ee00941e341238b4a196c6f685de822f01a40c1811700b23a8c1f88db31bf23c448ed412185723baa087c6ab00d2002c1af805f83063c6a00dc00b00d2060c066800b072a01a40c182790036196c2d2805f021e1a5c349862305b201a40c182ce821f1aa402f401b80160e5403486ab003503561ca800b00d2060c0bc40cd81320d7c69a405f80160e54034801b83060d62005c2470656026400d866f0016017c03bd4070d1e1aa202fc32b003619d41ca806903060c1c10a86a90d2e01a40c182d907a5002e195801b0d52002c16c849b0d2e19d403481831e1239d415b8f208017006c3548693065619bc33a85a50132091c1ca806903060c1c106926b001613741b884768017091c19580990b4a006c349806903060e5433a83070b4e085477d820d00fa086c34b84e704421034926825b0242072c0058f2080370e6400d84d4803f190c273401b845a006c16c806903063c3406a8f38803701dc1cc832b0cee026412380690306007c2e182d9019a085400d87e9041a0f7c02f80e6819b091c1958099073219dc03b801f05b211ac2d280690306043c10e8413081e07dc10380cd00bf1a6c02f410f86560e6403b846b045a123c24d839500d2060c08793df081a3ce48ac82d4821f)))) (q (q (q (ReplayFast.packedGroup 6 0x16645d392e727f104662cc85af04c20d8202cca3300d22602018c46b03ad00b609b8183005a24dc19788871292249426e8429006100b60b7802d030604dc08c84dd00fe10a402c817b061a0c441ee8a391476292414a85990b5a2364372417b813e3c4a08cc34f17063a9444a81190622290451c83fd149100c678e86971e7100b60188137005a19d4354801b09ba10a40c18059126e24d41878f1281cb060c786894b05a624d2018c0e5006204dc04f888681cb188433f8031a93200c434b85e4806318843218031013e1a4c33984dd026e188403f84410cb6039414c80c1000a1302072c88b10d6060c321844103660f8c002817b034646c40728192806300c433d41b385b21d247844137814610ba087c13702de13840d98c5f001218844fb9021021d06f6102816e836705bc36080f8830f0c949c785a5230e4f3488a824682df2a7c4a1816f0cba2a44313889d0036027c0c38275271e45143e48a1f05e62a7490282ed150e15040fe8a58830f250c04f816f1486052c446832f06223b2c34b8ec482df2a7c4a18aa50b56428c19b87df0e3a05bc5218311111a46fa0b7c16f143e07fc32f8a9f154a16ac85187df0d6e1f8438a8943030e28bc94886ad16ee2a8c12f81ab064e10c403e81b309d5061e9e6813b153e2a942d590a30fbe4214548901114b105be54f8aa50b56250c117826106a61ab48c38a2e826f03e44a140a98152383c05fc05300aa0b7a054c04300820822050c16b030d021613580379dfe00dc0c1406b8a5610441d340379dfe30f4740816b1f0a0a0c035847b187a3a040b0816b1f0a05a41348085098a0284011820102de02a41d48f8908fe3e4422d80371f1d0286134816b02d20e2a042c269036e05840b5820102d63e1413481bd21be0cea035c1611d7205a47058079187a3a0406f816b1f0a04dc7c8805b0dde1b640428f8f017e497c9288d2301423e247af822f07e201ac0b08eb9187a3a0406f81371f22016c37786d902d2382c0428f8f017e05ac7c2807924a23d7c691822f04a109560348a0c84a33e5470f92851e9502160b08eb9026e02147c84137987a3a040b0816b1f0a05a4134813705460944068828884a305840b482a31d7230f474082691f1e09640228487263a37141288f8707d203ca128c48704aa12fc36b82511c8909660b48f8f017e30f474081611c163e242f78265075e0ee412c42a3879e0f2c1e285ee8513238c141c2bb1ebd021661e8e8101be016c37586df01a204ec24f851319de0214722928911761142134c4c31dfd09960b483f684b311c4722415f88164d1a042c7b9010903a6074815f234509566a591751c1602fc1f892548447100c8ba421981b211941449154842305046b2420b8b8e170429642099c0e0ae46f8419d84320cca03fc4410c420b3a004c8cf04162ecc0048c8900fe29e44e3834700d20824075407f84222bcc03f8261190501fe6438c030c4e182c03f8c350cc901fe643862704162ecc1088af30faa1f643c286bb06ba0c745aa850b18fe4e74641400994f206741058bb304ea0a8453c821115e616e446780f90446321c1928639068241ac63887df210a01fc004864502760abc1569285086a425426783db186501fe1088af304162ecc1a085b90c7241ac3f187911902444c285807e844729e41058bb30c72271c034821115e6142c63f86132469084610889c700d229e2108c20b176609d41088c89228a027c4e3421184162ecc10886850d4a135c53c834308e63f7a108c20b17664e94226420b8416322464190a50fbe1c744e3895118e1082e1028a7883bb0c4c0f784d10bb2177430481dc8413190c223420589c203e20cec069138d066627087c682b313b43bd87770f0a4214a1d925881e7301c52a80f3181609a44cf806902b252c426c415980d21cf460486a5063e027c7e84119984a3c92079c0f314a9045e119872c81e7267c03480f323762e3a079cc0501e60c442b98ae281e703cc2e2834905960cbc2d2899f00d20c441948f0f1f2e523c97d40f39812045c57185c506920cbc079411798120c4c2b98c0481e70c4c30582cb0c6609cc8f987130e5607d486882bc8107259c04087c712a502064af92f112b6259c4b2895d02a22552024c08100d205ac0b091d505620acc261851302ca05a40248117010605640ce80f3026a4764111819907c20a0c0d381a1054615f4102833b02310816150881d11f611d20abd45f09b103ce0ce91d501e64764111928502ad03ce0ce91d5025e0cec07941598566081403441178562045ca479045025e0a9c108850506aa056208bc2b30986144c8ea8117041203248ec812f11f20be443381fb02aa3b32104d1d5044614140d0838b03f5045e15984c30a26475409a91d9033214148f8833a80930204034816b02c2475415882b30986144c0b2816904160994024813523b2088c1518254809308240fa8117009209648c281ba84cb0ac48ea948f208a04bc153821104ab1e0401b84a884170204034816b02c20acc0b2816904160816a479045253a04bc2e382a7055617fc416820484170acc261851323aa0674104813523b2088c151839a84130e6413b838483f7094c19d411989aa1bea040c06902d605840b2816909c60202047c60508ba0aaa041c31110fd020632e82b30986144c15081fb011e032494c809b23b2) (ReplayFast.packedGroup 6 0x1aa2021c7fb128100ae01589390b3e010c95a8936808724e4285815b128900ae3308935036a473200bc017005625340da807b0205005e015894d002e010c03dc2750646142c8a28945010625249cf894a8087252c49a802b129a185c03d87d30ee6010ca1691e8808724d403d826f008501ee015921d1299010e49e893505a600ac4a686170fa61c2c3b9828d033625249b885410a9e247c4a24017926e01ec021802b126a0cac49b801705b21a5c96c407b80562534321834a8087252c32e82a10086087c21a802b0b622532021c941005625343f587ef04da22e449c859f1296487430581470b621f4c9d89173087a10fc38a877300f607cc35787090246439200bc04302de00ac4a684dd127e250449c801710c244bc49a81030c26142c4a240a98c160daa045c7730479010e0158939127605bc26c842921d100ae4a4865d02de010c4a585a5015224f4310802b094e24fc3218693011600b2015c0430d1e05bc4a58925127200ac05f89470f0a14da015c16f00861a4c4a58925127202fc11c893b09ba00ac4a040bfa6de05ba054c94b1a36010ea2f82d901c9010616c924706520bf41144025804a010c3ec86bb027d009602080a908960c7450c816f00861f4c3b993752002150452a802514b6152452e4025858e0a04a0881ab004902a631982c714a6010c8a98508802300440a440a180220e4a046c0110405021600881e480eb00442f6406d8022051202bc01101190156008882680a700441ef405180222072022c01100d9010614082d9058e010426d86ab1f7101060b791c50fa61dcc29a84a7008201440228a8880a305bc8e287d30ee64dd429a84a70a9e2a2a020d1c50fa61dcc9ba8541058e011402092011042081c8e287d30ee64dd42a09201154e0c7416386330a121f3462e8281004a148485184dd155d01060b7826f058e167c022831d0d9e47143e9870b0c220a3408e87730c6614249ba87d50e8e194c14080510c5e0f5c0c2942f0e7620f455384f923ea16cca01804101ba0db403a818d03161ad2028d1c50fa61dcc9ba8541058e18cc2848281008206aca088a2326fe2882022c625238a1f4c18e85a32775010e18e921c80830c74012c61104de11ec31986670fa61c2c38a828f058200944154033808223cc0194041897239c201fc65d0c86099c26b402f8596276a00bc617225e0c7433387d30ee6400452f40159aca13341ec80f280270b2c7ed81e11f45004615980110026021403481571e86004e354805300a2062434b8011010a01a40298051007e010402a8057289e461c4174011810a0044075805300a2210c4188181002600540008697108e027c05f84a70bc1004e00884e9010a00440758bdb107e004c00b8828802702140778013008a00fc24c809f0efd005e0088831108603bc022802e802b0044274401389b2021400880eb108620c407782e100020944211882480230acc077808500a601440228013002200fc020805500ae005400b8bdb1182010c0a7944f1086211c41f8835104615240a084d30411010e029805100aa015c00b88c117b60acc0fe84e10086210c423883f103615240d88eec802f1aa400ac085013e0acc00b825904ba137c042805300a2015402b80a1015200544178358815300fc04280a901de01144918897117e0c647e683f31f8d0286159801704b209740508626802b0acc00b825904ba00542708246802b014c0098085020a096400a86291b1a0c647e8401588820114159801704b2097426f8085008204b41818f1b0632005452380a711350976042884d10460c6478d4259802e0964150805300a2011402180130082015402b865f04ea0974082932f0882157c167855b10862134423883f109e165c305827f0a4e0aec84d425d802e0964029805506c909660128084802f13d490340158026004400a8017118e2c6c464850f1185095e2ad806884a3011402085e91fd903ae075816e848f091c498424f8b561652123c89f0fce24aa112c637231907f61a281fc825b190c096420989ba138441441fd8bf621e415f4199883e3fca096c4411a0102860cc888e810b08240508209010a205432d8051002a015412385a5017e07f4407812d044a09aa0fec811102607f404182f3101a2f6c35441fd841207f41c483430fe108960fa82250456093c0ce42478fe2091c3fe830d010a2054029805100aa015c19487f7058a0e241048bdb069220341458082848f021419388148413082400980110566053c9bd87f08413014c02881890fe24dec09d88071026082440c862d048e0f9c3ff424780860e9426f8083236a2012104cbdb09c2138c4068809100a1ffc31d84a7072902163f882091022198412380830d460212123c2470ffa201c40885970412206402183a521161ffa123c8110412206485287df0d6e4a443fc871d0fc61e142cb805100220c4c3f990cf101607ac2d1804b034e150404d942908910826408881317b6203410482f3010508264098bdb101a16a4021803f0b8a07d4a0a825d04be0d1424083130ff907f6021803f0b8a239c0fe87f0810b014402a822f04c202120fec05300a200fc020805500ae20bca2741d78b5a51d20a6c14d063e0c445f741b385960b1402c4117822e0d720d2c1a50652095a0d1c32f04e6333a0bcc17904d5064e1c1826682f7279c6b289da826f)) (q (ReplayFast.packedGroup 6 0x16002800f0cea198404288830852005c0ab8d871b0613540ad814f0241056e4f380851106276c88080f50ed9055e50886551b06055a002c00f0cea198404288830852005c6c38d83000a408465a8157a14a03d43f140058cc2005c33a830d000a192425390210291053e32184e1005a11041824149800e04de09084d4801f198400b8137001e00143df842911063fb401584a7028f13840034137826e003e354800e826f10a432d8883026e0b8c0a381ef010217142c485a522420b540158ed506920bac7eb41478cb210a404285ad110616644f38d7d0612157209bc7bf132d03d61eb85ad0b321d1c3a887850f360fb41fd823503ad03b609d812c810b26f4076855301da021421789be81db02144df88830b3203b4077897105b203d419683450106496417987a3046626e207ac32710fa10a486588f681db03b404189891106166492c87ab0d760cc413082cb06c503b64c48883085226d401584e1069226c400084a7065e3f52042c883136605b44e0808501ca26c2042d101225e1db430b86130e8e25c44db93b7268900be26f802a802f043c4fa400793b2001c01d80f4800f276c01d89df002200ec4ef8633000e276432089d70a9226c407981370d1e517c4ba400793a627644d8841f0076277c4c680070b8a07d42d281670c420cbc017865d0852005c1a48fa1249e010416c80ed248e02141408e8f01b6396a003c9db01060bcc00389d681eb276c4ee89df0c1603d43e987150ee6051c4c6802f26e209cc19786332812150415e922d13ad051e4ee80f50fa61dcc305802f0a7250244ea89d70a1619044ba83ad0d56072a07ac597252243844ba830d062626341c1850b228a27549cf80828023138c0154007866a08bc400880313a627440798599000e16f4320865d010609842d7826303de03d44ba86ff13ba1f0c19485a5005e069431982730a724e9c4ea81ab16e2467c29f801122e9051685292f30fbd04b608e8123864e21f41a3856e823b0c9c05382d90ace047426a816316ae272418d8f9a823b029c08e83270b4a140c26a8a090ada17cc9f4834703f24f149c781df035104762d2832709aa1d6a053c0ef2961010e03489e48017002c02184e11491010e005804309c62922021c00b1752002c5e080a70eee421402140a780160bdc0de84a7201d010e8808bcc8017002c0de8bcf14960ddc2708bc28017047405386ab0d2e1a3c0de85c50cba1694091847b094e0544000800b05420ca416d92fb033a263c02183388017002c4b64123814e1aac2c485a5023a06f421186970d1e171432e8d1b0246027c00d92fb20f613c412f819d09aa1dec9f281210f0a069c2e9854f1779048e4b6898d0326262a08ec0a70d560a04005811d131a048468d898a823b0a0400581bd02a2263a06ec0f902dd029e053812301ba0d2427190df148e0814253847b10fe10a430e8bd910fe2ea43878bcc81bb037408e412b8596129c78680af1e7d037606e945f0035048e0918bab09c6292a091c3f102550476053811d025a2f440918ba31792182c25390c4823b04b409180a7226204745ee412d824604ae5d58bcf014e11ec3138415148e19049a184e68247138c52584e3149a048c89880a68247138c52040a7814e048c2708a4d0306048426a8f42824726345dd8bc3014e2f145e08a3f0692138c04f90df174210a448c8a470aae2ef42a28198814f029c5e184e11495029e05384e109ba05bc8e287d70d72057451d40a7977628fc1a484e321be2e8452380a7178104762ac84f7175904165688105159e2b4c21d8adb094e18c4277866b142e1ddc56f90852176138c5664105820a047456f412189c2052c016410582422b642d58adb11261f8c568810515ba2b6c5698785194a2b540098aca82432b640918adb02421f8c967412195b615240908ad282472b4c56d8ad908f62b5c2a092cf0fc604863c292d5159504762708a16820b2b4c56c859715b6182c56886630faa1f343c28c5d259e2b7c08284dd1599041630588bd014e0cfc40f405583ee4f5a008c10500220152082c5bf0f59014e02993de800f166421192590f42421413085af07b2048487684cd03da07c421e843f000d040e2d5842324810396270801680f71e8c3b98538808701240c1401387b2108c457400998f2004c63e8a7709c20022009c379138a31e40218c7d00262bc403d850b18e64e8c63b404381ca01ea009c9c514ee01a49df832300d1002600486190206041402180131761040e30c8c7b0c1647a43de86b70205002663b80090c3231a42718c3105ae31cc08e8541287a45d489c8c7b0c162f8a08ecc3118ee002430c8c690c62047463d812b25ce207a08ec00918ee30c420f8619000204141a4804317620cbc1658fa31fb63f549239210802731e463b84e100020d2463a8549065e004a021d3a50085041663b8af104c231e400484e309c230c4634861905ae31cc4e28009083e006c279877b0f0a17ac2e9410398020dfc89940ef8542461ca2f8347030d03968c3834714ed01ee0348a76808701a44e2402b9292010c4a6802b0f9a317400b90a5129d010e00b894f00f624d406e808301de24dc072813b008624e2077c271061e05da072c35310f9037606e8017110d037600b832727fe25144a48327002e253c19b85a503fe480c4a540bf8fc22bda03dd45f002e) (ReplayFast.packedGroup 6 0xc60108e8d0046396406c811b004e03f4373876500063f3c02684b71e36070416691ad1f3d009e0018fcf0946189a001c031004e3f3478d80571c22000c020405782d24c32020c2c9015e3e7a018c0310102009c7e680211d1a008c72c80d9023600e402083af076a3f1c7e2848700ae12f2018c0311e35010601482850d8a006c371931e8063009c7e680b30172510c0b48e108007008474680231cb2036408d847b090e04347e386ef075e000a013c9151e35008e78d802319de3f32011c0311e36010476580730166033c06180c9006e38446eb802701323f3c1dd80ab07e20fcc7e391751f8a008c37586cb012d008e01880411d9601cc0598f1b019e00dc0618e110192375c01380991f9e0eec05583f100ca0fcc7e383a100460084746806301be016c02e8d23244208bc0db8f6c80bb3c6c03980c91bae00c40208ecb0166033c01b80c31c22009c04c8fcf077602ac1f883f31f8e45d47e283e900ca0e841b385cb0dae1b5439986cb00ba025425080ea8157008474680df24aa1b5c376935d1e7a074c0e28fc7013b3f4c8208f6c813301cc03282871fa101de0788fd280e7243478d40419e36058478d80e3234249f407340319e36060c78d81611d9601047e38fd1092a12440108e8d01be00c47e280731f9e0edc23d8f1b025e35dc03b82a1060e016c1168f530dde0a547cf80ab08c9010676580410103112c04c404180623f141b480211d1a037c0398fcf076e047c23d8f1b00b612c402086eb0dde1bc439b87390eca01741c0809d096615141f8841b1fa63f34068921080e71ea404040319e3600c423383cb025e131a018c0311bae3f3c23d8f1b017a01cc6838eca80e73c6c0108e8d025e037c039805b0dde1b6406b9124817b3f3c7e68fd1077611ac05e40d79e3604bc0b4816b1c223f0405a879924a208ec7b68f81019e076447183c107923f1c9228fcc817b00847468f1b26f23b2c06f80271f9e047c23d812f00723f3405e805b0dde1b140e082df008d00c678d80311fa102ee1118fc4813313547e840819aee1224126405788be3f4201ec4591d95008678d816502223c6c0b28021007a375c05e817f1f9900860108dd7007b02ec78d402181323e7c7e7812501d203d47658f1b0252059402b8fc7092e020494581270042035c72c927b1f9a043c03d83e91f8a00f40238284821f112c98a946c80af03a4765802701323e7c7e780f500ae1064366813080af03a4765807301ea02647cf8f1b025205940e881d50aea011c7c08fd3010a015c7e640e981d23c6a07acf1b02ca15d472c8ecb08b202ee06487ec81333c6c0b2924b00c64092042cfc528da1b42023cf9f039a011c7a940818776020493d8fcc809f047c23f8fc51fa60ecc0138039010a3e0405d84af054a1cd4393873f072e027428f85230a9a0fc47b68099009d02ee01c8fd31f8a11fc08f80851f02127c1d980bb0e7e1d842598b0d291e3c6a05dc0851f020ecc0138397013a147c29185450a8e0fc47b6920f01332cfc05a8e10810b0ecc01380bb03a61afc359920f0e6e1cfc2578545072d011e7cf8d77038e07440ea8f6d1f02092c7e9403d807a011c6a58fc681030ec41db8fc706de3f1203dc63524fd010679e855108fe0e5a016c36f080a14bc9608531032a0ffc1104017805a003c2214013805a005c4bc8617001e043c0f4899114f627da007c9f1021e005c313860b0d560b2c0078979075a4a440a280830fa627dc3b983452812437c4f7400f801e020c31382cb13e2461c285832d068a27b42a189f6801f189c4f88017273e142c4f6400591060214002800f008201ec5088013039101ee2d68599211a279c305862d176e0514647854f12ee02644c74041942616642d68a0f0c5a093c90d87e30f0a1f8438a83d70ea20fd41c787f513fe17342a48a070b9a15041308083009614ec19b93d11305004e0078a110c1602142cc801319224fe2009ca110a82153c50086250b46012c4c29291063a4eec3e9400f801e001450780851106010404080e513b6004c3a6908502ad004e2e283d70b5a0fd41c88a050c82004a020c55d0ca60f5c2d68599008228142bc839107ea1d3c3a5905f0f3e14a411885d0808319042de801384721db40ab400f885200140428883001e004c016c2050055004e32991c50faa210407a400f800a00ac10284e113ba05444f44005810a220c3308005001e0104214801700f6198400b814f02b6054400984d502c62722009c01313aa110403f864309c204840c1802d055a0c0416c88f68027198400b83d70b5a004c3b684cd0276058c015812d0291056e330801707ae16b44f188af0ef6180c9f9414f8cc2005c22586b109aa058c4f14041801e001404283d70b5a220c214804113fa22bc30640418cc2005c32d85ad0b32140c306878503ae173492c814f04be23a404081830b7a16940fa804111e1055e88089e6829f16b42cc81d70b9a496412f88e9010216f41a485a525f5003e0028661010a220c0078a11002e15bc4e6814f13fa525c3a3877b02b9053e1eb85ad115e1f8c852400f800a4ffc0428661002e003c0428661002e01ee03d8ca4801f22c45004005800a188430f80851106166400789fd139a279c1be933d23da1d12007c0050cee19bc30f82a1010a003c03d87f4801f220c4bd82d31f723fc492390e70859))) (q (q (ReplayFast.packedGroup 6 0x196c0a5800b04b6033413c82fd0136006408994b1065201d4956907b019a01740c1945f015e06e434a80328017052c0c1801b065201d400580231d52004c751400b80ea002c2744013894e0c4451f400b862a052c0c1801b0b4a0ca4a2f80750cb6004c00584a70672385434982fd248e1782005c0f30232002c0a08a8480ff1694194865b053e4c8c04d9247019623c203ac075003600ac270807e812f0d1c803407f812e01d403f409780ea006a03fc01700ae0074508833705ee040c4d54075a96201d483d807f09a901d683d8275026e52c2036c09705ed00f61a485c525f500ee1948513253a01d4a47812f0ba9008e01e82f6803b027400e84e3050201a401189b309c226c432b801d013a081480084a708761ef4842878b0ae21e0a011c01d013a081401184e100da40043de90850076007404e8205050201a4270806d20021f1435c860313c901b61f8809d050201a44ec800501e500ee1ed910d01da4bda011c0230502027403480a1132a00ec00390010f8a1ae40368603131101b604e84e3003900ee04e84e10039008e140809d00d2005c1698271003a0a0404e806900da18c480087bd0f761c74388911f01060d2416c832f007643bc96c8fa9021606ac33a802280db0b8c00e8281013a01a40a3403b865e1c2200ec0ab0c5a00745d383d50f750076055813d0502027403480ab003a00ec26f81ae80770a0404e8069002e02ac308803b000e129c8e5403b8502027403480ab05b216e4041834300d90076140809d00d2005c05580b3285a0074253803b13a204b409d87fb01e50076140809d00d202ac059942d0a8200740568a470a922652056c0ad09be0272059c62d1ffe1eec62e92be815b0a0404e812d05b202ac97a806d8d52499a00ec281013a06cc055862d0cb6191434387e10ee63ffc284849f003a04b408e86210882087c24e839d00d900769008281013a01a400e40ab8502027403481c9013a0a0403487c7062e266a050c281013a01a400b409d80560a0416c818305a60c6ca5440998d52000a04bc0051355025616583370a85021e3138a5f084600f455e8a971112429a01ec183007a025402c8329010d0256455803d830600ac3138a5f08460c9c05380590636000c78980950d52034c957803d252902560c1802b00063bcc3548261007a2892043c02b1496052c18a835e806b199c33485db0bba15a401a82f4810b0c4ca56400b80160412040c2770a96068415481db071901ee174801680ef268400289e4803b007403b829680f32a4c0a08a44803b007414b4077800a26ba039c335010501c651e943c80df107c278406b8a1600e2032c01b0055018e034805680bf23a471182f680bb4a7c153405b89be001a02bc02f00ae25b2017c05912fe016c4c18977005e25c40268c611309016e02689850c5a00bc4b8921b0fc21dcc4bf93730c3e14e44bd402f92ee00bc4ba843b009a26144b790ed210a1f7c1b84057809a0dd2027d0a5209a4ad2026c02b009a138c4b8404d87e225fc002896e808f26b40028a0a808b138c70940418b4a191a01ed3a5003500e6034819e806317fc06a402d8686065a014c31f04f9009e038873080470ad414e40219da2055472f401d800a0832009c8991529000e78d8003016635dc67a8e11017202d405b8fcd1bae3e0416885130491000e0148f9f0026000c7e7802709423c6c00e8e1100423a340118e5901b2523c01b805f02c205ac02d8ecb1f821bbc03c823b0d1100a678d80211d1a0adc93e8fc0804f3c6c0108e8d0046396406c811b005a000c7e780211d1a00c423f8fc708f6009c7e683bb0046396408d8029007235dc37186c5007a3e7c10c81c703a207547a98f6d1f023f4c0c785310bce01ac1098ff90486088201ec0211d1a00e40118e590052046c0018fcf004e3f341dd86e30d8a00c423f8fc708f63c6ca47803703a6071404e403180063f3c0108e8d0046396406c803101c21b72018c0211d1a008c72c811b01b23c6c016c0fd01fe0a0407b40278852007470880031f9e008474680231cb20fc40138403090a3f1a013c01300063f3c0118e5900423a3425284ab004e20aa00ec0031f9e00741d583bb02be3f3200ec02d1f8e00f47e68f1b02d2432c0618ecb003a0fc403e8dd7008200c400980031f9e008c72c80211d1a011406c811b005200e40a98285009a0d9c09c401d8186000c0108e8d00463964056926d003a01bc6eb8459010a010402680458382011c09a8044809b036408d80390aa9010606190a8807b000c7e780211d1a11fc01180c7081600f40b4926d02be375c1e483d128da013a01ec003004639640108e8d06a220ac215946c805b3c6c016841301864c9c0b48859015a37b46eb80b11d96021c10b80211d1a008c72c80d9023600e46bb8fcd0062082c110931509fe112c286851100ee0a12018c00300423a340118e5902363f14a3683e900f500b678d80231cb24c9c42c803c802700b423d80eb002500b600980031f9e008474680231cb2036401384b10026009c0018fcf00423a340118e5901b212d2013c0031f9e008c1dd83b7077e0ec47e68fc51fa63f1c1a880a11f3e00847468d77057200b47b640138046396401380211d1a004c14080da804f000c7e780211d1a008c72c80d9023600e423d847f1f8e009c07e86e3006205c469480bb1f99) (ReplayFast.packedGroup 6 0x16e0558049035a01b2029c5bd003d013e3b887d903c500d60058015212500be01a831d063e0c4c017838300620c349e69187009e02dc0ba88a8809f025c0514035863e001a00bd04f0069001e04d8017013a01bc00385970626013c02989af000a218402d802a80df001c189803111961f5c35c80a309c601bc00940a383060362050c31322120774a2b87230ede132204ec007007b021417b401183063c5a003c997000e00444ca4007932a00ac003803d040a266a01ec09d132e182c3e08aa0800f001c01e88b4800f265c4c4898f005600f44cd809d0152001c01e84e1133500f64cb862d013a182c227899480230044002809b062600f2008c0110136182c80f87c10179026e023801101a1023e84286b703c501660c180311e69007e00a801f0d3d002e321800b01b900968a990908017002c34d80250c16185c8c38058804b1a6c00586430bf2009417b901f0f9a42b40fc91870616006c09d817a804b1a6c00580250c5617e425391870366401c326830d2491002e05084e30d361a640128641019a037c04f82ff01ae029c04d80a3011e0f6c00540df8bf2025a06bc09f014e026c051808f0106146482e8436819b1a6c2fc945a81431a3c0128643030604ac0524063868e461c034400f813e003a012c643004a018c8dd80b280c7190c012806300d20282031c6430166009632180cd00c6035c0128a8c81af190c0668063063a07e42fc834709c601a44e8830b1362276c90e813b07b646ba031c0631455033632086430bf20c8c8a2827b01ae461c04b8691019a275c0c1821c81af0c7c06b40db802a000a06bd18706461a44001403d81b62e7c01e8b9901ae2bb45ca40d79736035c01e80db173e012c2a08bb71731035e06d8b9f007a182c31c8b251732165c2d580df01ae45e206fc0db066e2e7a06dca3901b62e42054c43b21761dac3ae80a924c210dc19f40db807a2e6c3058b9909c6165c5c684e1163203ca06bc321130d014e4f58015153601a4029831f01ad036600a8f4281af000c19181c280d709cc02a4001800201aa06ac0011a71011e0008046804b0004012403f800200fa068c0010915033e000814c819b00041a64039800200e2064c00105c9031e00082908187000429e40c180021eba05ec0010ac902ee00093d2817300049d940b780021a9a05ac001161102ce0008a8e815f000457f40ad800229ca055c001144d029e0008a0e814b000455e40a3800227a2050c00113b90276000899881370004503408f800226fa045c0011415022600084d680ff000454c407d80022a0203ac001158101c60008a4c80db000455a406780022c4a030c00115dd017e0008cb880bb000463140578002342a02ac00117d5014e0008cdc80a3000466a4049800228d2020c00114c100f60008b9c80770004556403380020caa018c00109b1008e0008ab8803b021c17b40199462142c554401580021aaa009c99d000a26ea005c3cd0ebe10da000c0750b4a002c00b80010306144c9518013002a279c4e889a1003a0134253832900760ac44f2803d0846020c1308f8a802b004c0008183001601d42d2801500ae0ca40778007007600f404184e300310056005801700ea00744ed846f1355004e00081830016005c03a81cf0046004ca588057003a276c508803108764404335813b0ede1724096810910a1004e005803313cd000600080130122002c00b80750b4a52c43c38057064e007400a80068047002c01989aa8003004c048800b002e01d42d2865b0046517c0778007002a129c02489a9134200042e7899d0b860bf402092471c2a1582024c0230026002c00b804913ca01dc21185c300fd0126005801700ea008c07780070026024400a84a70c62014ca2f807d087644043b5875d0056120c085944e802b279c4d582f70876166421187ca8027002c00b80750092004c0778057003a0bdc4ed89e706ee26aa009c049002604ec005807500a2279c4cb80150ee243640298057061e5012029c13b0016005c028807513ce00543b6874713560f642d2865b20f6135417b806d0002166421185c307d60b541bd810080a301d400580070276005c2d2801d009a41ec19484d500a2052c09d805502a2173c029899d0a3a170c033405589c601da029c01502a21dac04589a480a30074005804d20f613541948631002e01d406089e51352147400a89fb0ed61674161875d0a8201c402f40498016004c09d803100670074a5880568063002c03a89db13ce284419b82248027002c03a803109d2004c00394b100ae00744f389ab132e0b74508403180ea002c0518007004641ec26a80310106004400cc019002d00c6a2f868f0b4a0ca402a907b054201d432d858927ca050c10f8445011e01440298089014a139a011c00b00ae007401584e300d90066036807b00ee129c27b843b02b226ea009c56d02461352005c07501d600cc03e80190046002c00d85a50652518c83d84d528be0a8403a865b002652c40be868f0d260a7c17e805100c200c410f40338032006ca2f803311a2004e009801b28be0a842d294b10d1e1a4c16d40338032008c009800b003641ec26a945f06520a8403a85a50cb61174a58868f0d26138c1778307084a4c0c122822a8047006c70a945e8033006c19480490015004e053801a8017006c053818300360ca483d80750b4a)) (q (ReplayFast.packedGroup 6 0x9a000c00b000201a4003816102d6027c8ea809902d21aa42618081019e02f41c5862d04a608dc00b8107018d002e0008069000e05840b5809f23aa02643549045017a04bc19b8020800f00c406c4005800e001400d80150016001416c81b31e1a05840b58169098648ec7d48e0f00e608bc01688b7042a373a005c065000b156c000c0090002002c0028003001a28dc30b802f25221f4c385926903361dcc55f86f326fe4dc45418aaf0a82247a006c5ab0002165c017932b010d001600a8001000a002e005800d1496002c00680010012165c30591dd0fa61dcc9b885390a82012c522400d800200bc19180da80170004006800b065e47cc395806f0002408c516400b801a003c2d1919f034e00ac1bd8273065e0004017866722e2002c0a08a56801f00340008273065e0b8c017802b001e166c8b980850629003e171800100f245c2006c0010c16176c0158a97001a297a005c02f0f9a1bd486785690fb21aec3e686f50faa1d1c19790cf03d615dc1f78091217a089a000c009001600ec00080950149002e00c850b0b460124015831b00161c2c280807d0c4a4eec052400b817e0002002c033001d000e00f800309c60d1c005830d003a485c00240038062004c19683450022000c342800900024a4c1918a14803f004c17d83470062004602d8010803b000c041801d037a0024017801f00c6027200fc597083e192a00ec00300ce000c05a80610d0a002430780af09c20002009c035230e000c00d8082800b0024271806909c201dc02380130192001446680f28017461c06d805b01b600e42718429001600c403d82928017138c21480db0072000c926800b284605cc018927900f6024a005c083000700540058003045e00741a380d5003e080416c81b3037e3ea47b3823f1c1e0164786401f803a05840188f42803b007c00586850039007e01180dc8017000c0048023045e002c0228261006e486442982d903663c32001c2750646000c04b805a803b00242d78001003a0274305841f04c2007a011c0e50036138413a803f1151007e017829a8033030c0004017865a07ea004c019002e138400c801705ee00240348a0d00d2008c02087cd18ba4afc2b1801e80130024011802f016e0c8c00140098032005c14b802309f60c7c26f8009004604cc1788ba8803f0024011908b09be26ea00bc0230012014400f8a49002e00aa00fc01900460024028801f065a01b455d8643009e1aec01e8a7d08820ab41a28a31027e288a00fc0230012023c3ef804f0e3200f453e8441004a026c0998abb0c86007c02985c51562288c0d8863d01420cd452490ef055a28c2012c4dd15ee2aea00cc025151600640158a490046002444c8319008500660118009004a2a2c0148abb12d6185c30980188053009454580230012016c4308a5c804b008c0148025068e002c00484e3005e018c02e805f0cd21f348568057027602341568009004601344ec85171375017e107802280bb00f44e5402980120094271802301f2001c18f808f0eee13c443f8017805205042ed80170995010e00b8210804b00240118025197600bc4308c28804b0024011833700d900260048ca305ee330c011860b00a2009402e4009952a002466b806b004600bc0218b05213a1f7c35b805f2222185c665850b16d1010e0358343230e010a004c06b007a00242208643055a010a035c1e709c22a5202fc0230cca167c607405d80464834607403d804600f4011802f00be008c30a805d14922f34271866704362ea202ec05f00ba04ec0358347001601c413a830b0b0e005434f407180d2008c30a86670f9a42b427189e5087242ec4dd406b80be2a54225802318be10e435e87cd215a42ec04490d509ba2a2a02fc05d0276008c30a86670f9a42b462e807100d6017c57b93cd04a901ae62e806b284201a457b8a0c80e3008c30a8a49179a2fb421c90bb12d62ea426f8bc080d70f5455d405f9446427455d405d8046185402f86670f9a317402e8af719ad01760118c5f00ba2a5202fc0230c2a4164333405d89c246446514057899a35941ed8c3e80ab006c0034051805e008e028808b00ba015c07d805504ae008a02ec05d09c2008a02ec05d0046095c045405d80ba015c02f8055067a01ac02882e70115017601184e300ba015402f80070322014202dc685005e000202cc169016100060008074808300bc90e400f805e000a000c07f017601043c28023015616bc052800125ca00ea000c07f0176005401b9219014a01043818023015616bc2d180010a820304176943d009616f486f81790356012485c832d01a6032c08a82d3048201c47d881eb20c24a14206822b013a107c0074001804601fc05580410f0a4f042b480a5017600ac02c850b000202e402d8117009101060b780230146108c02040a38ef613c203fc02300820164053816f01660ddc03f40598146027401184290082107402c40a389ba0104059807100fe10ec05140a78b8a0d1400fc4dd003d028e006802a813b139c04dc0890882026c051800b013a0ab4514409d814629bc04d80ad075a286c1a2809c814729bc05180ad203e1f3462e90a514e90226056802f014e022400840a781360c8c01580ad14de2994a0687d30e16140451440a3815a182c538409d8b8a007a04dca3b14ce02b4037c1a3005501b6017808f0189) (ReplayFast.packedGroup 1 0xa002404f800724fa00040018055000e060c00a92e1098602040b280d50376))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27406 : (runProg 6 (evenMask 217) (s27406,get4 s27406 0) p27406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h27 h32 h46 h64 h78 h86 h91 h96 h102 h109 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27406 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4013 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1067 117),(R Z4893 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2005 111),(R (R Z5664 u102 102) u109 109),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u121 Z2942 121),Z6953,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4303 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1288,(R Z5019 u15 15),Z1288,Z1288⟩,⟨(R Z2210 u47 47),(R Z5769 u112 112),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3208,(R Z7237 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z476,(R (R Z4663 u112 112) u124 124),Z476,Z476⟩,⟨Z1485,Z5284,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5861 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,(R Z7434 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4796 u78 78) u124 124),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1736,(R Z5409 u124 124),Z1736,Z1736⟩,⟨(R u117 Z2741 117),Z6666,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3775,(R Z7651 u64 64),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4066 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1122 86),(R Z4931 u15 15),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2042,(R (R Z5698 u102 102) u120 120),Z2042,Z2042⟩,⟨(R u121 Z2978 121),(R (R Z7033 u46 46) u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4418,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1327,(R (R (R Z5039 u15 15) u112 112) u124 124),Z1327,Z1327⟩,⟨Z2243,(R (R Z5789 u109 109) u112 112),Z2243,Z2243⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z7296 u16 16),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4714 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1519,(R Z5311 u124 124),Z1519,Z1519⟩,⟨Z2620,(R Z6154 u46 46),Z2620,Z2620⟩,⟨Z3594,(R (R Z7457 u16 16) u46 46),Z3594,Z3594⟩⟩,⟨⟨(R u86 Z895 86),(R (R (R Z4841 u78 78) u102 102) u109 109),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1813,Z5533,Z1813,Z1813⟩,⟨(R u117 Z2784 117),Z6737,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3827,Z7699,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4106 u15 15) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1151,(R (R Z4971 u15 15) u109 109),Z1151,Z1151⟩,⟨(R u121 Z2112 121),(R Z5722 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3036 121),Z7112,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4542 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u27 Z1365 27),(R Z5056 u15 15),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R Z5818 u109 109) u112 112),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3352,(R Z7349 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z609,(R (R (R Z4743 u15 15) u78 78) u109 109),Z609,Z609⟩,⟨(R u27 Z1571 27),(R (R Z5359 u102 102) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2666,(R (R Z6334 u16 16) u46 46),Z2666,Z2666⟩,⟨Z3647,(R (R Z7484 u16 16) u46 46),Z3647,Z3647⟩⟩,⟨⟨Z970,(R Z4858 u78 78),Z970,Z970⟩,⟨(R u68 Z1848 68),(R Z5555 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2845 117),Z6819,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3861,(R Z7740 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4230,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1191 32),(R (R Z5000 u15 15) u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2174,(R (R Z5747 u120 120) u124 124),Z2174,Z2174⟩,⟨Z3158,(R Z7159 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z415 65),(R Z4594 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5247 u102 102),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u111 Z2446 111),(R (R Z5839 u112 112) u120 120),(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3415,(R Z7399 u16 16),Z3415,Z3415⟩⟩,⟨⟨(R u111 Z735 111),(R Z4778 u78 78),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5387 u124 124),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6486,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3725,Z7582,Z3725,Z3725⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),(R Z5574 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2921 57),(R Z6873 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3883,(R Z7807 u64 64),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4024 u78 78) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1107 86),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u111 Z2011 111),(R Z5678 u102 102),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2946,Z6976,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z214 65),(R Z4376 u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1302,(R Z5023 u15 15),Z1302,Z1302⟩,⟨(R u111 Z2221 111),(R Z5773 u112 112),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R Z3233 u64 64),Z7248,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4678 u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1498,(R Z5290 u109 109),Z1498,Z1498⟩,⟨Z2582,(R (R Z5870 u120 120) u124 124),Z2582,Z2582⟩,⟨Z3563,(R (R Z7440 u16 16) u46 46),Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4815 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1762,(R Z5416 u124 124),Z1762,Z1762⟩,⟨(R u117 Z2747 117),(R Z6674 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3782,(R Z7672 u64 64),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4080 u15 15),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1126 86),(R Z4941 u15 15),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R Z5704 u102 102) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R u121 Z2982 121),Z7057,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z327,(R Z4490 u102 102),Z327,Z327⟩,⟨Z1336,(R (R Z5043 u15 15) u120 120),Z1336,Z1336⟩,⟨Z2249,(R Z5796 u112 112),Z2249,Z2249⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R Z7302 u16 16),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4722 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u86 Z1544 86),Z5330,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2639,(R Z6230 u64 64),Z2639,Z2639⟩,⟨Z3614,(R Z7468 u16 16),Z3614,Z3614⟩⟩,⟨⟨Z914,(R (R (R Z4845 u78 78) u102 102) u120 120),Z914,Z914⟩,⟨Z1817,(R Z5538 u120 120),Z1817,Z1817⟩,⟨(R u53 Z2807 53),(R Z6764 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3831,(R Z7704 u64 64),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4113 u15 15),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1161,(R (R Z4975 u15 15) u120 120),Z1161,Z1161⟩,⟨(R u121 Z2125 121),(R (R Z5729 u109 109) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3073 u64 64),Z7119,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4552,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R Z5201 u112 112),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z5822 u109 109) u112 112),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3359,(R Z7358 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4747 u15 15) u78 78) u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1599,Z5364,Z1599,Z1599⟩,⟨Z2671,Z6358,Z2671,Z2671⟩,⟨Z3677,Z7506,Z3677,Z3677⟩⟩,⟨⟨(R u4 Z980 4),(R Z4862 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),(R (R Z5559 u109 109) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2857 u120 120),Z6830,(R Z2857 u120 120),(R Z2857 u120 120)⟩,⟨Z3866,Z7754,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4246,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1211 86),(R (R Z5005 u15 15) u112 112),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2178,(R Z5753 u109 109),Z2178,Z2178⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7173 u16 16),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4611 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1455,(R Z5257 u102 102),Z1455,Z1455⟩,⟨(R (R u111 (R Z2450 u109 109) 111) u112 112),(R (R Z5843 u112 112) u120 120),(R (R u111 (R Z2450 u109 109) 111) u112 112),(R (R u111 (R Z2450 u109 109) 111) u112 112)⟩,⟨Z3422,(R Z7412 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u111 Z740 111),(R Z4782 u78 78),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u1 Z1663 1),(R (R Z5393 u109 109) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2725 53),(R Z6518 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3735,Z7588,Z3735,Z3735⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z4881 u78 78) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,(R (R Z5581 u120 120) u124 124),Z1937,Z1937⟩,⟨(R u57 Z2928 57),(R Z6886 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z3963 u124 124),(R Z7826 u64 64),(R Z3963 u124 124),(R Z3963 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4036 u78 78) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1114 86),(R (R Z4902 u78 78) u124 124),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u111 Z2020 111),(R (R (R Z5684 u102 102) u109 109) u124 124),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u57 Z2950 57),(R Z7000 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z228,Z4398,Z228,Z228⟩,⟨Z1314,(R (R (R Z5029 u15 15) u109 109) u112 112),Z1314,Z1314⟩,⟨(R u111 Z2226 111),Z5778,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3244,(R Z7261 u46 46),Z3244,Z3244⟩⟩,⟨⟨(R Z540 u91 91),Z4690,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1503 32),(R (R Z5294 u112 112) u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2605,(R Z6042 u16 16),Z2605,Z2605⟩,⟨Z3572,(R Z7445 u16 16),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4819 u78 78) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,(R (R Z5524 u102 102) u109 109),Z1782,Z1782⟩,⟨(R u117 Z2752 117),(R (R Z6697 u46 46) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3789,(R Z7681 u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4088 u15 15),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1130,(R (R Z4948 u15 15) u120 120),Z1130,Z1130⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5709 u109 109),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z3002 57),(R Z7076 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z332,(R Z4510 u102 102),Z332,Z332⟩,⟨Z1340,(R (R Z5047 u15 15) u120 120),Z1340,Z1340⟩,⟨Z2264,(R Z5800 u112 112),Z2264,Z2264⟩,⟨Z3322,Z7333,Z3322,Z3322⟩⟩,⟨⟨(R u68 Z586 68),Z4732,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1555 32),(R Z5336 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2649,(R Z6302 u16 16),Z2649,Z2649⟩,⟨Z3619,(R (R Z7473 u16 16) u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u27 Z935 27),(R Z4850 u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u4 Z1827 4),(R Z5543 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2817 53),(R Z6782 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3837,(R Z7722 u64 64),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4120 u15 15),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1169,(R (R Z4991 u15 15) u102 102),Z1169,Z1169⟩,⟨Z2151,(R (R Z5734 u112 112) u120 120),Z2151,Z2151⟩,⟨(R Z3078 u64 64),(R Z7127 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z4566,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1405 32),(R Z5227 u109 109),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2321 u47 47),(R Z5831 u109 109),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3380,(R Z7369 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R Z651 u109 109),(R Z4768 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1603 u96 96),Z5371,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2678,(R Z6386 u46 46),Z2678,Z2678⟩,⟨Z3684,(R Z7521 u64 64),Z3684,Z3684⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4868 u78 78) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),(R Z5564 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2883 u64 64),Z6839,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3875,(R (R Z7765 u46 46) u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4266 u102 102),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),(R (R Z5009 u15 15) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2184,(R (R Z5761 u109 109) u112 112),Z2184,Z2184⟩,⟨Z3198,(R Z7193 u16 16),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z431 65),(R Z4626 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1470,(R Z5269 u109 109),Z1470,Z1470⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R Z5848 u112 112) u120 120),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3430,(R Z7423 u16 16),Z3430,Z3430⟩⟩,⟨⟨Z745,(R Z4788 u78 78),Z745,Z745⟩,⟨(R u65 Z1692 65),(R Z5397 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2731 53),(R Z6530 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3741,(R Z7601 u46 46),Z3741,Z3741⟩⟩,⟨⟨(R u53 Z1039 53),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1977,(R Z5585 u124 124),Z1977,Z1977⟩,⟨(R u121 Z2933 121),(R Z6916 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R (R Z3976 u15 15) u78 78),(R (R Z7839 u46 46) u64 64),(R (R Z3976 u15 15) u78 78),(R (R Z3976 u15 15) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4048 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1118 86),(R (R Z4925 u15 15) u102 102),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2030,(R (R (R Z5689 u102 102) u112 112) u120 120),Z2030,Z2030⟩,⟨(R u57 Z2954 57),(R Z7021 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4410 u124 124),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1320,(R (R Z5034 u15 15) u109 109),Z1320,Z1320⟩,⟨(R u111 Z2234 111),(R Z5785 u120 120),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u111 Z3254 111),(R Z7282 u64 64),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z546,(R Z4695 u120 120),Z546,Z546⟩,⟨Z1510,(R Z5303 u120 120),Z1510,Z1510⟩,⟨Z2609,(R Z6110 u16 16),Z2609,Z2609⟩,⟨Z3579,(R Z7451 u16 16),Z3579,Z3579⟩⟩,⟨⟨Z859,(R Z4824 u78 78),Z859,Z859⟩,⟨Z1799,(R (R Z5528 u102 102) u120 120),Z1799,Z1799⟩,⟨(R u53 Z2756 53),(R Z6716 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3803,Z7691,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4097 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,(R (R Z4967 u15 15) u102 102),Z1135,Z1135⟩,⟨(R u57 Z2089 57),(R Z5718 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7081 u16 16) u64 64),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4526 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u27 Z1349 27),(R (R Z5052 u15 15) u120 120),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2270,(R Z5812 u120 120),Z2270,Z2270⟩,⟨Z3337,(R Z7342 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4739 u15 15) u78 78) u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1562 32),(R Z5352 u102 102),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2661,(R Z6318 u16 16),Z2661,Z2661⟩,⟨Z3635,(R (R Z7478 u16 16) u64 64),Z3635,Z3635⟩⟩,⟨⟨Z966,(R Z4854 u78 78),Z966,Z966⟩,⟨(R u4 Z1834 4),Z5550,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2821 53),(R (R Z6789 u16 16) u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3854,(R (R Z7729 u46 46) u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4210,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1179,(R (R (R Z4995 u15 15) u102 102) u112 112),Z1179,Z1179⟩,⟨Z2164,(R Z5739 u120 120),Z2164,Z2164⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7136 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4578 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5231 u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112),(R (R Z5835 u109 109) u124 124),(R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112),(R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112)⟩,⟨Z3386,(R Z7387 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z669,(R Z4774 u78 78),Z669,Z669⟩,⟨(R u32 Z1611 32),(R Z5379 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6442,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3713,(R Z7560 u64 64),Z3713,Z3713⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4872 u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),(R (R Z5568 u112 112) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2916 57),Z6850,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3879,(R Z7786 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4290,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1271 121),(R (R Z5014 u15 15) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2188,(R (R Z5765 u109 109) u124 124),Z2188,Z2188⟩,⟨Z3204,(R (R Z7201 u16 16) u64 64),Z3204,Z3204⟩⟩,⟨⟨Z459,(R Z4650 u112 112),Z459,Z459⟩,⟨Z1474,Z5275,Z1474,Z1474⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5852 u112 112),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3489,(R Z7429 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R u111 Z750 111),(R (R Z4792 u78 78) u112 112),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1706,(R Z5401 u112 112),Z1706,Z1706⟩,⟨(R u53 Z2736 53),(R Z6626 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3760,Z7637,Z3760,Z3760⟩⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R Z4889 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2000,(R Z5657 u102 102),Z2000,Z2000⟩,⟨(R u121 Z2938 121),(R Z6936 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z3988 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4015 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1069 117),(R (R Z4894 u78 78) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u111 Z2008 111),(R (R Z5665 u102 102) u112 112),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u121 Z2943 121),(R Z6958 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4306,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1296,(R Z5020 u15 15),Z1296,Z1296⟩,⟨(R Z2212 u47 47),(R (R Z5770 u112 112) u120 120),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3209,Z7242,Z3209,Z3209⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4664 u112 112) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1495,(R (R Z5285 u109 109) u112 112),Z1495,Z1495⟩,⟨Z2560,(R Z5864 u120 120),Z2560,Z2560⟩,⟨Z3540,(R Z7435 u16 16),Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4797 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1746,(R (R Z5412 u120 120) u124 124),Z1746,Z1746⟩,⟨(R u117 Z2742 117),(R Z6669 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3776,Z7654,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4068 u15 15),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1123 86),(R (R Z4933 u15 15) u120 120),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2044,(R (R Z5699 u102 102) u124 124),Z2044,Z2044⟩,⟨(R u121 Z2979 121),(R Z7036 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z304,Z4420,Z304,Z304⟩,⟨Z1328,(R (R Z5040 u15 15) u112 112),Z1328,Z1328⟩,⟨Z2245,(R (R Z5792 u109 109) u120 120),Z2245,Z2245⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7297 u16 16),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4716 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u86 Z1531 86),Z5312,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2623,Z6162,Z2623,Z2623⟩,⟨Z3595,(R Z7459 u16 16),Z3595,Z3595⟩⟩,⟨⟨(R u86 Z897 86),(R (R (R Z4842 u78 78) u102 102) u112 112),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1814,(R Z5534 u109 109),Z1814,Z1814⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6740,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3828,Z7700,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4108 u15 15) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1156,(R (R Z4972 u15 15) u112 112),Z1156,Z1156⟩,⟨(R u121 Z2117 121),Z5723,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3037 121),(R Z7114 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4544 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1394,(R Z5196 u102 102),Z1394,Z1394⟩,⟨(R Z2292 u124 124),(R (R (R Z5819 u109 109) u112 112) u120 120),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3353,(R Z7352 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z4744 u15 15) u78 78) u112 112),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1593,(R (R Z5360 u102 102) u124 124),Z1593,Z1593⟩,⟨Z2667,(R Z6342 u16 16),Z2667,Z2667⟩,⟨Z3651,(R (R (R Z7485 u16 16) u46 46) u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u4 Z973 4),(R Z4859 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),(R Z5556 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2846 117),(R Z6825 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3862,(R Z7744 u46 46),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4234,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1202 32),(R (R Z5001 u15 15) u102 102),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2175,(R Z5748 u120 120),Z2175,Z2175⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7162 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4598,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z5249 u102 102),Z1447,Z1447⟩,⟨(R u111 Z2447 111),(R (R Z5840 u112 112) u124 124),(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3417,(R Z7400 u16 16),Z3417,Z3417⟩⟩,⟨⟨Z737,(R Z4779 u78 78),Z737,Z737⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5388,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z6490 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3729,(R Z7584 u46 46),Z3729,Z3729⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4877 u78 78) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5577 u120 120),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z2922 57),(R Z6874 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3884,(R Z7817 u64 64),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4028 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1108 86),(R (R Z4899 u78 78) u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u111 Z2012 111),(R Z5679 u102 102),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2947 57),(R Z6981 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4380,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1305,(R (R Z5025 u15 15) u120 120),Z1305,Z1305⟩,⟨(R u111 Z2222 111),Z5774,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7253 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z493,(R Z4682 u124 124),Z493,Z493⟩,⟨Z1499,(R Z5291 u109 109),Z1499,Z1499⟩,⟨Z2585,(R Z5871 u120 120),Z2585,Z2585⟩,⟨Z3566,(R Z7442 u16 16),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),(R Z4816 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u102 102),Z5417,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u117 Z2748 117),(R Z6685 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3784,Z7673,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4082 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1127 86),(R Z4943 u15 15),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z5705 u102 102) u124 124),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z2999,(R Z7070 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z328,(R (R Z4498 u102 102) u120 120),Z328,Z328⟩,⟨Z1337,(R (R Z5044 u15 15) u124 124),Z1337,Z1337⟩,⟨Z2253,(R Z5797 u112 112),Z2253,Z2253⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R Z7303 u16 16) u46 46),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4724 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5331,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2645,(R Z6234 u16 16),Z2645,Z2645⟩,⟨Z3615,(R Z7469 u16 16),Z3615,Z3615⟩⟩,⟨⟨Z917,(R (R (R Z4846 u78 78) u102 102) u124 124),Z917,Z917⟩,⟨Z1818,(R Z5539 u124 124),Z1818,Z1818⟩,⟨(R u53 Z2808 53),Z6768,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3832,(R Z7708 u46 46),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4114 u15 15),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1162,(R (R Z4976 u15 15) u124 124),Z1162,Z1162⟩,⟨Z2136,(R Z5730 u109 109),Z2136,Z2136⟩,⟨(R Z3074 u64 64),Z7122,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4554,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R Z5223 u102 102),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z5824 u109 109) u120 120),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3373,(R Z7361 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z4748 u15 15) u78 78) u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5366 u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2672,Z6362,Z2672,Z2672⟩,⟨Z3680,(R Z7511 u64 64),Z3680,Z3680⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4864 u78 78) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),(R Z5561 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2878,Z6833,Z2878,Z2878⟩,⟨Z3868,(R Z7755 u46 46),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4250,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5006 u15 15),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2180,(R Z5754 u112 112),Z2180,Z2180⟩,⟨(R Z3183 u46 46),(R Z7189 u16 16),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z427 65),Z4614,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R Z5261 u112 112),Z1461,Z1461⟩,⟨(R (R u111 (R Z2451 u109 109) 111) u112 112),(R (R Z5844 u112 112) u124 124),(R (R u111 (R Z2451 u109 109) 111) u112 112),(R (R u111 (R Z2451 u109 109) 111) u112 112)⟩,⟨Z3424,(R Z7414 u16 16),Z3424,Z3424⟩⟩,⟨⟨(R u111 Z741 111),(R Z4783 u78 78),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u1 Z1666 1),(R (R Z5394 u109 109) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2726 53),(R Z6519 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3737,(R Z7593 u46 46),Z3737,Z3737⟩⟩,⟨⟨Z1023,(R (R Z4882 u78 78) u109 109),Z1023,Z1023⟩,⟨(R Z1945 u46 46),(R Z5582 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2929 57),Z6895,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R (R Z3973 u15 15) u78 78),(R (R Z7829 u46 46) u64 64),(R (R Z3973 u15 15) u78 78),(R (R Z3973 u15 15) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4040 u78 78) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1115 86),(R Z4903 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u111 Z2021 111),(R (R Z5686 u102 102) u109 109),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2951 57),(R Z7008 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z249 u22 22),Z4400,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1316,(R (R Z5030 u15 15) u109 109),Z1316,Z1316⟩,⟨Z2230,(R Z5780 u124 124),Z2230,Z2230⟩,⟨(R u111 Z3245 111),(R Z7264 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z541,Z4692,Z541,Z541⟩,⟨(R u32 Z1504 32),(R Z5296 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2606,Z6077,Z2606,Z2606⟩,⟨Z3574,(R Z7447 u16 16),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z845 65),(R Z4820 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R (R Z5525 u102 102) u112 112),Z1787,Z1787⟩,⟨Z2753,(R (R Z6698 u46 46) u64 64),Z2753,Z2753⟩,⟨Z3791,(R (R Z7684 u46 46) u64 64),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4090 u15 15) u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1131,(R (R Z4949 u15 15) u124 124),Z1131,Z1131⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z5710 u112 112),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7077 u16 16),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z334,Z4514,Z334,Z334⟩,⟨(R u27 Z1344 27),(R (R Z5048 u15 15) u124 124),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2266,(R Z5801 u112 112),Z2266,Z2266⟩,⟨Z3323,Z7334,Z3323,Z3323⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4734 u15 15) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1557 32),(R Z5337 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2658,(R Z6306 u16 16),Z2658,Z2658⟩,⟨Z3620,(R Z7474 u16 16),Z3620,Z3620⟩⟩,⟨⟨Z940,(R (R Z4851 u78 78) u109 109),Z940,Z940⟩,⟨(R u4 Z1828 4),(R Z5544 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2818 53),(R Z6783 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3839,(R Z7723 u46 46),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4190,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1176,(R (R Z4992 u15 15) u102 102),Z1176,Z1176⟩,⟨(R Z2157 u46 46),(R (R Z5735 u112 112) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7128,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4567,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1407 32),(R Z5228 u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R (R Z2395 u102 102) u109 109) u112 112),(R (R (R Z5832 u109 109) u120 120) u124 124),(R (R (R Z2395 u102 102) u109 109) u112 112),(R (R (R Z2395 u102 102) u109 109) u112 112)⟩,⟨Z3382,Z7381,Z3382,Z3382⟩⟩,⟨⟨Z657,(R Z4770 u78 78),Z657,Z657⟩,⟨(R (R Z1604 u91 91) u96 96),Z5373,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2680,Z6394,Z2680,Z2680⟩,⟨Z3686,(R Z7530 u64 64),Z3686,Z3686⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4869 u78 78) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),(R Z5565 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2884 u64 64),Z6842,(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3876,(R Z7768 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4267 u102 102),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5010 u15 15),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2185,(R Z5762 u109 109),Z2185,Z2185⟩,⟨Z3199,(R Z7196 u16 16),Z3199,Z3199⟩⟩,⟨⟨Z436,(R (R Z4634 u109 109) u120 120),Z436,Z436⟩,⟨Z1471,(R Z5270 u112 112),Z1471,Z1471⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R Z5849 u112 112) u120 120),(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3446,(R Z7424 u16 16),Z3446,Z3446⟩⟩,⟨⟨(R u111 Z746 111),(R Z4789 u78 78),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u65 Z1698 65),(R Z5398 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),(R Z6531 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3756,(R Z7604 u64 64),Z3756,Z3756⟩⟩,⟨⟨(R u53 Z1041 53),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1984,Z5586,Z1984,Z1984⟩,⟨(R u121 Z2934 121),(R Z6917 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R Z3982 u78 78),(R Z7842 u64 64),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4056 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1119 86),(R Z4926 u15 15),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2032,(R (R (R Z5690 u102 102) u112 112) u124 124),Z2032,Z2032⟩,⟨(R u57 Z2955 57),(R Z7023 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4412 u124 124),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1322,(R (R Z5035 u15 15) u109 109),Z1322,Z1322⟩,⟨Z2235,(R Z5786 u124 124),Z2235,Z2235⟩,⟨(R u111 Z3256 111),(R (R Z7289 u46 46) u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4696 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1512 32),(R Z5308 u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2610,Z6114,Z2610,Z2610⟩,⟨Z3589,(R (R Z7452 u16 16) u64 64),Z3589,Z3589⟩⟩,⟨⟨Z864,(R Z4825 u78 78),Z864,Z864⟩,⟨Z1803,(R (R Z5529 u102 102) u124 124),Z1803,Z1803⟩,⟨(R u53 Z2758 53),(R Z6730 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3806,(R Z7693 u46 46),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4098 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1137,(R Z4968 u15 15),Z1137,Z1137⟩,⟨(R u57 Z2095 57),Z5719,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3013 57),Z7087,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4530,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u27 Z1358 27),(R (R Z5053 u15 15) u120 120),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2272,(R Z5813 u120 120),Z2272,Z2272⟩,⟨Z3339,Z7343,Z3339,Z3339⟩⟩,⟨⟨Z599,(R (R Z4740 u15 15) u78 78),Z599,Z599⟩,⟨(R u27 Z1564 27),(R Z5354 u102 102),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2662,(R Z6322 u16 16),Z2662,Z2662⟩,⟨Z3637,(R (R Z7479 u16 16) u46 46),Z3637,Z3637⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4855 u78 78) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1836 4),(R Z5552 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2822 53),(R Z6791 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3858,(R Z7732 u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4214,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1180,(R (R Z4997 u15 15) u102 102),Z1180,Z1180⟩,⟨Z2166,(R Z5740 u124 124),Z2166,Z2166⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7139,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4579 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5232 u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R Z5836 u109 109) u124 124),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3390,(R Z7391 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4775 u78 78),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u32 Z1617 32),(R Z5382 u109 109),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2715 u120 120),(R Z6446 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3716,Z7567,Z3716,Z3716⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4873 u78 78) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),(R (R Z5569 u112 112) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2917 57),(R Z6852 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3880,Z7789,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z4291,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u121 Z1279 121),(R Z5015 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,(R Z5766 u109 109),Z2189,Z2189⟩,⟨Z3205,Z7221,Z3205,Z3205⟩⟩,⟨⟨Z461,(R Z4654 u112 112),Z461,Z461⟩,⟨Z1476,(R Z5278 u112 112),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5857 u120 120) u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3491,(R (R Z7430 u16 16) u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u111 Z751 111),(R Z4793 u78 78),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1712,(R Z5402 u112 112),Z1712,Z1712⟩,⟨(R u117 Z2737 117),Z6646,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3761,Z7641,Z3761,Z3761⟩⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4890 u78 78) u120 120),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z2001 u47 47),(R (R Z5660 u102 102) u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2939 121),(R Z6940 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z3994 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4016 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1103 86),(R (R Z4895 u78 78) u124 124),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2009,(R (R Z5676 u102 102) u120 120),Z2009,Z2009⟩,⟨(R u121 Z2944 121),Z6965,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4310,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1299,(R (R Z5021 u15 15) u109 109),Z1299,Z1299⟩,⟨(R u111 Z2216 111),(R (R Z5771 u112 112) u124 124),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3211,(R Z7244 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R Z488 u78 78),(R Z4666 u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1496,(R (R Z5288 u109 109) u120 120),Z1496,Z1496⟩,⟨Z2576,(R Z5865 u120 120),Z2576,Z2576⟩,⟨Z3547,(R Z7438 u16 16),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4798 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R Z1760 u102 102),(R Z5414 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u117 Z2744 117),(R Z6670 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3778,(R Z7659 u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4076 u15 15) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1124 86),(R (R Z4934 u15 15) u124 124),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2047,(R (R (R Z5702 u102 102) u120 120) u124 124),Z2047,Z2047⟩,⟨(R u121 Z2980 121),(R Z7038 u16 16),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4470 u102 102),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1329,(R (R Z5041 u15 15) u112 112),Z1329,Z1329⟩,⟨Z2247,(R Z5794 u109 109),Z2247,Z2247⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7298 u16 16),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4718 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1533,(R Z5328 u102 102),Z1533,Z1533⟩,⟨Z2634,(R Z6174 u16 16),Z2634,Z2634⟩,⟨Z3596,(R (R Z7460 u16 16) u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u86 Z901 86),(R (R Z4843 u78 78) u102 102),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1815,(R Z5535 u112 112),Z1815,Z1815⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6749 u16 16),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3829,(R Z7701 u46 46),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4110 u15 15) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1158,(R Z4973 u15 15),Z1158,Z1158⟩,⟨(R u121 Z2119 121),Z5724,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3039 121),(R Z7117 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4546,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z5199,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R (R Z5820 u109 109) u112 112) u124 124),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3355,Z7353,Z3355,Z3355⟩⟩,⟨⟨Z637,(R (R Z4745 u15 15) u78 78),Z637,Z637⟩,⟨Z1594,(R Z5361 u102 102),Z1594,Z1594⟩,⟨Z2668,(R (R Z6346 u16 16) u64 64),Z2668,Z2668⟩,⟨Z3671,(R (R Z7488 u16 16) u64 64),Z3671,Z3671⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4860 u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z5557,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2847 117),(R Z6828 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3863,(R Z7747 u64 64),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4238 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1205 u22 22),(R Z5002 u15 15),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2176,(R Z5749 u120 120),Z2176,Z2176⟩,⟨(R Z3180 u64 64),(R (R Z7169 u46 46) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4606 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1450,(R (R Z5251 u102 102) u112 112),Z1450,Z1450⟩,⟨(R (R u111 (R Z2448 u109 109) 111) u112 112),(R Z5841 u112 112),(R (R u111 (R Z2448 u109 109) 111) u112 112),(R (R u111 (R Z2448 u109 109) 111) u112 112)⟩,⟨Z3418,(R Z7405 u16 16),Z3418,Z3418⟩⟩,⟨⟨(R u111 Z738 111),(R (R Z4780 u78 78) u120 120),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5389,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R u53 Z2722 53),Z6502,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3732,Z7586,Z3732,Z3732⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1925,(R Z5578 u124 124),Z1925,Z1925⟩,⟨(R u57 Z2926 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3885,(R Z7819 u46 46),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4032 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1110 86),(R (R Z4900 u78 78) u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u111 Z2014 111),(R (R (R Z5680 u102 102) u109 109) u112 112),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2948 57),Z6986,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4382,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1310,(R (R Z5026 u15 15) u124 124),Z1310,Z1310⟩,⟨Z2223,(R Z5776 u124 124),Z2223,Z2223⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7256 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4683 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1500,(R Z5292 u112 112),Z1500,Z1500⟩,⟨Z2598,(R Z5872 u124 124),Z2598,Z2598⟩,⟨Z3568,(R (R Z7443 u16 16) u64 64),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z823 1),(R Z4817 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u102 102),(R Z5521 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u117 Z2750 117),(R Z6686 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3786,(R Z7674 u46 46),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4084 u15 15),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1128 86),(R (R Z4944 u15 15) u109 109),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z5706 u102 102) u124 124),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u57 Z3000 57),(R Z7071 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z329,(R (R Z4502 u102 102) u124 124),Z329,Z329⟩,⟨Z1338,(R Z5045 u15 15),Z1338,Z1338⟩,⟨Z2254,(R (R Z5798 u112 112) u120 120),Z2254,Z2254⟩,⟨Z3317,(R Z7305 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z581 68),(R Z4726 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1553,(R Z5332 u109 109),Z1553,Z1553⟩,⟨Z2646,(R Z6294 u16 16),Z2646,Z2646⟩,⟨Z3616,(R (R Z7470 u16 16) u46 46),Z3616,Z3616⟩⟩,⟨⟨(R u27 Z922 27),(R (R Z4847 u78 78) u102 102),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u4 Z1822 4),Z5540,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2809 53),Z6773,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3833,(R Z7711 u64 64),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4116 u15 15),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1163,(R Z4977 u15 15),Z1163,Z1163⟩,⟨Z2140,(R Z5732 u112 112),Z2140,Z2140⟩,⟨(R Z3075 u64 64),(R Z7124 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4562 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u27 Z1403 27),Z5224,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5826 u109 109),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3375,Z7364,Z3375,Z3375⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4749 u15 15) u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5369 u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2675,Z6377,Z2675,Z2675⟩,⟨Z3682,Z7513,Z3682,Z3682⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4865 u78 78) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),(R (R Z5562 u109 109) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2880 u64 64),(R Z6835 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3873,(R Z7758 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4258,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1235,(R Z5007 u15 15),Z1235,Z1235⟩,⟨Z2181,Z5755,Z2181,Z2181⟩,⟨Z3196,(R Z7190 u16 16),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z428 65),Z4620,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,(R Z5265 u124 124),Z1464,Z1464⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5845 u112 112),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3425,(R Z7421 u16 16),Z3425,Z3425⟩⟩,⟨⟨Z743,(R Z4785 u78 78),Z743,Z743⟩,⟨(R u1 Z1668 1),(R Z5395 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2728 53),Z6526,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3738,(R Z7596 u64 64),Z3738,Z3738⟩⟩,⟨⟨(R u53 Z1036 53),(R (R Z4883 u78 78) u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1948 u46 46),(R Z5583 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2930 121),(R Z6900 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R (R Z3974 u15 15) u78 78),(R Z7833 u46 46),(R (R Z3974 u15 15) u78 78),(R (R Z3974 u15 15) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4044 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1116 86),(R Z4921 u15 15),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u111 Z2023 111),(R (R Z5687 u102 102) u112 112),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2952 57),(R Z7015 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z250,(R Z4406 u120 120),Z250,Z250⟩,⟨Z1317,(R (R (R Z5032 u15 15) u109 109) u120 120),Z1317,Z1317⟩,⟨(R u111 Z2232 111),(R (R Z5783 u120 120) u124 124),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3246,(R Z7277 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z543 u91 91),(R Z4693 u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1506,(R Z5297 u112 112),Z1506,Z1506⟩,⟨Z2607,(R Z6098 u64 64),Z2607,Z2607⟩,⟨Z3575,(R Z7448 u16 16),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4822 u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5526 u102 102),Z1788,Z1788⟩,⟨(R u53 Z2754 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3797,(R Z7687 u64 64),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4092 u15 15) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1132,(R Z4950 u15 15),Z1132,Z1132⟩,⟨Z2083,Z5711,Z2083,Z2083⟩,⟨(R u57 Z3010 57),(R (R Z7078 u16 16) u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4518,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u27 Z1346 27),(R Z5049 u15 15),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2267,(R Z5804 u124 124),Z2267,Z2267⟩,⟨Z3325,Z7337,Z3325,Z3325⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4735 u15 15) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z5338,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2659,(R Z6310 u16 16),Z2659,Z2659⟩,⟨Z3632,(R (R Z7475 u16 16) u46 46),Z3632,Z3632⟩⟩,⟨⟨Z956,(R (R Z4852 u78 78) u112 112),Z956,Z956⟩,⟨(R u4 Z1831 4),Z5545,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2819 53),(R Z6787 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3840,(R Z7726 u64 64),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4198,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1177,(R (R Z4993 u15 15) u102 102),Z1177,Z1177⟩,⟨(R Z2159 u46 46),(R Z5736 u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7131,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z384,Z4570,Z384,Z384⟩,⟨(R u32 Z1412 32),Z5229,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R (R (R Z2396 u78 78) u102 102) u109 109) u112 112),(R (R Z5833 u109 109) u120 120),(R (R (R (R Z2396 u78 78) u102 102) u109 109) u112 112),(R (R (R (R Z2396 u78 78) u102 102) u109 109) u112 112)⟩,⟨Z3384,(R Z7384 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z658,(R (R Z4772 u78 78) u102 102),Z658,Z658⟩,⟨(R u32 Z1607 32),(R Z5375 u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2690,Z6402,Z2690,Z2690⟩,⟨Z3708,Z7533,Z3708,Z3708⟩⟩,⟨⟨(R u4 Z990 4),(R Z4870 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,(R Z5566 u112 112),Z1871,Z1871⟩,⟨(R Z2885 u64 64),(R Z6844 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3877,Z7782,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4274,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1268 121),(R Z5011 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2186,(R Z5763 u109 109),Z2186,Z2186⟩,⟨Z3200,(R (R Z7198 u16 16) u46 46),Z3200,Z3200⟩⟩,⟨⟨Z440,(R (R Z4638 u109 109) u124 124),Z440,Z440⟩,⟨Z1472,Z5271,Z1472,Z1472⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z5850 u112 112) u124 124),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3451,(R Z7425 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u111 Z747 111),(R Z4790 u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u65 Z1700 65),(R (R Z5399 u112 112) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2734 53),Z6546,(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3758,(R Z7622 u64 64),Z3758,Z3758⟩⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4887 u78 78) u112 112),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z1998 u47 47),(R Z5654 u102 102),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2936 121),Z6930,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z3984 u78 78),(R Z7844 u46 46),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4058 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1120 86),(R (R Z4929 u15 15) u109 109),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2033,(R (R Z5691 u102 102) u112 112),Z2033,Z2033⟩,⟨(R u57 Z2956 57),(R Z7026 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z281,Z4414,Z281,Z281⟩,⟨Z1325,(R (R Z5037 u15 15) u112 112),Z1325,Z1325⟩,⟨Z2239,(R Z5787 u124 124),Z2239,Z2239⟩,⟨(R u111 Z3257 111),(R Z7292 u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4698 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1513 32),(R Z5309 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2611,Z6126,Z2611,Z2611⟩,⟨Z3591,(R Z7455 u16 16),Z3591,Z3591⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4838 u78 78) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1805,(R Z5530 u102 102),Z1805,Z1805⟩,⟨(R u53 Z2759 53),(R Z6733 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3823,Z7695,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4099 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1143,(R Z4969 u15 15),Z1143,Z1143⟩,⟨(R u57 Z2100 57),Z5720,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7108,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4538 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u27 Z1363 27),(R (R Z5054 u15 15) u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2289 u112 112) u124 124),Z5816,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3341,Z7344,Z3341,Z3341⟩⟩,⟨⟨Z606,(R (R Z4741 u15 15) u78 78),Z606,Z606⟩,⟨(R u27 Z1566 27),(R (R Z5355 u102 102) u109 109),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2663,(R Z6326 u16 16),Z2663,Z2663⟩,⟨Z3641,(R Z7481 u16 16),Z3641,Z3641⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4856 u78 78) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1837 4),Z5553,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2843 117),(R (R Z6792 u16 16) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3859,Z7735,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4222 u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1181,(R (R (R Z4998 u15 15) u102 102) u120 120),Z1181,Z1181⟩,⟨Z2169,(R Z5743 u120 120),Z2169,Z2169⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7141 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4582,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5233,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u111 Z2444 111),(R Z5837 u109 109),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3412,(R (R Z7394 u46 46) u64 64),Z3412,Z3412⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4776 u78 78) u109 109),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5383 u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2716 u124 124),Z6469,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3719,Z7576,Z3719,Z3719⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4874 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1888 53),(R Z5570 u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2918 57),(R Z6855 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3881,(R Z7790 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4298 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1280 121),(R (R Z5017 u15 15) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2193,(R Z5767 u109 109),Z2193,Z2193⟩,⟨Z3206,(R Z7223 u46 46),Z3206,Z3206⟩⟩,⟨⟨Z462,(R (R Z4658 u112 112) u120 120),Z462,Z462⟩,⟨Z1479,(R Z5281 u120 120),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5858 u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3495,(R Z7432 u16 16),Z3495,Z3495⟩⟩,⟨⟨Z752,(R Z4794 u78 78),Z752,Z752⟩,⟨Z1729,(R Z5405 u124 124),Z1729,Z1729⟩,⟨(R u117 Z2738 117),(R Z6657 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3762,(R Z7642 u64 64),Z3762,Z3762⟩⟩,⟨⟨(R u117 Z1062 117),(R (R Z4891 u78 78) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2003 u47 47),(R Z5661 u102 102),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2940 121),(R (R Z6942 u16 16) u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z3996 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4020 u78 78) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1104 86),(R Z4896 u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2010,(R (R Z5677 u102 102) u124 124),Z2010,Z2010⟩,⟨(R u121 Z2945 121),(R Z6970 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4374 u102 102),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1300,(R (R Z5022 u15 15) u112 112),Z1300,Z1300⟩,⟨(R u111 Z2220 111),(R Z5772 u112 112),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7247 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z491 u78 78),Z4674,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1497,(R (R Z5289 u109 109) u124 124),Z1497,Z1497⟩,⟨Z2581,(R (R Z5869 u120 120) u124 124),Z2581,Z2581⟩,⟨Z3550,(R Z7439 u16 16),Z3550,Z3550⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4814 u78 78) u102 102),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1761 u102 102),(R Z5415 u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2745 117),(R Z6671 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3780,(R Z7666 u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4078 u15 15),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1125 86),(R Z4935 u15 15),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2050,(R (R Z5703 u102 102) u120 120),Z2050,Z2050⟩,⟨(R u121 Z2981 121),(R Z7053 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z321,(R (R Z4486 u102 102) u112 112),Z321,Z321⟩,⟨Z1335,(R Z5042 u15 15),Z1335,Z1335⟩,⟨Z2248,(R Z5795 u109 109),Z2248,Z2248⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7301 u16 16),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4720 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u86 Z1535 86),Z5329,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2635,(R Z6218 u46 46),Z2635,Z2635⟩,⟨Z3613,(R (R Z7467 u16 16) u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z4844 u78 78) u102 102),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1816,Z5537,Z1816,Z1816⟩,⟨Z2806,Z6755,Z2806,Z2806⟩,⟨Z3830,Z7703,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4112 u15 15) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1160,(R Z4974 u15 15),Z1160,Z1160⟩,⟨(R u121 Z2123 121),(R (R Z5725 u109 109) u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3072,Z7118,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z367 68),Z4548,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u27 Z1398 27),(R Z5200 u109 109),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z5821 u109 109) u112 112),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3357,Z7356,Z3357,Z3357⟩⟩,⟨⟨Z639,(R (R Z4746 u15 15) u78 78),Z639,Z639⟩,⟨Z1595,(R Z5362 u102 102),Z1595,Z1595⟩,⟨Z2670,(R (R Z6348 u16 16) u64 64),Z2670,Z2670⟩,⟨Z3675,Z7495,Z3675,Z3675⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4861 u78 78) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),Z5558,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2848 117),Z6829,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3864,(R Z7753 u64 64),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4242 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1209 86),(R (R Z5004 u15 15) u109 109),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2177,(R Z5750 u124 124),Z2177,Z2177⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7172 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4610 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1453,(R (R Z5255 u102 102) u124 124),Z1453,Z1453⟩,⟨(R (R u111 (R Z2449 u109 109) 111) u112 112),(R Z5842 u112 112),(R (R u111 (R Z2449 u109 109) 111) u112 112),(R (R u111 (R Z2449 u109 109) 111) u112 112)⟩,⟨Z3420,(R Z7411 u16 16),Z3420,Z3420⟩⟩,⟨⟨Z739,(R (R Z4781 u78 78) u124 124),Z739,Z739⟩,⟨Z1659,(R (R Z5390 u109 109) u112 112),Z1659,Z1659⟩,⟨(R u53 Z2724 53),(R Z6517 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3733,(R Z7587 u64 64),Z3733,Z3733⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1931,Z5580,Z1931,Z1931⟩,⟨(R u57 Z2927 57),(R Z6883 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3886,(R Z7822 u64 64),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4034 u78 78) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1113 86),(R (R Z4901 u78 78) u124 124),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u111 Z2018 111),(R (R (R Z5683 u102 102) u109 109) u120 120),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2949 57),(R Z6991 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z225,(R Z4396 u112 112),Z225,Z225⟩,⟨Z1311,(R Z5027 u15 15),Z1311,Z1311⟩,⟨Z2224,Z5777,Z2224,Z2224⟩,⟨(R u111 Z3243 111),Z7259,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z532,Z4686,Z532,Z532⟩,⟨(R u32 Z1501 32),(R Z5293 u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2602,(R Z5970 u16 16),Z2602,Z2602⟩,⟨Z3570,(R Z7444 u16 16),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4818 u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5523 u102 102),Z1765,Z1765⟩,⟨(R u117 Z2751 117),(R Z6694 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3787,(R Z7677 u64 64),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4086 u15 15),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1129,(R (R Z4945 u15 15) u112 112),Z1129,Z1129⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z5707 u102 102),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u57 Z3001 57),(R Z7072 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z330,(R Z4506 u102 102),Z330,Z330⟩,⟨Z1339,(R Z5046 u15 15),Z1339,Z1339⟩,⟨Z2255,(R (R Z5799 u112 112) u124 124),Z2255,Z2255⟩,⟨Z3319,(R (R Z7306 u16 16) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z583 68),Z4730,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z5333 u112 112),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2647,(R Z6298 u16 16),Z2647,Z2647⟩,⟨Z3617,(R Z7472 u16 16),Z3617,Z3617⟩⟩,⟨⟨(R u27 Z928 27),(R (R Z4848 u78 78) u102 102),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u4 Z1825 4),Z5542,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2810 53),(R Z6781 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3835,(R Z7719 u46 46),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4118 u15 15),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1164,(R Z4978 u15 15),Z1164,Z1164⟩,⟨Z2145,(R Z5733 u112 112),Z2145,Z2145⟩,⟨(R Z3077 u64 64),Z7126,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4564 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u27 Z1404 27),Z5226,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2320 u46 46),(R (R Z5828 u109 109) u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3376,(R Z7366 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4750 u15 15) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5370 u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2677,Z6379,Z2677,Z2677⟩,⟨Z3683,Z7520,Z3683,Z3683⟩⟩,⟨⟨(R u4 Z986 4),(R Z4867 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),(R (R Z5563 u109 109) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2881 u64 64),(R Z6838 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3874,(R Z7762 u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z175,(R Z4265 u102 102),Z175,Z175⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5008 u15 15) u120 120),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2182,Z5759,Z2182,Z2182⟩,⟨Z3197,(R Z7191 u16 16),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4622 u109 109) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1469,Z5266,Z1469,Z1469⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R Z5847 u112 112) u120 120) u124 124),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3427,(R (R Z7422 u16 16) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u111 Z744 111),(R (R Z4787 u78 78) u102 102),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u65 Z1689 65),(R Z5396 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),(R Z6529 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3739,Z7599,Z3739,Z3739⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z4884 u78 78) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),(R Z5584 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2932 121),(R Z6902 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R (R Z3975 u15 15) u78 78),(R Z7836 u64 64),(R (R Z3975 u15 15) u78 78),(R (R Z3975 u15 15) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4046 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1117 86),(R Z4923 u15 15),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2026,(R (R Z5688 u102 102) u112 112),Z2026,Z2026⟩,⟨(R u57 Z2953 57),(R Z7018 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4408 u120 120),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1319,(R (R (R Z5033 u15 15) u109 109) u124 124),Z1319,Z1319⟩,⟨(R u111 Z2233 111),(R Z5784 u120 120),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u111 Z3247 111),(R Z7279 u46 46),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4694 u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1507,(R Z5300 u124 124),Z1507,Z1507⟩,⟨Z2608,(R Z6100 u64 64),Z2608,Z2608⟩,⟨Z3577,(R (R Z7449 u16 16) u46 46),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4823 u78 78) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,(R Z5527 u102 102),Z1789,Z1789⟩,⟨(R u53 Z2755 53),(R Z6710 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3801,Z7688,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4094 u15 15) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1134,(R Z4951 u15 15),Z1134,Z1134⟩,⟨(R u57 Z2086 57),(R Z5714 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3011 57),(R Z7080 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4520,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u27 Z1347 27),(R (R (R Z5051 u15 15) u120 120) u124 124),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2268,(R (R Z5811 u120 120) u124 124),Z2268,Z2268⟩,⟨Z3331,(R Z7339 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4737 u15 15) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z5339,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2660,(R Z6314 u16 16),Z2660,Z2660⟩,⟨Z3633,(R Z7477 u16 16),Z3633,Z3633⟩⟩,⟨⟨(R Z964 u91 91),(R Z4853 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1833 4),Z5549,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2820 53),(R Z6788 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3841,(R Z7728 u46 46),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4206 u102 102),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1178,(R (R (R Z4994 u15 15) u102 102) u109 109),Z1178,Z1178⟩,⟨Z2163,(R Z5737 u112 112),Z2163,Z2163⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7133 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z387,(R Z4574 u120 120),Z387,Z387⟩,⟨(R (R Z1441 u91 91) u96 96),Z5230,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R Z5834 u109 109) u120 120),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3385,Z7386,Z3385,Z3385⟩⟩,⟨⟨Z660,(R Z4773 u78 78),Z660,Z660⟩,⟨(R u32 Z1608 32),Z5376,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6425,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3710,(R Z7556 u64 64),Z3710,Z3710⟩⟩,⟨⟨(R u68 Z999 68),(R Z4871 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),(R Z5567 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2914 57),(R Z6847 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3878,(R Z7783 u46 46),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4288 u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1270 121),(R (R Z5013 u15 15) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,(R (R Z5764 u109 109) u120 120),Z2187,Z2187⟩,⟨Z3203,(R Z7200 u16 16),Z3203,Z3203⟩⟩,⟨⟨Z456,(R Z4642 u109 109),Z456,Z456⟩,⟨Z1473,(R Z5274 u124 124),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5851 u112 112) u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3488,(R Z7428 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u111 Z749 111),(R (R Z4791 u78 78) u109 109),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u65 Z1703 65),(R (R Z5400 u112 112) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2735 53),(R Z6568 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3759,(R (R Z7629 u46 46) u64 64),Z3759,Z3759⟩⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4888 u78 78) u112 112),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z1999 u47 47),(R (R Z5656 u102 102) u112 112),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u121 Z2937 121),(R Z6934 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z3986 u78 78),(R (R Z7851 u46 46) u64 64),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4060 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1121 86),(R (R Z4930 u15 15) u112 112),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2038,(R (R Z5692 u102 102) u112 112),Z2038,Z2038⟩,⟨(R u121 Z2977 121),(R Z7030 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z302 u15 15),Z4416,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1326,(R (R (R Z5038 u15 15) u112 112) u120 120),Z1326,Z1326⟩,⟨Z2242,Z5788,Z2242,Z2242⟩,⟨Z3259,(R Z7295 u16 16),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z555 4),Z4702,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1516 32),(R Z5310 u124 124),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2613,Z6130,Z2613,Z2613⟩,⟨Z3593,(R Z7456 u16 16),Z3593,Z3593⟩⟩,⟨⟨Z888,(R (R Z4840 u78 78) u102 102),Z888,Z888⟩,⟨Z1808,(R Z5531 u102 102),Z1808,Z1808⟩,⟨(R u53 Z2761 53),Z6734,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3826,(R Z7696 u64 64),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4104 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,(R Z4970 u15 15),Z1146,Z1146⟩,⟨(R u57 Z2102 57),(R Z5721 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7109,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4540 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u27 Z1364 27),(R (R Z5055 u15 15) u124 124),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2290 u112 112),(R (R Z5817 u109 109) u112 112),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3351,Z7345,Z3351,Z3351⟩⟩,⟨⟨Z608,(R (R Z4742 u15 15) u78 78),Z608,Z608⟩,⟨Z1568,(R (R Z5356 u102 102) u112 112),Z1568,Z1568⟩,⟨Z2665,(R Z6330 u16 16),Z2665,Z2665⟩,⟨Z3642,(R (R Z7482 u16 16) u64 64),Z3642,Z3642⟩⟩,⟨⟨(R Z969 u91 91),(R Z4857 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1838 4),Z5554,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2844 117),Z6809,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3860,(R Z7737 u46 46),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4226 u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,(R (R (R Z4999 u15 15) u102 102) u124 124),Z1182,Z1182⟩,⟨Z2173,(R Z5744 u124 124),Z2173,Z2173⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7144 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4586,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5234,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2445 111),(R Z5838 u112 112),(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3413,(R Z7397 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z732,(R (R Z4777 u78 78) u112 112),Z732,Z732⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5386 u120 120),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6478 u46 46),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3721,(R Z7577 u64 64),Z3721,Z3721⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4875 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R Z5571 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2920 57),(R Z6870 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3882,(R (R Z7793 u46 46) u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4302 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1282 u91 91),(R (R Z5018 u15 15) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,(R Z5768 u112 112),Z2198,Z2198⟩,⟨Z3207,(R Z7226 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z464,(R (R Z4662 u112 112) u124 124),Z464,Z464⟩,⟨Z1481,Z5283,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5860 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,(R (R Z7433 u16 16) u64 64),Z3498,Z3498⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4795 u78 78) u120 120),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1734,(R Z5408 u120 120),Z1734,Z1734⟩,⟨(R u117 Z2740 117),(R Z6658 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3763,Z7646,Z3763,Z3763⟩⟩,⟨⟨(R u117 Z1064 117),(R Z4892 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2004,(R Z5662 u102 102),Z2004,Z2004⟩,⟨(R u121 Z2941 121),(R (R Z6945 u16 16) u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4008 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27406 ok27406)
