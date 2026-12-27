import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s38307 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 990882088712699936) (lf 90117)) (node (lf 88253503491431971867082756) (lf 1144039658134208540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926021586976) (lf 9371909871923351961676) (lf 175926021586976) (lf 175926021586976)) (node (lf 13282128667113555558440) (lf 16846127198) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1384593) (lf 3457387) (lf 140752253648932) (lf 1384593)) (node (lf 11611234443) (lf 9371909846634584522782) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 16845865059) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 855787292689154060) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456911) (lf 1135001673023848492) (lf 7969876246530466807864) (lf 11879456911)) (node (lf 131403384938639) (lf 7822257252446690033710) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308436063486623812) (lf 1022435872735952918) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986798647) (lf 140750105985038) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458905) (lf 10603446300) (lf 1044942872669454404) (lf 12416458905)) (node (lf 1515577) (lf 102260621656118) (lf 1515577) (lf 1515577)) (node (lf 52232909938767) (lf 103366441852984) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260687) (lf 1153029266679037972) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1138823) (lf 3293511) (lf 990893083829141536) (lf 1138823)) (node (lf 8412526037914533249156) (lf 6862972508620426952734) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713432342723) (lf 8486466157483194499150) (lf 112713432342723) (lf 112713432342723)) (node (lf 909355) (lf 846758103201513484) (lf 909355) (lf 909355))) (node (node (lf 1155085) (lf 3441021) (lf 990896382766727206) (lf 1155085)) (node (lf 103915728511147) (lf 8486285994806401679404) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124496039062568972) (lf 138003474382860) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140753327947952) (lf 1153040261258608652) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 46732801122323) (lf 125353251864630) (lf 140752253812792) (lf 46732801122323)) (node (lf 11879686313) (lf 117659421818926) (lf 11879686313) (lf 11879686313)) (node (lf 9003002018649834406084) (lf 124805307826208) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 208915598884980) (lf 972855591146553358) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1279039888305586188) (lf 98962086723612) (lf 1044953867785797712) (lf 1279039888305586188)) (node (lf 103916399648939) (lf 1135020364117164086) (lf 103916399648939) (lf 103916399648939)) (node (lf 14765719712) (lf 124807724630084) (lf 14765719712) (lf 14765719712)) (node (lf 3277083) (lf 720658410059857942) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1613957) (lf 3473749) (lf 8560172043696106668064) (lf 1613957)) (node (lf 1035920284480454790) (lf 1035914782559354910) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821732469624815622) (lf 14227816532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056363) (lf 1153003977374351372) (lf 2056363) (lf 2056363))) (node (node (lf 918828891648401540) (lf 98959536390151) (lf 1153022671488221232) (lf 918828891648401540)) (node (lf 8707709976289488486564) (lf 112161729380396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784527) (lf 124804099866638) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007251) (lf 1153003977508569102) (lf 2007251) (lf 2007251))) (node (node (lf 47832447049751) (lf 13825531982) (lf 17181409360) (lf 47832447049751)) (node (lf 11363716797751741530132) (lf 12080037940) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311441649815) (lf 124805576376356) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358953151) (lf 7010483405318030360596) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 52228882882575) (lf 954865381221548060) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341815) (lf 17046683702) (lf 4228341815) (lf 4228341815)) (node (lf 57731139018789) (lf 17181409403) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 7305739397988488773654) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335889) (lf 3375461) (lf 6789194542823244169252) (lf 335889)) (node (lf 12416524455) (lf 112160789856286) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 15301640282) (lf 4899528773) (lf 4899528773)) (node (lf 16980484301) (lf 6789149493632830849036) (lf 16980484301) (lf 16980484301))) (node (node (lf 7600842263877932630150) (lf 1035914782559158279) (lf 120958090870832) (lf 7600842263877932630150)) (node (lf 91277957943850287122169870) (lf 126455380754476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513254010118275088) (lf 124809334915092) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8389566517) (lf 1153012773601722382) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797335) (lf 15435874309) (lf 120959030394942) (lf 2214797335)) (node (lf 134702322458773) (lf 116560312827956) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549287205720621080) (lf 1022418282294476848) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3514795) (lf 1153018271562596372) (lf 3514795) (lf 3514795))) (node (node (lf 10805829777) (lf 1144027563506122780) (lf 10805829777) (lf 10805829777)) (node (lf 105015911243935) (lf 1026922976333479994) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273252903) (lf 124807857963078) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375413) (lf 1153029266813255702) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548871) (lf 3522881) (lf 7010510433512864399392) (lf 548871)) (node (lf 88255274414894044227608580) (lf 17046683676) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13624713411) (lf 1144026463994593356) (lf 13624713411) (lf 13624713411)) (node (lf 128108608659625) (lf 140753059471464) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1646761) (lf 3359091) (lf 990888686185218086) (lf 1646761)) (node (lf 12550758563) (lf 1144001175227154462) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 1022405085738827788) (lf 13893214411) (lf 13893214411)) (node (lf 17248936169) (lf 140750105968652) (lf 17248936169) (lf 17248936169))) (node (node (lf 792721505079378060) (lf 1026916381478387758) (lf 891813886658396216) (lf 792721505079378060)) (node (lf 8781442908838841073806) (lf 9297996778346138517550) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311307530389) (lf 1044959918186889238) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781975) (lf 855762000834707470) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107160605) (lf 927836086473162780) (lf 140752253911108) (lf 6107160605)) (node (lf 3825655833) (lf 1144016568389681206) (lf 3825655833) (lf 3825655833)) (node (lf 52232909873183) (lf 1022425979412856888) (lf 52232909873183) (lf 52232909873183)) (node (lf 3227925) (lf 140747421122580) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3457357) (lf 103364831084576) (lf 1597579)) (node (lf 56628540153895) (lf 783713202621235230) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377215173) (lf 13825163342) (lf 125908377215173) (lf 125908377215173)) (node (lf 1958125) (lf 7969660049559096819724) (lf 1958125) (lf 1958125))) (node (node (lf 42334217805837) (lf 3359103) (lf 120957419782182) (lf 42334217805837)) (node (lf 103915460059277) (lf 9371756731943835041836) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960629957) (lf 1022398488803180558) (lf 130306960629957) (lf 130306960629957)) (node (lf 958515) (lf 5903624714399380570126) (lf 958515) (lf 958515))) (node (node (lf 83418980732527781374738436) (lf 1105974) (lf 120959031279678) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 11677679662) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 124805307940896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224522429) (lf 140747018584078) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 4228128799) (lf 102258474139676) (lf 17181671504) (lf 4228128799)) (node (lf 1126004373065261226) (lf 1144030862041055286) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 140752254075040) (lf 118759873077336) (lf 140752254075040) (lf 140752254075040)) (node (lf 3490077) (lf 846767999477399574) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581639) (lf 3227993) (lf 972865486348484640) (lf 581639)) (node (lf 2751782949) (lf 7527109338470707314718) (lf 2751782949) (lf 2751782949)) (node (lf 127007486189767) (lf 139652204838996) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693645) (lf 846764700271378444) (lf 7315693645) (lf 7315693645))) (node (node (lf 81604190059559036492267526) (lf 113258757996572) (lf 103365904826416) (lf 81604190059559036492267526)) (node (lf 8707709976289488437388) (lf 9298086849239174463532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113813078204559) (lf 140752723230734) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023635) (lf 7010483402019495477262) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279848181766) (lf 1035945571099918422) (lf 14765490270) (lf 84023517546408279848181766)) (node (lf 101716973740197) (lf 102266661453876) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270019068102) (lf 1022418281623388198) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153061709118554302) (lf 720657310548230164) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 105014166282391) (lf 1144016568389681180) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228309039) (lf 112162668904506) (lf 4228309039) (lf 4228309039)) (node (lf 130307766132933) (lf 120959030550590) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326247) (lf 828744801116946454) (lf 3326247) (lf 3326247)))) (node (node (node (lf 598057) (lf 3539301) (lf 8560081973902582349860) (lf 598057)) (node (lf 15637749925) (lf 8486430102297896402974) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 16912449626) (lf 5436416069) (lf 5436416069)) (node (lf 8523735143) (lf 6789194529629104635916) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 10604306462) (lf 120958090985520) (lf 1140973581)) (node (lf 105015240155307) (lf 9372080991117006307372) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107619411) (lf 140752723279892) (lf 6107619411) (lf 6107619411)) (node (lf 16980549861) (lf 990888684574605326) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410069) (lf 16912523388) (lf 972881979425620030) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 12080332852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384921) (lf 138001327194160) (lf 14564384921) (lf 14564384921)) (node (lf 3211529) (lf 990893083023835156) (lf 3211529) (lf 3211529))) (node (node (lf 3422855203) (lf 1144030862041055260) (lf 3422855203) (lf 3422855203)) (node (lf 105015844126878) (lf 125356808634426) (lf 105015844126878) (lf 105015844126878)) (node (lf 131407277777063) (lf 1044959921408114758) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408183) (lf 140747555340310) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 846773497706709024) (lf 286739)) (node (lf 125905692565667) (lf 7600833264370896437278) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 139651667968076) (lf 1613893) (lf 1613893)) (node (lf 15638241449) (lf 639588118269378572) (lf 15638241449) (lf 15638241449))) (node (node (lf 106507) (lf 3539315) (lf 7010591501604692099110) (lf 106507)) (node (lf 24741897609229) (lf 126454441230366) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 103363489062924) (lf 13893197963) (lf 13893197963)) (node (lf 15906709681) (lf 990899679556829196) (lf 15906709681) (lf 15906709681))) (node (node (lf 188435) (lf 954862082686615559) (lf 972878680488017976) (lf 188435)) (node (lf 1450033) (lf 9371864819434403758126) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 1022413883174158368) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007707) (lf 882783598598979598) (lf 1007707) (lf 1007707))) (node (node (lf 10404368998033204068362) (lf 1035922479140667420) (lf 1044943972181082182) (lf 10404368998033204068362)) (node (lf 12416614552) (lf 13690830902) (lf 12416614552) (lf 12416614552)) (node (lf 69825364418591) (lf 138003474743352) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162391) (lf 1044956069761974292) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 140750106132512) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 810734800385507358) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 9298185947122674466894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941675) (lf 1153002877862707212) (lf 1941675) (lf 1941675))) (node (node (lf 81000834017453136398098436) (lf 3473791) (lf 140748629196838) (lf 81000834017453136398098436)) (node (lf 103915728511117) (lf 7600896322462261133356) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472097464516) (lf 1022408384407977998) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974899) (lf 666610816484802574) (lf 974899) (lf 974899))) (node (node (lf 117110136283283) (lf 12482723847) (lf 972885284268736580) (lf 117110136283283)) (node (lf 12148170915) (lf 9371972905825460846638) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 1022408385884373028) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445872513899808129212) (lf 846759203250028564) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52229017165839) (lf 117653515976732) (lf 140752254074968) (lf 52229017165839)) (node (lf 139100906021045) (lf 125351037190198) (lf 139100906021045) (lf 139100906021045)) (node (lf 811075) (lf 16846127292) (lf 811075) (lf 811075)) (node (lf 3244321) (lf 1153012774138593302) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3391835) (lf 990910676015448096) (lf 1630343)) (node (lf 3288670245) (lf 837756398149779486) (lf 3288670245) (lf 3288670245)) (node (lf 127008023044291) (lf 1144031961552732246) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315497005) (lf 990879888347234316) (lf 7315497005) (lf 7315497005))) (node (node (lf 87420906365067) (lf 125353386082332) (lf 1044938479454978096) (lf 87420906365067)) (node (lf 34637904994343) (lf 117659287601196) (lf 34637904994343) (lf 34637904994343)) (node (lf 130855776895118) (lf 1022408384810631188) (lf 130855776895118) (lf 130855776895118)) (node (lf 2056371) (lf 720654012013346830) (lf 2056371) (lf 2056371))) (node (node (lf 118208171532435) (lf 126450683035655) (lf 17181409374) (lf 118208171532435)) (node (lf 99517816152213) (lf 7822347327737772490804) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270018969750) (lf 1022424878693253158) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2105599) (lf 7231862348601457147924) (lf 2105599) (lf 2105599))) (node (node (lf 104464343359638) (lf 13690830876) (lf 104464343359638) (lf 104464343359638)) (node (lf 8523341871) (lf 927843783860142138) (lf 8523341871) (lf 8523341871)) (node (lf 128108474179749) (lf 140754334236734) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457325) (lf 120958896750614) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253511) (lf 3539303) (lf 990893084097576996) (lf 1253511)) (node (lf 8560118009301034123428) (lf 7896161313535881281566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047094345) (lf 138553766936676) (lf 7047094345) (lf 7047094345)) (node (lf 8523735087) (lf 1153018271025725452) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731789) (lf 837764097616855084) (lf 103366441697336) (lf 2214731789)) (node (lf 131403519221927) (lf 918829986595913774) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134467) (lf 1022418280549646358) (lf 14430134467) (lf 14430134467)) (node (lf 16443547829) (lf 7305739393590442262542) (lf 16443547829) (lf 16443547829))) (node (node (lf 5973155865) (lf 17046741118) (lf 140752253861950) (lf 5973155865)) (node (lf 34638441930791) (lf 9371981916323250487348) (lf 34638441930791) (lf 34638441930791)) (node (lf 6376087635) (lf 124809335144496) (lf 6376087635) (lf 6376087635)) (node (lf 3326217) (lf 103364025778196) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 14362001436) (lf 11476967587) (lf 11476967587)) (node (lf 139650795946142) (lf 139650460008506) (lf 139650795946142) (lf 139650795946142)) (node (lf 131407143297191) (lf 15234482256) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178809) (lf 120956346155030) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 846777895753285664) (lf 1138821)) (node (lf 125906229469349) (lf 94568603549726) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926090784102505085681668) (lf 116562057658446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893003) (lf 6051198665889813790732) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 3219847) (lf 855787294433984550) (lf 13624254603)) (node (lf 11068532859376786292748) (lf 139648580960286) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 42336231399437) (lf 1022425976460066828) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153052362330144944) (lf 76972122832908) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 12013723795) (lf 12080685108) (lf 990910677626060856) (lf 12013723795)) (node (lf 97318524526737) (lf 9371873826633658515502) (lf 97318524526737) (lf 97318524526737)) (node (lf 134705007206597) (lf 1022421579755667488) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056379) (lf 8560181040999756775438) (lf 2056379) (lf 2056379))) (node (node (lf 2214830101) (lf 95661135872028) (lf 120959567380550) (lf 2214830101)) (node (lf 1531963) (lf 963883575726948406) (lf 1531963) (lf 1531963)) (node (lf 14832836769) (lf 140752723574840) (lf 14832836769) (lf 14832836769)) (node (lf 3293463) (lf 6789122477532624715798) (lf 3293463) (lf 3293463)))) (node (node (node (lf 565253) (lf 3293521) (lf 882793493264105504) (lf 565253)) (node (lf 127005338443943) (lf 918821190502891550) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834058006599) (lf 138552290541646) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958059) (lf 846759202713157644) (lf 1958059) (lf 1958059))) (node (node (lf 774698310208405636) (lf 86863432089607) (lf 828759093828583472) (lf 774698310208405636)) (node (lf 130304812884133) (lf 9297996777246626889772) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097415308) (lf 124807187382286) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 111830139851395718072385586) (lf 6789077437138304417806) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230218758660702340) (lf 13691297868) (lf 108864268386374) (lf 7822230218758660702340)) (node (lf 1482805) (lf 138550143057966) (lf 1482805) (lf 1482805)) (node (lf 65427317907479) (lf 124807187562532) (lf 65427317907479) (lf 65427317907479)) (node (lf 14093884496544902529086) (lf 6125039689778361270292) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375596055) (lf 138546787041308) (lf 6375596055) (lf 6375596055)) (node (lf 138551150198964) (lf 15301640246) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859779) (lf 127555966140515) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 1153018271696814102) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598023) (lf 3539291) (lf 140752253616160) (lf 598023)) (node (lf 7046832169) (lf 9371783745845017919518) (lf 7046832169) (lf 7046832169)) (node (lf 8486466154191170060422) (lf 126458199326806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941677) (lf 846766899294666764) (lf 1941677) (lf 1941677))) (node (node (lf 113810124955787) (lf 229383) (lf 990899681972748336) (lf 113810124955787)) (node (lf 61026184060943) (lf 1135001672419590188) (lf 61026184060943) (lf 61026184060943)) (node (lf 12396576851988690042896) (lf 1022424877485293588) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056518695862450) (lf 1153011674090078222) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963857191877664902) (lf 15301640197) (lf 1153029269497610302) (lf 963857191877664902)) (node (lf 101716973625493) (lf 9298086853637220974644) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691760790363645214744) (lf 124809335062566) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260675) (lf 990883187419037716) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 963883575726948380) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 116560715481146) (lf 69823216705583) (lf 69823216705583)) (node (lf 8707908163813707907236) (lf 124809335308356) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457327) (lf 855766398881218582) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253509) (lf 3342697) (lf 120958896865316) (lf 1253509)) (node (lf 3959808043) (lf 963857187716382750) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 139653412798566) (lf 15638012103) (lf 15638012103)) (node (lf 1958095) (lf 7969822179145682452492) (lf 1958095) (lf 1958095))) (node (node (lf 5436088337) (lf 1026915281966759980) (lf 140750106329144) (lf 5436088337)) (node (lf 96218744414351) (lf 11677384750) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369429) (lf 1130507970141470742) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800679) (lf 828740403070435342) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877015) (lf 918821190502694940) (lf 891820484667686980) (lf 14563877015)) (node (lf 34638307581975) (lf 918836583665713206) (lf 34638307581975) (lf 34638307581975)) (node (lf 16980353237) (lf 140749300326448) (lf 16980353237) (lf 16980353237)) (node (lf 3326221) (lf 990896381558767636) (lf 3326221) (lf 3326221))) (node (node (lf 8338730055520019054755) (lf 737308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 3825606689) (lf 9371873843126332932172) (lf 3825606689) (lf 3825606689)) (node (lf 9076870067985174806694) (lf 124809066037336) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391803) (lf 6125057710773940551712) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 1153011675298037792) (lf 548869)) (node (lf 88255274378863047984037892) (lf 15435874332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 1035940071327088716) (lf 1597507) (lf 1597507)) (node (lf 1621353597059530792) (lf 127558584336488) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1646737) (lf 3539307) (lf 140748494979108) (lf 1646737)) (node (lf 11745452195) (lf 1035914782559649822) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 124807724097604) (lf 5302231115) (lf 5302231115)) (node (lf 17114718415) (lf 972880883000999948) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715085) (lf 810743599364210734) (lf 990899682509619256) (lf 10805715085)) (node (lf 131404458745999) (lf 7896044228741662457902) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308436063486623764) (lf 124809334931478) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986667575) (lf 7305766415188206534670) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942553) (lf 1144001175226662940) (lf 8560262135479863541828) (lf 14563942553)) (node (lf 3825655861) (lf 1026922976333217846) (lf 3825655861) (lf 3825655861)) (node (lf 69825364451415) (lf 124807187726392) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 891794096388620308) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3342663) (lf 828750298675085344) (lf 1204359)) (node (lf 8412526040113556504708) (lf 7527055295275178770462) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289283) (lf 117661569302606) (lf 117111747289283) (lf 117111747289283)) (node (lf 811051) (lf 7010429357724455305228) (lf 811051) (lf 811051))) (node (node (lf 42334217674763) (lf 3473789) (lf 1153025969352065062) (lf 42334217674763)) (node (lf 97318390292621) (lf 95669054717996) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 124803965763596) (lf 121509793849541) (lf 121509793849541)) (node (lf 974965) (lf 120955675066380) (lf 974965) (lf 974965))) (node (node (lf 46731190542357) (lf 442373) (lf 140749837156408) (lf 46731190542357)) (node (lf 11879686289) (lf 9298122879135705120814) (lf 11879686289) (lf 11879686289)) (node (lf 8117540287063797563540) (lf 1022435873407041568) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 208915598884972) (lf 1153040261392826382) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1302559) (lf 1026919677798285340) (lf 140751984590928) (lf 1302559)) (node (lf 105015911276715) (lf 1144027563506122806) (lf 105015911276715) (lf 105015911276715)) (node (lf 140752254075040) (lf 108864268427334) (lf 140752254075040) (lf 140752254075040)) (node (lf 3391773) (lf 1153009475603660822) (lf 3391773) (lf 3391773)))) (node (node (node (lf 122887) (lf 3490133) (lf 891800692518862880) (lf 122887)) (node (lf 1035923583082487942) (lf 10603642910) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821735768226848774) (lf 1144030862041104468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1663147) (lf 6125039685380314759180) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 98965106622492) (lf 855787295105073200) (lf 1171471)) (node (lf 8707655931444491223180) (lf 9298077842039919706156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104501263) (lf 1022435872199081998) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007219) (lf 6493974567954688507918) (lf 2007219) (lf 2007219))) (node (node (lf 84022336846697872777953286) (lf 14227767301) (lf 120960776110168) (lf 84022336846697872777953286)) (node (lf 11363716796102272647188) (lf 1144013269854765108) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804250415255) (lf 1044959919126413348) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310388927) (lf 720657309608706068) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 52231030431767) (lf 102260621656092) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228341807) (lf 7600977394952135344186) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280644) (lf 17181925564) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227943) (lf 828744800177422358) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598033) (lf 3424613) (lf 846773497975144484) (lf 598033)) (node (lf 15637749927) (lf 9298077834343338311710) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 15435874394) (lf 5436416071) (lf 5436416071)) (node (lf 16980484269) (lf 846767998806310924) (lf 16980484269) (lf 16980484269))) (node (node (lf 7600842271574581174406) (lf 10603446277) (lf 96763332132912) (lf 7600842271574581174406)) (node (lf 91277957943850287122137102) (lf 9371981911925203976236) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 138003474448404) (lf 1728595) (lf 1728595)) (node (lf 7852564565) (lf 846773496498749454) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410071) (lf 15436128358) (lf 104459913527358) (lf 3825410071)) (node (lf 6936804533563976614036) (lf 117659824472116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384981) (lf 103365904982064) (lf 14564384981) (lf 14564384981)) (node (lf 3547567) (lf 846777894947979284) (lf 3547567) (lf 3547567))) (node (node (lf 88521290481808) (lf 963886874261880860) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551866543) (lf 12482986042) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 1022435875957178438) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424565) (lf 891795195900248086) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 990883188224344096) (lf 155659)) (node (lf 99517145063587) (lf 1144052852273938460) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624729795) (lf 125358016593996) (lf 13624729795) (lf 13624729795)) (node (lf 15638257865) (lf 5903597691702104670220) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454317793767374980) (lf 3391859) (lf 8560081975002093977638) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 125354929586206) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 1022407284762116108) (lf 13758980291) (lf 13758980291)) (node (lf 16040927409) (lf 990896381021896716) (lf 16040927409) (lf 16040927409))) (node (node (lf 1204243) (lf 11678031918) (lf 7969885253729721565240) (lf 1204243)) (node (lf 8781505959783715651726) (lf 9371783754641110941742) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510330785989) (lf 140752723296278) (lf 121510330785989) (lf 121510330785989)) (node (lf 139654554501334) (lf 1153025967741452302) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 6107389981) (lf 954857684640038940) (lf 140750642462788) (lf 6107389981)) (node (lf 11511025036863824265240) (lf 927853678659469366) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825364451359) (lf 124806918438968) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277077) (lf 990910675210141716) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3490125) (lf 972880884343177248) (lf 1335443)) (node (lf 56628540203047) (lf 95668115193886) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 1135020364117262414) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941731) (lf 990873291277369356) (lf 1941731) (lf 1941731))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 140748629082150) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 94564040228908) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793800333) (lf 1022399588314824718) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007735) (lf 6789068429939049660430) (lf 1007735) (lf 1007735))) (node (node (lf 83418980840614172431630340) (lf 1026922978548154426) (lf 104466221875262) (lf 83418980840614172431630340)) (node (lf 3959857203) (lf 1135002771931217966) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834291348) (lf 137999447474208) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664395965) (lf 1153049057485979662) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6375612447) (lf 112155286749212) (lf 127550328914000) (lf 6375612447)) (node (lf 1126003273486450858) (lf 1035945568885194806) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1859683) (lf 124809066807384) (lf 1859683) (lf 1859683)) (node (lf 3522845) (lf 7305658333195195957270) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1171591) (lf 3277145) (lf 120957017128992) (lf 1171591)) (node (lf 3288670247) (lf 7600896314765679738910) (lf 3288670247) (lf 3288670247)) (node (lf 127008023060679) (lf 9372081013107238862932) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693613) (lf 7010483400919983849484) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370651179753903570950) (lf 116557292929052) (lf 972880885416919088) (lf 81605370651179753903570950)) (node (lf 1433647) (lf 9371873825534146887724) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 140754333843470) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023603) (lf 7305631307199385174030) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 14362001413) (lf 127558114312296) (lf 84023517546408279781031942)) (node (lf 101716973740181) (lf 9371783757939645825076) (lf 101716973740181) (lf 101716973740181)) (node (lf 972895731106496662) (lf 103365233893414) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1148555360443678910) (lf 8560009907512451268628) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 105014166282383) (lf 954875276826345500) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228309023) (lf 9298077849736501100602) (lf 4228309023) (lf 4228309023)) (node (lf 130307766132901) (lf 138003474792510) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375405) (lf 1153022669743390742) (lf 3375405) (lf 3375405)))) (node (node (node (lf 79791760605869320014184452) (lf 3408231) (lf 1153018272636338212) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 113260301500446) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 17046683738) (lf 5973286981) (lf 5973286981)) (node (lf 7449927759) (lf 846773496364531724) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731791) (lf 1134993975837704197) (lf 140752253747248) (lf 2214731791)) (node (lf 97318524510351) (lf 7822230230848925761582) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430150867) (lf 1022405086409916438) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 1153018271159943182) (lf 16980549845) (lf 16980549845))) (node (node (lf 5972893717) (lf 16912449543) (lf 1153040264614051902) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 1144013269855060020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564368585) (lf 1022424879364341808) (lf 14564368585) (lf 14564368585)) (node (lf 3227913) (lf 828743701605318676) (lf 3227913) (lf 3227913))) (node (node (lf 2886000675) (lf 117653784674332) (lf 2886000675) (lf 2886000675)) (node (lf 139650796044462) (lf 9371972912422530613306) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805324288199) (lf 140752723689542) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424567) (lf 990910675344359446) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 792721500716531744) (lf 548883)) (node (lf 125906229436579) (lf 7895981169550786134046) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412161093) (lf 9372081008709192351820) (lf 46734412161093) (lf 46734412161093)) (node (lf 1049465172316979368) (lf 990869992742436876) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 122891) (lf 3252619) (lf 7231952430489609371686) (lf 122891)) (node (lf 26941055082509) (lf 9298194927933650157598) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 124807187365900) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17248919729) (lf 1153029266142167052) (lf 17248919729) (lf 17248919729))) (node (node (lf 10134659219) (lf 98964972716084) (lf 120958627741752) (lf 10134659219)) (node (lf 3288719405) (lf 7896134300734210031662) (lf 3288719405) (lf 3288719405)) (node (lf 134704738771141) (lf 1022418281220735008) (lf 134704738771141) (lf 134704738771141)) (node (lf 1007675) (lf 1153029266276384782) (lf 1007675) (lf 1007675))) (node (node (lf 10404369013426501156882) (lf 11543085084) (lf 140750776565830) (lf 10404369013426501156882)) (node (lf 101716906541208) (lf 1135019264605519926) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364353055) (lf 124806918553656) (lf 69825364353055) (lf 69825364353055)) (node (lf 3211543) (lf 140752253517844) (lf 3211543) (lf 3211543)))) (node (node (node (lf 106501) (lf 3211601) (lf 990896382364074016) (lf 106501)) (node (lf 88859811120685952419553286) (lf 98966650126366) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172895966150788) (lf 9371972923417646891086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958115) (lf 5903633720499123699724) (lf 1958115) (lf 1958115))) (node (node (lf 95117487743115) (lf 3506559) (lf 846777896827027504) (lf 95117487743115)) (node (lf 130304812916909) (lf 7896044227642150830124) (lf 130304812916909) (lf 130304812916909)) (node (lf 990904631520952460) (lf 1022413881966198798) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811091) (lf 1153002877996924942) (lf 811091) (lf 811091))) (node (node (lf 117110136316053) (lf 12483354682) (lf 120959433932868) (lf 117110136316053)) (node (lf 12148170899) (lf 126455514972206) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1022413883442593828) (lf 48934106488855) (lf 48934106488855)) (node (lf 9335178535360133824700) (lf 990874391325884436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 52231030448159) (lf 6040240156) (lf 140751984640088) (lf 52231030448159)) (node (lf 139100906021037) (lf 126450683035702) (lf 139100906021037) (lf 139100906021037)) (node (lf 811043) (lf 12617277534) (lf 811043) (lf 811043)) (node (lf 3277089) (lf 846773497035620374) (lf 3277089) (lf 3277089)))) (node (node (node (lf 139271) (lf 3440987) (lf 972865486751203360) (lf 139271)) (node (lf 3825541157) (lf 8412553054010376405022) (lf 3825541157) (lf 3825541157)) (node (lf 127008023109831) (lf 125358687682646) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941733) (lf 720652912501719052) (lf 1941733) (lf 1941733))) (node (node (lf 113810124972175) (lf 126450682527751) (lf 140750106263600) (lf 113810124972175)) (node (lf 26941189316623) (lf 9298122878036193493036) (lf 26941189316623) (lf 26941189316623)) (node (lf 130855776862350) (lf 1022418280415428628) (lf 130855776862350) (lf 130855776862350)) (node (lf 1859795) (lf 1153009475066789902) (lf 1859795) (lf 1859795))) (node (node (lf 711652314142883974) (lf 737285) (lf 140753059151976) (lf 711652314142883974)) (node (lf 103916265447589) (lf 7896134304032744914996) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 1022425978204897318) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105597) (lf 990882087907393556) (lf 2105597) (lf 2105597))) (node (node (lf 104464343359630) (lf 1135019264605519900) (lf 104464343359630) (lf 104464343359630)) (node (lf 8523341855) (lf 113262180548666) (lf 8523341855) (lf 8523341855)) (node (lf 134705543946405) (lf 1022425980218163268) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522861) (lf 103364160110614) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384583) (lf 3178857) (lf 828752497698340900) (lf 1384583)) (node (lf 1400875) (lf 8412670147600688250910) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 139653278580836) (lf 7047159881) (lf 7047159881)) (node (lf 7449731119) (lf 846777894411108364) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 918828887084204039) (lf 972880885953790008) (lf 3288473613)) (node (lf 105015240155279) (lf 963865983540707374) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 103364160151574) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 828740402130911246) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893333) (lf 17046683655) (lf 140750239809598) (lf 10268893333)) (node (lf 34638441930775) (lf 138550545711156) (lf 34638441930775) (lf 34638441930775)) (node (lf 6376087627) (lf 138003474677808) (lf 6376087627) (lf 6376087627)) (node (lf 3195149) (lf 120958896734228) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 1135024762163740700) (lf 12013838499) (lf 12013838499)) (node (lf 4228325425) (lf 9372080998813587701818) (lf 4228325425) (lf 4228325425)) (node (lf 135805189808295) (lf 127558583386192) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277113) (lf 140752253534230) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 7010591498306157215776) (lf 1204357)) (node (lf 125906229502117) (lf 9297933719155262193694) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 9371900865823608832078) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892971) (lf 6124985642184786214924) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 3375485) (lf 120958896881702) (lf 11476787339)) (node (lf 11068532857727317475340) (lf 9372080983420424912926) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 124803965648908) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723297968) (lf 140746884251660) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 14161207443) (lf 12080021511) (lf 972878680890736696) (lf 14161207443)) (node (lf 11879702701) (lf 116559910174766) (lf 11879702701) (lf 11879702701)) (node (lf 121510330671253) (lf 1130507970812559392) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072701) (lf 1153030365788028942) (lf 2072701) (lf 2072701))) (node (node (lf 2214830093) (lf 1035923578652311580) (lf 140752253927494) (lf 2214830093)) (node (lf 11585104751532957909034) (lf 113255738097718) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17248788641) (lf 104466221916222) (lf 17248788641) (lf 17248788641)) (node (lf 3326231) (lf 846764700942467094) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1155205) (lf 3342673) (lf 7969876233336327274528) (lf 1155205)) (node (lf 127005338427555) (lf 927828389891850270) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687948871) (lf 139651802185806) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 7010438364923710062604) (lf 1859787) (lf 1859787))) (node (node (lf 918813498284261508) (lf 86870478536732) (lf 990893084902883376) (lf 918813498284261508)) (node (lf 130303739076749) (lf 9371783753541599313964) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 1130507969604599822) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 846759202847375374) (lf 2023669) (lf 2023669))) (node (node (lf 954862087049461892) (lf 13690830855) (lf 140750777450566) (lf 954862087049461892)) (node (lf 31339638464533) (lf 139649654702126) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 1022424878559035428) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902398014) (lf 6493974571253223391252) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4228112399) (lf 139646432886812) (lf 4228112399) (lf 4228112399)) (node (lf 138551150198956) (lf 15435874358) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859747) (lf 127558584074344) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 846777895082197014) (lf 3227941) (lf 3227941)))) (node (node (node (lf 204805) (lf 3277151) (lf 140748226543648) (lf 204805)) (node (lf 7046897705) (lf 7600977379558972555294) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489772093574) (lf 138552827412566) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16980484325) (lf 7231862344203410636812) (lf 16980484325) (lf 16980484325))) (node (node (lf 113811198828687) (lf 1105948) (lf 1153029268558086192) (lf 113811198828687)) (node (lf 34637770711055) (lf 1144008871808548908) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396576851988690042896) (lf 1022425976996937748) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007157) (lf 6789149494732342476814) (lf 2007157) (lf 2007157))) (node (node (lf 963857191810515078) (lf 15301910628) (lf 891817185193279550) (lf 963857191810515078)) (node (lf 134702591025317) (lf 9371873829932193398836) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549287205854937112) (lf 124805710594086) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3293443) (lf 846773496901402644) (lf 3293443) (lf 3293443))) (node (node (lf 2214846493) (lf 113255738097692) (lf 2214846493) (lf 2214846493)) (node (lf 69823216672815) (lf 9371900854828492554298) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003056068993060733092) (lf 124807723860036) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178801) (lf 1153025968278323222) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1384581) (lf 3359083) (lf 140750106165284) (lf 1384581)) (node (lf 11745468587) (lf 8412679154799943008286) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 9372081023002843512934) (lf 14564270277) (lf 14564270277)) (node (lf 1958063) (lf 990893082486964236) (lf 1958063) (lf 1958063))) (node (node (lf 5436219409) (lf 1035922481221517356) (lf 990896383974686776) (lf 5436219409)) (node (lf 105015105904783) (lf 1135002771930923054) (lf 105015105904783) (lf 105015105904783)) (node (lf 46734814781461) (lf 1022424877619511318) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800663) (lf 1153022669206519822) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780629) (lf 927828389891653660) (lf 8560181070686570725444) (lf 10805780629)) (node (lf 93696104730989123407855654) (lf 927843783054671926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353229) (lf 140752723509296) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 855765299369590804) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 138546787336220) (lf 1351717) (lf 1351717)) (node (lf 1441185969377509408) (lf 954875277229064268) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1908841) (lf 1044959922616074328) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 6493992592248802672672) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 6494001599448057430048) (lf 90119)) (node (lf 88255274414891845003001860) (lf 1144040757645852700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 13690945612) (lf 4765294659) (lf 4765294659)) (node (lf 1621353596925313064) (lf 17181728988) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 1384601) (lf 3285391) (lf 6789194543922755797030) (lf 1384601)) (node (lf 12550791339) (lf 10603937822) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 1022398488668962828) (lf 6107537483) (lf 6107537483)) (node (lf 17114718383) (lf 120958896668684) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456909) (lf 95666437537838) (lf 882806688343162936) (lf 11879456909)) (node (lf 7010555477762724118670) (lf 8412553062806469427246) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308434414017740820) (lf 124804636852246) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783975) (lf 855761999895183374) (lf 17114783975) (lf 17114783975))) (node (node (lf 14564139161) (lf 94561624227868) (lf 1153040265016705092) (lf 14564139161)) (node (lf 31339772813353) (lf 12482723894) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232909938719) (lf 1022421581366280248) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178773) (lf 120956211822612) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3375437) (lf 1153022670414479392) (lf 1204363)) (node (lf 8412526040113757855876) (lf 7600842271570151194654) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840311491) (lf 9298122896727891165262) (lf 125907840311491) (lf 125907840311491)) (node (lf 614443) (lf 7231790286609372577804) (lf 614443) (lf 614443))) (node (node (lf 24740957921293) (lf 3506557) (lf 990899681301659686) (lf 24740957921293)) (node (lf 103915460059301) (lf 9297942734051098345516) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 1044959917515800588) (lf 112713566560397) (lf 112713566560397)) (node (lf 958563) (lf 140752253452300) (lf 958563) (lf 958563))) (node (node (lf 46732801187861) (lf 1089590) (lf 104466221760574) (lf 46732801187861)) (node (lf 797232803100295312) (lf 9371909855430677545006) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9003002018649834406036) (lf 124809335013408) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436586065756268) (lf 120955809284110) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214846487) (lf 12080021532) (lf 14764720208) (lf 2214846487)) (node (lf 9224227824150620029098) (lf 963886874261880886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17181671584) (lf 12617277520) (lf 17181671584) (lf 17181671584)) (node (lf 3440925) (lf 990882088041611286) (lf 3440925) (lf 3440925)))) (node (node (node (lf 188423) (lf 3178841) (lf 990900780410650656) (lf 188423)) (node (lf 1035923583015338118) (lf 1134993975837900830) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118210990497987) (lf 125358553464916) (lf 118210990497987) (lf 118210990497987)) (node (lf 9224444023323630321834) (lf 6493974566855176880140) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 43432789811215) (lf 9060139036) (lf 882808892869345328) (lf 43432789811215)) (node (lf 8707709976289488486540) (lf 7896134299634698403884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 124809334865934) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056439) (lf 6789122473134578204686) (lf 2056439) (lf 2056439))) (node (node (lf 84023517438318590189256710) (lf 14228168788) (lf 118759873036376) (lf 84023517438318590189256710)) (node (lf 11363716797751741415444) (lf 7600896326860307644468) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 118211661586583) (lf 140752723410980) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061709118619886) (lf 7969714097152671875092) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 52231030431759) (lf 12482723868) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228341791) (lf 7896125300132025040954) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304280612) (lf 1022424880303865918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260711) (lf 7969822184643240591382) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335897) (lf 3457381) (lf 792723699739787300) (lf 335897)) (node (lf 11879653541) (lf 9371864810638310735902) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 1135033558256894042) (lf 5973286983) (lf 5973286983)) (node (lf 15906480301) (lf 7010510422517748121612) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600842271574514024582) (lf 10604290078) (lf 140749300170800) (lf 7600842271574514024582)) (node (lf 91277957943849737030778894) (lf 138550008840236) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 124804502634516) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 7305703364793423233038) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893719) (lf 15435874311) (lf 140750239694910) (lf 5972893719)) (node (lf 9002857885867424759972) (lf 9298122882434240004148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441764553) (lf 124807187660848) (lf 119311441764553) (lf 119311441764553)) (node (lf 3383707) (lf 828743700665794580) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 1035944469373550620) (lf 1335331) (lf 1335331)) (node (lf 140200551866527) (lf 1135009369000984634) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798886) (lf 124809335324742) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473717) (lf 120956346040342) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 1153012774809681952) (lf 286731)) (node (lf 125905424130211) (lf 6420241643651337650206) (lf 125905424130211) (lf 125905424130211)) (node (lf 14161600707) (lf 9298194953222417596492) (lf 14161600707) (lf 14161600707)) (node (lf 15638257833) (lf 6789041407241773760524) (lf 15638257833) (lf 15638257833))) (node (node (lf 1138699) (lf 3424627) (lf 1153018272770555942) (lf 1138699)) (node (lf 6862972516324592599178) (lf 9298185920734395400222) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980235) (lf 1022408384273760268) (lf 13758980235) (lf 13758980235)) (node (lf 17248936113) (lf 855760901323079692) (lf 17248936113) (lf 17248936113))) (node (node (lf 1543675923) (lf 98964972421172) (lf 990900782021263416) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 8486421103894734667822) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330785941) (lf 1022407286104293408) (lf 121510330785941) (lf 121510330785941)) (node (lf 1024123) (lf 7305793436785970806798) (lf 1024123) (lf 1024123))) (node (node (lf 6107389983) (lf 963864884028997660) (lf 972886377069412422) (lf 6107389983)) (node (lf 101716906541208) (lf 112156226453558) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364418639) (lf 1022435875017654328) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293461) (lf 972858889681436692) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3539277) (lf 120958896832544) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 9297942726354516951070) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 1144027563506221134) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056429) (lf 666609716973174796) (lf 2056429) (lf 2056429))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 990910676418101286) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 11543167020) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1022405085873045518) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 846758103335731214) (lf 974947) (lf 974947))) (node (node (lf 83418980840616371656237060) (lf 12482723845) (lf 140750240579646) (lf 83418980840616371656237060)) (node (lf 3959873587) (lf 1144009971320176686) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1044959918857977888) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131228) (lf 5903633724897170210836) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 18144022421519) (lf 113254932594716) (lf 17180639312) (lf 18144022421519)) (node (lf 1126004372998078634) (lf 14362001462) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 827491) (lf 14765490275) (lf 827491) (lf 827491)) (node (lf 3178785) (lf 990883187553255446) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3342681) (lf 87967239110688) (lf 1237127)) (node (lf 3825541159) (lf 7822257243650597011486) (lf 3825541159) (lf 3825541159)) (node (lf 118211393151171) (lf 14362034262) (lf 118211393151171) (lf 118211393151171)) (node (lf 8389501005) (lf 720652911562194956) (lf 8389501005) (lf 8389501005))) (node (node (lf 81605370723245044590043142) (lf 8926216220) (lf 120958896963632) (lf 81605370723245044590043142)) (node (lf 26941189349415) (lf 954857685043019820) (lf 26941189349415) (lf 26941189349415)) (node (lf 130855776895174) (lf 1022405086275698708) (lf 130855776895174) (lf 130855776895174)) (node (lf 2056419) (lf 720654011073822734) (lf 2056419) (lf 2056419))) (node (node (lf 118207768879251) (lf 14362386518) (lf 17181671612) (lf 118207768879251)) (node (lf 103915996995749) (lf 918833286070501428) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108004270019068054) (lf 124807187578918) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17249067261) (lf 1153009475469443092) (lf 17249067261) (lf 17249067261))) (node (node (lf 105014031999119) (lf 112156226453532) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341879) (lf 7822347331036307374138) (lf 8523341879) (lf 8523341879)) (node (lf 134705812644037) (lf 138001460740158) (lf 134705812644037) (lf 134705812644037)) (node (lf 3391789) (lf 855787293360242710) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1106053) (lf 3424615) (lf 7231952429390097743908) (lf 1106053)) (node (lf 15637815465) (lf 9298086841542593069086) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 1144052852273938522) (lf 7047028805) (lf 7047028805)) (node (lf 7449927727) (lf 792710505600253964) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 783720902088310828) (lf 140749300285488) (lf 3288473615)) (node (lf 105015240155303) (lf 98967723868206) (lf 105015240155303) (lf 105015240155303)) (node (lf 14295916739) (lf 1022408384944848918) (lf 14295916739) (lf 14295916739)) (node (lf 16980549813) (lf 846777894545326094) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825475609) (lf 16912539772) (lf 120959030509630) (lf 3825475609)) (node (lf 9002857885867424645268) (lf 125356405981236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564368537) (lf 1022425978875985968) (lf 14564368537) (lf 14564368537)) (node (lf 3260681) (lf 1153022669609173012) (lf 3260681) (lf 3260681))) (node (node (lf 3422871587) (lf 1026938369496236060) (lf 3422871587) (lf 3422871587)) (node (lf 139650796044446) (lf 126456320278586) (lf 139650796044446) (lf 139650796044446)) (node (lf 135805324288167) (lf 124809065988176) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473719) (lf 972859989193064470) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548899) (lf 3293509) (lf 990888685782564896) (lf 548899)) (node (lf 99517413531813) (lf 774706003366477854) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 7896161339924160348238) (lf 55531042054213) (lf 55531042054213)) (node (lf 909421) (lf 1152999579327774732) (lf 909421) (lf 909421))) (node (node (lf 9597722763) (lf 3449251) (lf 990893084231794726) (lf 9597722763)) (node (lf 11068262641749675245580) (lf 9371981904228622581790) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1679437) (lf 1022421578413490188) (lf 1679437) (lf 1679437)) (node (lf 17248886961) (lf 990900779068473356) (lf 17248886961) (lf 17248886961))) (node (node (lf 12013707411) (lf 1026919680013271092) (lf 101161378644024) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 113261375242286) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307415701) (lf 103364831240224) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072827) (lf 990900779202691086) (lf 2072827) (lf 2072827))) (node (node (lf 10404369013426501156874) (lf 1135001672419213340) (lf 972886377472131142) (lf 10404369013426501156874)) (node (lf 12416516248) (lf 1144026463994478646) (lf 12416516248) (lf 12416516248)) (node (lf 12913288357382309134366) (lf 1044959920468590648) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3227927) (lf 140747421237268) (lf 3227927) (lf 3227927)))) (node (node (node (lf 172037) (lf 3244369) (lf 855771896439357472) (lf 172037)) (node (lf 96218610196643) (lf 9371756724247253647390) (lf 96218610196643) (lf 96218610196643)) (node (lf 8412670172896167501956) (lf 126457662455886) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2056431) (lf 6124994649384040972300) (lf 2056431) (lf 2056431))) (node (node (lf 112711552835723) (lf 3539327) (lf 7010591507102250238000) (lf 112711552835723)) (node (lf 130304007577741) (lf 837764094731173932) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 1022418280012775438) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 5903633721598635327502) (lf 811059) (lf 811059))) (node (node (lf 810731505810817156) (lf 1026932871938015239) (lf 107764756758596) (lf 810731505810817156)) (node (lf 12550824099) (lf 9298194936729743179822) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470487) (lf 1022418281489170468) (lf 52232641470487) (lf 52232641470487)) (node (lf 2089087) (lf 1153003977911222292) (lf 2089087) (lf 2089087))) (node (node (lf 2080563215) (lf 126450682740764) (lf 17181671518) (lf 2080563215)) (node (lf 139100905971885) (lf 737334) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876195) (lf 15235252318) (lf 1876195) (lf 1876195)) (node (lf 3326241) (lf 990888685111476246) (lf 3326241) (lf 3326241)))) (node (node (node (lf 204807) (lf 3473755) (lf 8560262115688654241824) (lf 204807)) (node (lf 7046766629) (lf 102265185058846) (lf 7046766629) (lf 7046766629)) (node (lf 7896134315035445444742) (lf 9298185951520720978006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2072813) (lf 8560009903114404757516) (lf 2072813) (lf 2072813))) (node (node (lf 113811198713999) (lf 229381) (lf 990896383437815856) (lf 113811198713999)) (node (lf 61026184060967) (lf 9371909854331165917228) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071970524325265550) (lf 103364025933844) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1859763) (lf 7305649321597894688782) (lf 1859763) (lf 1859763))) (node (node (lf 7895918115861830975622) (lf 1089626) (lf 990899682912272446) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 927840485325258804) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 124805710479398) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 1153011674492731412) (lf 3162371) (lf 3162371))) (node (node (lf 855771900802154638) (lf 1144026463994478620) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 34638576148527) (lf 9298086856935755857978) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229124) (lf 124807723745348) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408175) (lf 140750106050582) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646727) (lf 3260777) (lf 8560118002699601379364) (lf 1646727)) (node (lf 3154485291) (lf 116558836432926) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 9372081021903331885156) (lf 13490512069) (lf 13490512069)) (node (lf 1958119) (lf 7231952416195958210572) (lf 1958119) (lf 1958119))) (node (node (lf 5435957261) (lf 954857687928700972) (lf 120958897029176) (lf 5435957261)) (node (lf 131404458762415) (lf 95663551856686) (lf 131404458762415) (lf 131404458762415)) (node (lf 963886882651390098) (lf 124807187447830) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1135041811574325428) (lf 7969822180245194080270) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10805780631) (lf 86865042718748) (lf 891820483728162884) (lf 10805780631)) (node (lf 31339772698647) (lf 139650057355316) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844703002698) (lf 124806381682736) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244301) (lf 103364025892884) (lf 3244301) (lf 3244301))) (node (node (lf 11476983971) (lf 1144031961552699420) (lf 11476983971) (lf 11476983971)) (node (lf 4228325409) (lf 113263388508236) (lf 4228325409) (lf 4228325409)) (node (lf 9076870068535266394310) (lf 17181728848) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309881) (lf 1044917583902130198) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 828750297735561248) (lf 1335429)) (node (lf 6641602578041397330052) (lf 9371720695450234617886) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 963883575995449422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909411) (lf 6493920523659648335884) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 3391869) (lf 1044938478783889446) (lf 13624270987)) (node (lf 11068532859376786243596) (lf 783720896786710572) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59928820162573) (lf 1022435872064864268) (lf 59928820162573) (lf 59928820162573)) (node (lf 140753462198448) (lf 990910674673270796) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 945853788350218387) (lf 1144013270325116980) (lf 1153040264211398712) (lf 945853788350218387)) (node (lf 11879702697) (lf 9371900848231422787630) (lf 11879702697) (lf 11879702697)) (node (lf 134705007206549) (lf 1022424878290599968) (lf 134705007206549) (lf 134705007206549)) (node (lf 1711436586065756268) (lf 120955809169422) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1946329101) (lf 11677319196) (lf 140750776680518) (lf 1946329101)) (node (lf 105016045559987) (lf 1035941170838618166) (lf 105016045559987) (lf 105016045559987)) (node (lf 17248755873) (lf 124807321976894) (lf 17248755873) (lf 17248755873)) (node (lf 3162395) (lf 7010483406417541988374) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1220741) (lf 3375445) (lf 990899680899006496) (lf 1220741)) (node (lf 783718705347707014) (lf 963857187447685150) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98530627489893313900199942) (lf 9372081009808703979598) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859755) (lf 990874390789013516) (lf 1859755) (lf 1859755))) (node (node (lf 7527046280383705464964) (lf 95666437472284) (lf 828759094768107568) (lf 7527046280383705464964)) (node (lf 130304812884109) (lf 918828888023990316) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232238784583) (lf 1022424877082640398) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056437) (lf 990874390923231246) (lf 2056437) (lf 2056437))) (node (node (lf 954862087250813060) (lf 13825064965) (lf 14765490256) (lf 954862087250813060)) (node (lf 64325255864341) (lf 9372080992216517935150) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748119) (lf 1022435873675477028) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544365527102) (lf 6789122476433113088020) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6375596047) (lf 918836583665713180) (lf 6375596047) (lf 6375596047)) (node (lf 138551150149804) (lf 1144040757645852726) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876069) (lf 17181409379) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 7010591492808599076886) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335877) (lf 3318163) (lf 6789149506826970382372) (lf 335877)) (node (lf 11342766245) (lf 7896125284738862252062) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 139652339056726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676941) (lf 990882087370522636) (lf 15906676941) (lf 15906676941))) (node (node (lf 6420178585566483398790) (lf 86870479028254) (lf 891809489551409200) (lf 6420178585566483398790)) (node (lf 91276186993368266130636814) (lf 125355869110316) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513254010252525584) (lf 124804502519828) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8389566565) (lf 7305658328797149446158) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 15301640199) (lf 891817186132803646) (lf 1253401)) (node (lf 134702591025301) (lf 7896161325630509187124) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691760790363645214744) (lf 1044959919260631078) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3416479) (lf 792714903646765076) (lf 3416479) (lf 3416479))) (node (node (lf 10625473221738958618640) (lf 13825064988) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216672799) (lf 117660227125306) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074083391570215076) (lf 1044959921273897028) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244337) (lf 990899680227917846) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646725) (lf 3391851) (lf 990896382632509476) (lf 1646725)) (node (lf 11611234467) (lf 117658348077086) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 139654889193596) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 828739303558807564) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956877) (lf 11543085061) (lf 855785090578890808) (lf 9731956877)) (node (lf 105015105872015) (lf 1144009971319881774) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972254741) (lf 1022425977131155478) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 855787292823371790) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393365) (lf 963857187447488540) (lf 972885277557784644) (lf 12416393365)) (node (lf 93696104730989123407855638) (lf 954865381221548086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053717709) (lf 140749300523056) (lf 139103053717709) (lf 139103053717709)) (node (lf 3211535) (lf 1153025968144105492) (lf 3211535) (lf 3211535))) (node (node (lf 55528357437477) (lf 139646433181724) (lf 55528357437477) (lf 55528357437477)) (node (lf 175926021652528) (lf 116561923440716) (lf 175926021652528) (lf 175926021652528)) (node (lf 57731273498697) (lf 140752723837016) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473723) (lf 846766900636844064) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 6789149504627947126816) (lf 155655)) (node (lf 88255274414894044026257412) (lf 16912449564) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13356277955) (lf 1135019264605634636) (lf 13356277955) (lf 13356277955)) (node (lf 15638257893) (lf 17181728862) (lf 15638257893) (lf 15638257893))) (node (node (lf 1646745) (lf 3482023) (lf 846773498109362214) (lf 1646745)) (node (lf 11745452171) (lf 1134993975838195742) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 1022399588180606988) (lf 6107553867) (lf 6107553867)) (node (lf 16040714415) (lf 103363489021964) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879587985) (lf 837765197128482862) (lf 1153029269094957112) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 102266258800686) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530437) (lf 137998776385558) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783959) (lf 990896381156114446) (lf 17114783959) (lf 17114783959))) (node (node (lf 3959676957) (lf 918828887084204060) (lf 120959433162820) (lf 3959676957)) (node (lf 3825655849) (lf 1135009369000722486) (lf 3825655849) (lf 3825655849)) (node (lf 69825364451407) (lf 1022424879901212728) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 81370169344020) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3440973) (lf 855787294031331360) (lf 1335435)) (node (lf 1368103) (lf 7895990176750040891422) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 9371909873022863589454) (lf 117111747322053) (lf 117111747322053)) (node (lf 109412288176133264657432618) (lf 666609716033650700) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 42334217707533) (lf 3539325) (lf 882796792738512934) (lf 42334217707533)) (node (lf 95119232770189) (lf 9371729710346070769708) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 140752723214348) (lf 121509793849485) (lf 121509793849485)) (node (lf 958547) (lf 140746884366348) (lf 958547) (lf 958547))) (node (node (lf 83417800140907063963435012) (lf 442375) (lf 972881985733853246) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 1035923578652672046) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 138003474546720) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224653501) (lf 140752253468686) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214846479) (lf 1144013269854748700) (lf 127558113624144) (lf 2214846479)) (node (lf 1126004373065261234) (lf 14227767350) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17181638816) (lf 15235252304) (lf 17181638816) (lf 17181638816)) (node (lf 3473693) (lf 738672808569372694) (lf 3473693) (lf 3473693)))) (node (node (node (lf 319495) (lf 3211609) (lf 891800693458386976) (lf 319495)) (node (lf 1384489) (lf 1144001175226859550) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 138552693194836) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501029) (lf 6789122472035066576908) (lf 8389501029) (lf 8389501029))) (node (node (lf 43433863667727) (lf 112159246352412) (lf 891816092124102704) (lf 43433863667727)) (node (lf 8707709974640019669132) (lf 113261241024556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644899552838074382) (lf 124804099981326) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023651) (lf 846764700405596174) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 14227767303) (lf 140751985410136) (lf 84023517546404981246148614)) (node (lf 103916265447603) (lf 7896044232040197341236) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804116066455) (lf 1022413883576811558) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061709118619838) (lf 990879888884105236) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 88521357582479) (lf 1135009369000722460) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341883) (lf 918836584605384762) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076771388835266596) (lf 124807321092158) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 990893083158052886) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598041) (lf 3506533) (lf 990888686051000356) (lf 598041)) (node (lf 12416524453) (lf 7896134291938117009438) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 1144040757645852762) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 990883186882166796) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 10603446279) (lf 1153040263674527792) (lf 1187857)) (node (lf 97318524510375) (lf 139649520484396) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107603027) (lf 1044959918052671508) (lf 6107603027) (lf 6107603027)) (node (lf 7852433461) (lf 792711605111881742) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214797333) (lf 16912449541) (lf 990910678028714046) (lf 2214797333)) (node (lf 9002857885867424759956) (lf 9371909858729212428340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 103365905178672) (lf 14564384969) (lf 14564384969)) (node (lf 3178761) (lf 7969822183543728963604) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 14227767324) (lf 2617548835) (lf 2617548835)) (node (lf 140200551768223) (lf 1144016568389943354) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563297027211302) (lf 124807858077766) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522869) (lf 82469680971798) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 6789194540624220913696) (lf 548875)) (node (lf 99517413499043) (lf 6862963501421172195358) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 138552156323916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638241481) (lf 846754804666581004) (lf 15638241481) (lf 15638241481))) (node (node (lf 1006739467) (lf 3473779) (lf 846777896155938854) (lf 1006739467)) (node (lf 1417261) (lf 9371972897029367824414) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 1022418279878557708) (lf 13893198019) (lf 13893198019)) (node (lf 17248919785) (lf 1153025967607234572) (lf 17248919785) (lf 17248919785))) (node (node (lf 172051) (lf 954862085975212084) (lf 891813887597920312) (lf 172051)) (node (lf 8781505959233624260750) (lf 9298077843139431333934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510599237829) (lf 1022408385615937568) (lf 121510599237829) (lf 121510599237829)) (node (lf 1040507) (lf 882783597659455502) (lf 1040507) (lf 1040507))) (node (node (lf 10404224882845128212490) (lf 94564040146972) (lf 120959567265862) (lf 10404224882845128212490)) (node (lf 12416614568) (lf 1035940071326974006) (lf 12416614568) (lf 12416614568)) (node (lf 52232641437727) (lf 124809335210040) (lf 52232641437727) (lf 52232641437727)) (node (lf 3326229) (lf 120956211937300) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597603) (lf 3457359) (lf 103364831199264) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 9371729702649489375262) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 125358150811726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941707) (lf 8559955859918876213260) (lf 1941707) (lf 1941707))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 140752253665318) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 1144008871808253996) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 1022407284896333838) (lf 130306960629901) (lf 130306960629901)) (node (lf 974931) (lf 990873291411587086) (lf 974931) (lf 974931))) (node (node (lf 99516071190675) (lf 12483338298) (lf 107764756643908) (lf 99516071190675)) (node (lf 12550840499) (lf 125356003328046) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 140752723378208) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445872513900345131196) (lf 6789077440436839301140) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52229017165847) (lf 116553870131228) (lf 120960775340120) (lf 52229017165847)) (node (lf 103916399665325) (lf 1135024762163740726) (lf 103916399665325) (lf 103916399665325)) (node (lf 843875) (lf 15235514556) (lf 843875) (lf 843875)) (node (lf 3211553) (lf 747680007824130070) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3359067) (lf 1044923081460154400) (lf 1368199)) (node (lf 7046766631) (lf 7896044219945569435678) (lf 7046766631) (lf 7046766631)) (node (lf 127007486173379) (lf 1135024762163773526) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389500973) (lf 7969714092754625363980) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370723245044522893318) (lf 125353251864604) (lf 103365904941104) (lf 81605370723245044522893318)) (node (lf 26941189349391) (lf 116559775957036) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071970524325265550) (lf 1022407285298987028) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056403) (lf 990879888481452046) (lf 2056403) (lf 2056403))) (node (node (lf 118208171548823) (lf 14362402902) (lf 127555966140510) (lf 118208171548823)) (node (lf 103915996995733) (lf 112162266251316) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076770979996205891734) (lf 1022421580158320678) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249067261) (lf 846766899831537684) (lf 17249067261) (lf 17249067261))) (node (node (lf 87971601760398) (lf 1035940071326973980) (lf 87971601760398) (lf 87971601760398)) (node (lf 4228243487) (lf 7896134307331279798330) (lf 4228243487) (lf 4228243487)) (node (lf 134705812644005) (lf 1044959920871243838) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440941) (lf 103364159995926) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1187975) (lf 3457383) (lf 7305739405685070168100) (lf 1187975)) (node (lf 15637881001) (lf 9371873817837565493278) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 9371981942711529554020) (lf 5973352521) (lf 5973352521)) (node (lf 8523735119) (lf 990888684440387596) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 94566925910060) (lf 855787295641944120) (lf 5435957263)) (node (lf 97318524477583) (lf 9371756733043346669614) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 1022413882503069718) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 7010591488410552565774) (lf 16443547861) (lf 16443547861))) (node (node (lf 5972959257) (lf 17046683653) (lf 1044956072580546622) (lf 5972959257)) (node (lf 31339772796967) (lf 9371972909123995729972) (lf 31339772796967) (lf 31339772796967)) (node (lf 977398781112287384) (lf 124806381568048) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293449) (lf 855787293226024980) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 1035945568885194780) (lf 11208532131) (lf 11208532131)) (node (lf 1144019321196232862) (lf 138550948364346) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108608413863) (lf 15235514448) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522871) (lf 1153040261929697302) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 1153018272367902752) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 8486276979910565527582) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042086981) (lf 8412670173988967317582) (lf 55531042086981) (lf 55531042086981)) (node (lf 893027) (lf 5903624713299868942348) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 3187075) (lf 8560118003799113007142) (lf 11476770955)) (node (lf 11068532859376786292772) (lf 138549069316126) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921869) (lf 1022424876948422668) (lf 44535388921869) (lf 44535388921869)) (node (lf 140753462198504) (lf 120955674951692) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 14161191059) (lf 12080021509) (lf 140749837041720) (lf 14161191059)) (node (lf 97318524526761) (lf 9298086850338686091310) (lf 97318524526761) (lf 97318524526761)) (node (lf 134704738771093) (lf 124807187529760) (lf 134704738771093) (lf 134704738771093)) (node (lf 2089211) (lf 891790797853736974) (lf 2089211) (lf 2089211))) (node (node (lf 10404369013426501074954) (lf 1144008871808172060) (lf 8560262136579375169606) (lf 10404369013426501074954)) (node (lf 101716906541208) (lf 954876376337989686) (lf 101716906541208) (lf 101716906541208)) (node (lf 17248788697) (lf 140749837197368) (lf 17248788697) (lf 17248788697)) (node (lf 3277079) (lf 6125039690877872898070) (lf 3277079) (lf 3277079)))) (node (node (node (lf 303109) (lf 3260753) (lf 1153025968949411872) (lf 303109)) (node (lf 127004935774371) (lf 837756396002263070) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630279) (lf 9298194954321929224270) (lf 1630279) (lf 1630279)) (node (lf 1958091) (lf 6789077436038792790028) (lf 1958091) (lf 1958091))) (node (node (lf 112711552868493) (lf 1089543) (lf 7231952435987167510576) (lf 112711552868493)) (node (lf 103915460010125) (lf 102266124582956) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097464460) (lf 103363623280654) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 679987) (lf 6124994650483552600078) (lf 679987) (lf 679987))) (node (node (lf 954846693886673028) (lf 13690830853) (lf 140750643232836) (lf 954846693886673028)) (node (lf 12550824083) (lf 9371981913024715604014) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 103365099675684) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529118) (lf 6051252713483388846100) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4228112407) (lf 442396) (lf 4228112407) (lf 4228112407)) (node (lf 103916332548268) (lf 139646433181750) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892579) (lf 16845865054) (lf 1892579) (lf 1892579)) (node (lf 3178789) (lf 792716004097916950) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335879) (lf 3490139) (lf 120957017243680) (lf 335879)) (node (lf 3825606697) (lf 9297996769550045495326) (lf 3825606697) (lf 3825606697)) (node (lf 8486430125394151096454) (lf 9371972927815693402198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941709) (lf 1153009474932572172) (lf 1941709) (lf 1941709))) (node (node (lf 96217938911371) (lf 1089564) (lf 1153025970023153712) (lf 96217938911371)) (node (lf 34637904994319) (lf 11543461932) (lf 34637904994319) (lf 34637904994319)) (node (lf 1513254010252525640) (lf 124807187431444) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1728691) (lf 990882087504740366) (lf 1728691) (lf 1728691))) (node (node (lf 963853893275631750) (lf 139646433181703) (lf 882809986878046270) (lf 963853893275631750)) (node (lf 134702859493557) (lf 113261777895476) (lf 134702859493557) (lf 134702859493557)) (node (lf 1549287205854937160) (lf 120957419937830) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3195139) (lf 846767999343181844) (lf 3195139) (lf 3195139))) (node (node (lf 104464276177038) (lf 954876376337989660) (lf 104464276177038) (lf 104464276177038)) (node (lf 69823216705591) (lf 7896161328929044070458) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074085041039229092) (lf 1022435875822960708) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440943) (lf 990896381692985366) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1187973) (lf 3309929) (lf 1153022670682914852) (lf 1187973)) (node (lf 3959791659) (lf 9371900839435329765406) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 138553901154406) (lf 14564270279) (lf 14564270279)) (node (lf 2089199) (lf 828739302619283468) (lf 2089199) (lf 2089199))) (node (node (lf 3288604689) (lf 963864887183458348) (lf 103366441812024) (lf 3288604689)) (node (lf 131403519221903) (lf 1035923578652377134) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 138001326981142) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 990893082621181966) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 837756396002066460) (lf 990900782826569796) (lf 12416393367)) (node (lf 65424767508519) (lf 9372080995515052818484) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832804045) (lf 1044959919931719728) (lf 14832804045) (lf 14832804045)) (node (lf 3260685) (lf 140750106034196) (lf 3260685) (lf 3260685))) (node (node (lf 12013854883) (lf 125351037190172) (lf 12013854883) (lf 12013854883)) (node (lf 4228259873) (lf 9298086866831360507980) (lf 4228259873) (lf 4228259873)) (node (lf 9076870068535266394278) (lf 124809335472216) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359035) (lf 140747555454998) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 7969822190140798730272) (lf 1597573)) (node (lf 8412490009117514285188) (lf 783713200205316126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943860034904068) (lf 8412679181188222074958) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909387) (lf 6789068428839538032652) (lf 909387) (lf 909387))) (node (node (lf 909820592747806859) (lf 3416479) (lf 140750106181670) (lf 909820592747806859)) (node (lf 97318390292645) (lf 7895990184446622285868) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386436) (lf 124809334849548) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140753462165680) (lf 972854491634925580) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 1220629) (lf 102263507337270) (lf 120958627856440) (lf 1220629)) (node (lf 11879702673) (lf 8486466139891008454702) (lf 11879702673) (lf 11879702673)) (node (lf 134704470204565) (lf 1022425977802244128) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436586065756268) (lf 140747018469390) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 18143888187405) (lf 954862082686615580) (lf 118753564754000) (lf 18143888187405)) (node (lf 105016045559979) (lf 13825065014) (lf 105016045559979) (lf 105016045559979)) (node (lf 17181671640) (lf 107764756799556) (lf 17181671640) (lf 17181671640)) (node (lf 3195163) (lf 990879889018322966) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1351813) (lf 3424597) (lf 882793494203629600) (lf 1351813)) (node (lf 8486285992611741450374) (lf 86867458834462) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 117661971955796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056395) (lf 675616916227932172) (lf 2056395) (lf 2056395))) (node (node (lf 918828891447050372) (lf 98964972404764) (lf 8560118009296671146032) (lf 918828891447050372)) (node (lf 6936768500368374268044) (lf 8412634126500250615852) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523106831) (lf 1022425976594284558) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007267) (lf 675618015739559950) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 13825515598) (lf 12617236560) (lf 1237015)) (node (lf 11363716797751741530148) (lf 837768490630168628) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135804250415303) (lf 124809335046180) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457101795695841518534718) (lf 846764700808249364) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6375858207) (lf 927843783054671900) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 16912449590) (lf 1564735) (lf 1564735)) (node (lf 64328477483045) (lf 17181728956) (lf 64328477483045) (lf 64328477483045)) (node (lf 3309861) (lf 7231952421693516349462) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204817) (lf 3514795) (lf 990883188492779556) (lf 204817)) (node (lf 11879653543) (lf 918821191442595870) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 9372081014206750490710) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 738667311011233804) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600770206283894702214) (lf 1026907583170199557) (lf 1153030368069730352) (lf 7600770206283894702214)) (node (lf 91277957943850287122169894) (lf 9371972904725949218860) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513254010252492816) (lf 1022435872601735188) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8389566549) (lf 990883187016384526) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910037) (lf 1144039658134208519) (lf 1153030369009254462) (lf 1677910037)) (node (lf 103915996881045) (lf 954862083089530932) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549287205854838808) (lf 140752723427366) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3449251) (lf 990888684977258516) (lf 3449251) (lf 3449251))) (node (node (lf 10805829785) (lf 1135020364117164060) (lf 10805829785) (lf 10805829785)) (node (lf 69823216607263) (lf 9298122885732774887482) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892455) (lf 140752723673156) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 882787996645490710) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253521) (lf 3441003) (lf 990899681167441956) (lf 1253521)) (node (lf 12550774955) (lf 9298122870339612098590) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 124805710831654) (lf 15638143177) (lf 15638143177)) (node (lf 16040911055) (lf 1153022669072302092) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715087) (lf 11543814188) (lf 1153025970560024632) (lf 10805715087)) (node (lf 131404458746023) (lf 7600896323561772761134) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610133) (lf 124804636737558) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986798679) (lf 120958896685070) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877013) (lf 86867458637852) (lf 107758448410692) (lf 14563877013)) (node (lf 93696104730988573316399126) (lf 963872580610506806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138553297895628) (lf 140754334122032) (lf 138553297895628) (lf 138553297895628)) (node (lf 3244303) (lf 990899680093700116) (lf 3244303) (lf 3244303))) (node (node (lf 55528894341157) (lf 15301640220) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926021652512) (lf 117661435084876) (lf 175926021652512) (lf 175926021652512)) (node (lf 57731273498665) (lf 15235514462) (lf 57731273498665) (lf 57731273498665)) (node (lf 3506491) (lf 738678305187987488) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p38307 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x417601f804120ba425c2e09092a62b19d42fb5313a3d22012988c27505bd4c3e4438864a61b1c5c38c82f307dd4c2e33485e2a6131c5c38c82f307d51dae449876b00d51ed641d81dd10061ed2983c4df25b34b6403552e380d64b8c100530590c62254450530382ee022a176c2ed047d4c064228791912e1e4297fc86f10a94bf60c092e69117227c44586b8a5df07749778794a5f74bec09488470f0f22643c352fb88d6158297cc06b01564bde9758768a5eb04340a252078e2e481a3b9c17902a506560ca8772a5e722bc3f5c8950fd5223644a888d0d7121264498848a5e31eb43bdc8970ef54bbe44987b0a5a34bbc9688c4ea5df160c2c68c2aa5db20cc975c8990ee54ba60c192e7820e022a972c77311321e4a971c7b90ed14b862b0876d80d61db442552df80d6138496cd2d90ed54b76237816f0ac2138496dc84925b3224c41a52d786720e323ddc8930f754b568de83fca5a7061404552d18b0e3092967c31b259b19ec1854725a3821b7c392452b84a20802291c5230d8214aa965c40d080e1482964c64f0e454b1e19b833524dd2006400880b10b1492e38a924aa49b202c40047ed8fda21be443886e91531c4c1eb924c8fef22a43fb87398e1e1ce4358839aa58b47a444d52c38e260f0492652c18e321cbc36183a4a4a316bc92852bf8df219a439b52bd8876178a95dc26b072d4ae61898400a56f122425852b588fa022a959c5fb0d2d1e7644b879ca5631db403547f590ba1fd294fc563253d4abe38c83e30e914ab62f78612a557195c34b52a98eca1cda953c19b05314a9633d869c91032204313524f8cee1d1244ec7070e89214638686fb0e751d763ae889c8ecb1c4445488ad0eca1d7444d8851249e1864391525f8e221214326925ea5470a1432252a181b6134294fc4eb0a994a7636186d70a494a6e38c828507c61a141d286cb0e95213e455884e8e7b1c3c39e52998cde1cf294bc6770e914a56386864f06261c8c2009293913a227c40352918dfa1cea8e2c3d123894a3e27684ef00614a3606983248aa309b4192454b8aa21b242a5528b8ce21c3c37e83db0e714a2633c8644a50f19e426a52858922123c018471d8e1e1c7492a9280a507114c26652818e1e1be433487388bcf16bc2f3527f8b6e19fc22987090bf149f62449260a4f7098c12e85d6a4f316dc2dd823e90f71d9443d862690fb189c16f887d113e1f5242bc627113622ac43d47618ec2215a93bc64d24eb161c38792730e3a226c3b2884f1152476a939c587090e19bc38786a30d4e1cdc8f38574a4e3227c428526f891a122c018526d8e6e479e8f38850a4d721b445752698b7216ec01852678df6163439b5265914620a64438828a4c715ec3308730a4c3199490b525f915a1d7442888a90eca226c38e86a70ae949763878738a4b716d4374865b0bad496606d828507c20c2a92bc5b50cbe485a576caed07b62d0292ad2451151494e2f287d710db225443652518876179a927c7110aea1a9c390524d865a0e6a39bc70f0e6d492e2bc86eb0e59492645488ab1049491e42792459156226a3ecc8870fb1490e3ec88871161490611e8681048148fe027823d0d0247fa3b6c8850ed948f6203845685e3013c2f482f1047d0db601f825d03de08821b1c3630d860db291dc04f04be0bb411e40b980760ac405c52398f0e065644c87ae832706540058192a46f045c08a86d880bb018402e8091015548d619783a4a46719ec06080b90cae02641438644a4631b2c36b8548a0ab48c482a8471209148c6239846f209d410e232846f208548be01e817d011548b62f78479241948ae2db85f10c8948a60f7821f043a489e3788366a44b07bc10f522386ce0d8c37882690c2548861b386f30b9a10c290fc0510816122422a521b84be09741605041a4364104234904ea43b347c2318d20a43711c42369038a43311d425852178e3209fc3225215830a11fc90752138cfe484624486448003003c00084fd08313fe612582511ff14836027920ca41f013c130808aa41b09040178458a41706040f1520980a211e404552078e320fb2902c2b72401480e90080bb0cca0b02900c03b01711ee644c87b8a3f3013c8fc51ff84ba013c0f78240a3fb0bb48fb51fb809e09848fcc241003a022a8fbc04f04be090a40cc89710311c9630c87248ebf07fc3af51f58e2a196c374872ea3e747cc392889b0eca1fdc444839b0c461ae28f9c6170c3647c635c839b23df223444a87faa3db044c09d475f882e1b8c05485ad0b8e218c3af88278f9e209c8e78625094147ae34384d4a3d322ac3fb51e78eba22b28f2c44d0061473e32891cea39716b4372864b2395478e1c183fea3c30cbc1b551df83a20bcc0e745d58b6a17528eec79511261dfa8edc70f0cde121c39b86af0ae9202645a84010ec71d8c40451d98e46186c1cd51d78b6a10ac2ee51d58dc2193c38f51d38e1e1cec39e86a30c2a1c7a8e8c8ad0ff3227c3fc51cf81520a6a8e6c32b0735472e0ff85c6a3931c3c42788510eca1d7444d88ad0e3a185439b51c78ef6225c41851c58e1e1cec456875d10a2121432891c50d6615d28e2c70f0ce209d439c83918c4e22b444f887c871f0e44042838ea3870cd412051c18e22139c2ba51bf862619c41e883fd0e7246f640291bb915622a28dcc40b08b946de13c82771545) (ReplayFast.packedGroup 6 0x12142ba531984ca089298bc4870ae94c2e28092fd907e214a97ac4170b854b763418744a593040407152bd84ea218a948c40708b1494e287856ea46712148e0522980924dea910c04926ed480e0199316a3e7010491051db84ce0e4a8ecc70d23e546fe38691d89e73012c9ba47258e1a1c92455c03b2465227e01f9228913300ec90148978e1e46fa44ac5af24a5224e07c92dc91231bfc95e488f8b0e476a444c7192631221e3898f38910b011497a48838b5e4c2a176c04f05d9220613592fc8a5700dc29548798e1a4b2243ac1770719217e3879290827b00ec09e400188d600022e1c5ad0b85049e01a81268bc716bc2f14207806e081a101c0370405081601b8204840300dc100441b8072106a20cc0390831107601c841c815f00cc05740ab806602aa056c033015902c601980b0828f01140a34145808a05120a5c045029505260228148828701140a1412b806a04aa064c0430191032e02180ca819f010c06740cd80860332117c047045d08c60238230845b011c116412d806a04b220fc039083d082601b82088467011c1194129806a04a221fc049087d11060248440887b012421e44438092110a39dc70f0e751f3644f87cc8f47227c3d1477191561dc200bc885002d204e44288128f8b22143e247bd910a1ef23bbc8850eed20de44288748f0322143c0481f910a20da40ec885103d204644988108f87224c3e1479591261e523c4c8930f11202e449881c8fcf202c3f347d390161f4a3d5c80b0f55210e42f88429057217c41547a990be1ea2431c88711011f8e44a87e2907f225441f4817912a218a401c803102d21de4018878909b200c426483b900620ea411c8031045217642e88768fbf21743ef47c790ba1f1a3dfc85d0f7d1d5e44c8756901f2264407479f91321e7a3aac8970ea91f0644b87c08d73224435c487f911e1ae23b8c8890d71189e44186268edf21fc313406b8ee201aa3b4c76f00d51d9e3b4806a8eb31d9c03540178eb2005a3adc75b002d1d5e3ab8016a703105c32486e30942028416381fb0b8d4a66387929887371c4c1cd47238e1a1c8a39fc70f0e7d15d638885748b8b16b42e245c78b5a171a3afc6510ebd4d7e028935ea6bb012c9ae4773809a1dca98ac5b726294dfe32b932ea66f195c99b52cf84f64b3a94bc717252d493e38b924ea55f1a14957489d8e2e2272178c25f05e148fe12e923ea483013c92040b9820a02e293dc5b524f548f6028923ca4b31a1c92c52638e2a498a933c66f24cd48d638c9234a44b0974912522d84c648b211ec04f047908fe027823e8483013c1204245809e091222cc05108b11176028845c88af014422b445580a2115222dc05108b546e602891b88e8f1c5c3a347498e2e1d223a2c7170e891d2e38b874a8487013c121421f807e087a8e1c04f23850eb638c83ac817f00ec05f40bb807602ea0fcc5bb03f1103e2dc840e827700f409d4137807a04da09ac03d0269038602580e081cb012c07245f98b6e17e28f6c03d23d90556026815482af01340ab415b809a056a0acc04d02b1038e02580e281bb012c06e40df8096037a05ec03b0179030601d80c0827300f409c4153809a054a9bec03d0279175e2da85d68bb716d42ed45f78b6e17da2fac5b70be9087601f821c844b00fc1124221807e0882111c03f044510be020842e885b01042164433808210ca218c041086110d60208434874b1c641d243a78e320e9a1d4c71907510eae38c83aaa3ab1c348ea45d98b6a17622eec5b50bb91cce38a87328e631c54398472f8e2a1cba396c7150e594d663869358a6ab1c349aa53238cb24c8a93cc04f24f11d563aa8016a6f703ec9bb537981ee03ec80e537788c64c1a9bac0dd01364dce04e8644a6e301ac09387870ed14dbe22c85b9081a1b629b6c6d9023a4d9a9b5c63d05160a2436c936989e213cc01853678c7a4d9a97dc16b00724bea9b3c63b013e49a29b2d08721660dd47d95363a06243e41fc90d2a6c300b40128492a6bf102c22b535d813a037a9adc04b009e0c229acc7110e262f929abc64b03fe0a5a9aac7110e1e31b29a9d12307f2416a9a8c1cb0b4d4d3e78582d321454d360cd8e70a69706647b64b358ce219a459a534989d6149a9a3c49101b2027a9a2c1850719458e33c8f87891213427c1cf871d6212fc7c1515d9e12458c25f915ca6873e7c0da8ecea6833dfc0ce8e90a67f10ec8cc45e58b5e19b438085e4a67b09e499dc3d92675179611585e4a67719c43fbc70d0fed4ce636e86470e3f1c3438f47e58fca1f4644387d0a66f00ec02084b8a66b121c8e0505d879a0f444824f3b9e76067472244d38cf2134a438d1bd07fd1fbe1e48329070616b43368701045641741bd85fb0fde17944058870a39b09e496147218e1a1c8279cc2792399390e721819d1e714cce1508644a6633d340ce8e56a65f19e434e52458cea1a623fbc71f248a1fda417c887105d4cb61e883c7120d4cae2c18736a65306640ce8e48a64f229c3b183fca5f713f497d453b8a761b623f6c7ed2641219643288870fc94c9613b92c2a64700ec01f831b04f60b0a3e7c863112a1f3a988c31326214c86194838306f54c7e31c869ca63b1f643fe51efa3de1ae2929c66d0e0208ac92982e2a63709246ae52f7a5ee01aa98cc2eb05e60eb298bc06b25ee02c2849c6790d2d)) (q (ReplayFast.packedGroup 6 0x1d3c925554b82ee55261378394aa8f1b2c1b2480983b60f4c404925caa8b1b2c1d555438ba2149aa0cd1bb24b94f4632f9418829b00ac012814d27a1550691b9522aa7f0cec100545f88b2115490f945eaa7b055ca9dc11b02321b62a9cc09501fa480405d94b501ba54de244868729cd004e009800b097e032ca9ac43d2a67208c3c1553181de02b43ba880b097e10f2a97c02b038e4ff2a96c5112a45544ea898758aa5713f4a94c10d0255549e3148637096912e625c862f096512be25784a70c891ed607c87b509b1549619a82890755539623084050252539420c552382f604daa90c46b067653f410087bf1029547e18094e6aa3b1784117551b8cbe175aa8cc0f90f6220d40ee84d9034612eca5a551781e200cc0b3812d0f161ddc9588005015954560bb826107251f262f0822f0886208c3e45211886210b432e9210aa271e443e08143045a068c16580dcaa2300cc07a8758aa1f17ac29f8458aa1b03c40198045021a1d9c3c39508aa17060407f92b4aa13067c0945507821e0664094550586b204e22e4c47d0cae1722a81c6530c2554062cb869ca9ff1bc42ee54fd89fa101420c54fb80fe02eaa7cc049008a3f8aa7bc67d0e9553d63b487df062953ce1e894f187860f245c454d5a9aa1eda008c143002208b2a61c09329865252a77c6831f0d53b635d86c90a4953ae34283e70e9153a63148637096d539e332942ca9cb200c3c754e3830a0e52a70c4670ed5537e31786430581537633186ed0e65536e0b5810d0a66051aa6cc05f00c20e2a283c5070a261b622e4c5c9085d535e1998392a9ab1f0411754d38ba210c2a68c10d02510d461a88134a99f09a4015923706c253362e78220a997097411e54c98a82055aa63c5eb0c255316087819d0251530ea5d80aea9831efc3c654bf86ea079c11854bd811e032c05694bba5d61df2a5cc7bf0f3152de28881368b9b17342898430a96b025407e80de8e7346ec8f48738a9671ab435a94b1a4ba47468e8839aa3cb4da49e8854902a24792a57c265044152b6133821ea9570ca41c1833ea95306b40b0949502221dfc3ca8144a94f079c10282310b7a177c30952b580824ad2a52c46f01f24c1aa51c3eb01b60fb2a50c6e30dca2d82a4fc6f3251e149aa4ec61524b9526e8f78886a93303b40759012a92f05f41aa8396a92b024c0654ec381f203bc76144dd806a00e401b8f5089af135c03184dca92719c413c87f6a92311bc6f9548f82fa0daaa46c10105e64c3479c548b8f7e1da2302c76910ba1812a44ccff0a6237c2a43c08701120e52a3fc08128fd5216040807f072d520e0bb8394a7a34da42a6526b8dc24f42441c6f9250249ac44154818d961b5c2a6547f80fe0e52a3ec08707294a4623a9290a8f7079c1005479855a087aa3bc2f302020c92a3ac041007612d2a37c32f27df0eac9f783a6a89b09fca37944ca8e705fc9be547184fe0ea2a37c6c3075551b692a8722a8d702a40d05469a4aa1c82a33c103018151960ba8158a8c703fc07154618f0e1e4aa2fc67f0c8951763f18340a8b71bb41d8832f0e5e18c41d554598dce515e1c1832928ab04941a0545384aa4ac2a13c649284d103620684f4a8a31214250544f824a1412a26c66307661cbaa25c0f509c2512697680aea88f1934391437d87060ca41be51d3916622948e954458c720eb2a21c6630e5d510637986d8a87f01fc09b543d81521282a1dc67f0e12114c2fa543987ba217aa1bc6710e7950d636f8720a8671bb4397543184f60b12a17c27b061550b613d8644a85707fc19f54298d0a0f8c3a55427882e171aa12d2850c8920e63ef8838a6d74dac1d554238e121b62941c4890cfe4a0aa10c0950061507e370871e852f193c14b541d82e6054aa0dc32f0755506610d85d6a82f08ac16f54158b5e1c044465413865e0e9a95ec6732579504614583a8895312a4322540f8dc21c82a06c76b0efd502e0bc8158a8131f9c35c54078ac650162758524a8071bcc1b3540183020e529ffc4230a414f7e2c993de85730ae432253fd82ea054a9fdc7870ecd4fe610d93f78cbe17729fac65d08614fce3438644a7e30cbc36c53ef850a0fc296cd2d909b54fb63ae871ea7d71b7438f53e9813603929f3c27f24694f9604b9200a7c7083c16053e189ce4f5a9efc3d325314f76382867d0e8947268e485750c32187c38f92550e6d4f5e36f8725239215d445693d6a7b7202c41a53d9a37615d49ebc61f0e6d4f560638f0aa7a7495438f41f383e608729e8c1250a0a1c7c42188a4a79f101c22a53978af64e5a9e6c4eb0a414f2e131823ca79305f41c653c7869604d29e2c4fd1f294f0e9388574a78302a472953bf8832200c03553bd8cb61ba439653bb8aee12c29dcc88b11594ede142830ea617105c98553b584ce0e529d9c17702a54ec60168456a75f09fc1d553ad8ed21f1c11653ab8af214929d4c17d02694e9e14283a4a74b48dc09a5353a6a643b297ac64925e94c2e9859232a74722b49389232a743193c38f4725a4e21d74392539f8eae1df29cec14727371e443ac53998aee10ac27585630dde14829cbc6610e594e5624484cca7271a1444e53918d0a1d229c7c5011086219a9c6c64d0e3d4e2e32e86ef085617529c4c65b24954e1e3269377270b491c38f53838d0622729bdc6610afa1cb29bbc4e926eb) (q (ReplayFast.packedGroup 6 0x54824cfc3b5071e267aa90c089072d267e35f86632a42267c2ce85990e59267eac99521076a1afc3318753272e492c6fe95d50b6a16e4219899eabb305d4aebc1c903c5267e3198ddf19d213f434b86332b56351434e833b0562267c0ce8ca6abab05ec9be55d382ca14c4ae8c1452b9f4c042ac451f8a5e147aa90d5212b2757146cc5521aa421d4cac955cd90961582ae5c19b2b950dfe0b9837eab9703c404881a52b9302ac0cac19503b954863a995210b6a16dc309826d1af5548623e847908fe022404383b52b5618cc2db85bb0cc60a3c3a9869d24960ac418d937d047e377c6a28ca71bfa37ac6fa8ce91abe094c24d81e72a41571e2318766ab8b1ca46c755c38b6a16dc1378613010e0e5a989c5b50b764c4aac9c6632b25570601280baab7f364c1fc8d74ab7b05840a255bb90261e5aadcc049008a33f2adbc0d309a156d62db85bb048156ce1fc8d6eab5716d42dd8269044156a66ef84fd1bf9568e191869cab4316d42dc850f0861230e42e87688fdb1c041e485e504561fb245fc8bf1186022aac9c6330d2d53265b4838317694f460be937ca72734946c783f91ae14c4e1338220a5e71b942e0833ea55b344c686833b199935ee6978d9907f235ea914c31b07d53cae6f38df90a66341276cc4bf2451332e137838c92371444a3949118e9a493a45bc3c1264a4c4c20048378de24f423b6c4792559001e02280071d81174e3b685588a3f11bc25e843d27b613621b0c6290c620c2a02cc465080a13f422080578aba20744254007800e16f40238ee11992332c0248f1b0ba617cc1b0953b0bde3cac2ef805900ae180441b884b116e24440ab4007800e011c77095151df6332466580491e36174c2f983612a760db476c891b2b260cec09a8eb286c3012478d80471dc2174c2f78f2b000e0d84377951506da3bec28f8ed8a41b0db4ac88f138cbe17522e9c0471dc2012478d8ccb1992174c120802b03ee3c4c2a2920d02ad3c4e0248f1b008e3b842e991ff1db2001c1b086ef2a2a3bec28f8f2b08f2184a28fc6ef2b323c4c48d851f06763aca973c1792991174e0238ee123fe174c76c4947805a055a2e9c0471dc2098477d8085000e246c19d8eb306ff044c09a400786c2011c77080491e3604fc6658cc90de6001c2a2832703ee0cbc2e982452726249c498897312ca1bf41eb837f25e64a022e9c0491e36001c9ee8cc919960d8437985452b423b4c9738f0b124e0f344b9400786c20ce427b800700aa174c09989111d66211c3c3812a8ba7174c1b086f3008e3b840248f1b19963324ad1491186c213dc02a805902f2158479148b786c213dc0248f1b00aa016429685410aba3c8a2e9c3610112021c04186f3116d10360bc85412b490d8620680491e36251c2a08f232b560d8475989111e26101cad686f10ba524461b08eb300923c6c4a385411e4614b40238ee109fa56cc48895a90b7a0db476c833b2a2a3beaad9c4fd0a5a001c02a8059067256c609595af8f1e21342ac4361ab56012478d840d008e3b848f683610de23b64ad68f132b323cac956c263255956b62038430ab57012478d89470a823c8c29680471dc20224225847908ea47fc1208f2b1e263b6401585c12b5213f475995230b4d56a6004805500b2569e2ac841d1026212a4a3c0491e36569c79195a9010e11d40ab8f130226251c75955a9ab4e3c8cad4815702ea169aad4c40d005a044c75985d30de210c4789894789fa251a2e9c40d008e3b84a8a8efb128e246c27e833b1e263b642e98430ab4f012478d81792b4b11dc2b755a382ae00b4a9d85f308b1566e2f98240a5cf05d40e4815902a604642a248b7808e3b840248f1b1996332445b8241005607dc2a28156916f011c77080491e3601346658cc90be654ec0ab88b70896022a206c40d1da605d40238ee100923c6c0268ccb1992568c2f9953b02ae054c22581c91e16566ca008efb07e63bac45b92e6ab47011c77080491e36332c66495a3005a00ac08c82410a8a022422c55a382ea011c77080491e36332c664815702a615140e481f71e160904acdc25f04c23bac1f98efa881b011c77080491e36332c66495a10a8a566c2f9953b081a1b622a2c5450a8e1b62ad0c0471dc256840fb95a329063beaad1c3f907ea3bac91d8f0aab43097c1308eeb07f23beaacfc7af2b3b1e1c093559b808e3b840248f1b25223c4c8ff922d1db2176c79595998b822572906c087010a4832acbc26104815656089817302ad564e0b981771d660cec77d559183de08729bdc6eb26f5563e0829200ab1b0cd414483a4ab1705ec09a55898bf24f2c2fa55878bba09a42ea55858cca0b1aac1c10509695606026804b03ad55fe0c08396a7af139c2c393d6aafb00ac110557b8b6e1c24a0455798a4e12ac2925441876250caa04c4eb28811a860ff94088d3f1a84314869eaaef1bec8e448918b5e2242abac3290e061dc2ab9c4530e121522995c6fb2655484e2db9212a78b462c9e291b2aae3493445a925ca3af1bbc8eb556f8e9a1cbaab6c3cd24b955ae92e8621073555a630386750d2d559e0ef85690b4d559633b889caac721ec3e5556190c621faaafc1e10b4d5026a558329281155769878854aab720ac433555988fa10d2aabc47d085d55563a99396aaa74c4c1fe55518e9a47d2aa7c277073526661e68998aa9b) (ReplayFast.packedGroup 6 0x184ca6b957a86bb56747d98247005a566c863838f06720cccb37835d1eb65b341b594d32cd95b361ae8f5b2cde0e3c19c959b218e56747d98247005a1bc4b5f966da18a56bcb68435dacde0e3c1998247005635946b4811706ba59b436c90872d8b17b412055af8a6601a4032952b09fa56bab37c2470056434412a90632cde087c32c959d1f66566c863838f067200ac868825520c6091c1279087047a49041ac8f5b2cde087cb6290cb04f60b14a0090112d0e56747d98065021600b46b28d692c6e1e4c8668787095e54ac21990c4acdf00acacd96cd0d7659bc2eac6530ba95b46a7190caacdf434412a9063071e086c12383950056566c12390d1049e421c12085df071e567412a906306b23d6c19c90c71f6601a40328061021600b4043807f030a060421690cb2022125429996cf1cd6067c09387850f1620643bb966f08815b3e0129200ac7f1104b1f841cad9b091c868824f210e090492085f4ad8f17bc120559bab3a3ecc0328061048e042cb63959b1eb650041c79011067206940cc959fab3e0772b65c531219d566e123802b1aca35a40be9237072659b4acd9086ad8f5b1c1c756c9847a421ab63c6c10d7635946b483490de2418c1248255210e1db486856c5848e538ab61c4ab1cd65b060ce9694ad7f11f421856bd88f21162b5dd6792d655ae610e8f1304415ade0ce8e6b02065ad625580baad635ac473556b3830a5aae23f856eab3b5674b5556b1892a5a7608180baab3b044c7ad8065048e042c015802d1aca35a4126825304b6421c83190d1048217bc2f690c72a7658cc37994d3218a5674043817902ea432c80884fd0332539424a969cab3b096c86882470056093484382410bde431c016825320c635946b485ed2a7658cc37994d3218a101419c85df02263d6c03480650216567486584fd02561e1440c84412d5b14bc867559d805a094c831825b21a235946b482470056093484382410bda54ecb1986f329a643141c081130232227c14785ef218e3d6c23f856f2d5a5674b57c19920215676296959d2d575aac859559d82263d6c0348065048e042c0158d651ad20934129825b210e418c86882410bde17b42ef90c72a761014b1984410672567440d56ad8046006c045944901fe39ac77190c9097e136ab55c177048e0e52b44d6891dc55aa60819200ad4f037c77156a5892a126cb51c0bb1cd55a8608d802b2a760d24a66569f8482421ab4ec16b005a5a6c08581290f1e21340348560ad3713dc27e842d21895a66203847508595a5e07a849b01595a5604880acac7b1c1cb1e569388c610f2b48c161034a4bbc0a2568f8fea1e62b46c0e909361304a5e568b811e03a4065568985fa430ab3cd679219d5a1e6b28d69034606b4a9c8ee2acf359e4b39901109ee06ac86685111eb6432407c8199021e48e2b42c081072a4d8ab41c09501fa02eab40c537087959fe08981cd02a959f6a5a83e12bc559ee1349208acf359cc80885630ada059c0b08f5b1f6659de0898156a3bb4774b2656758d061d22b39c59d21a559c623484d8acdf003c056566d849a0924859835920c5538602494e0acd7006c011808aacd30064010808aaccf48dc09b434986b60d2436c566588c612f426c5663881210bab30c4ab0a1e10b2b2fc049080a4efab2ec26f0c2504e609c834b06ba1b62b2dc1af2b79596633f85f6aa0f059ca835657812e026432256558ba210bab29c4c10362032aa69c47d29a5594616d80c8ab230974ac8564f897e032ab26c1b52929592e0428158ac1b00d4b065649806a05ac237960cac8f071ca9c5645880a178421f5643811e126c05755a38cb2568a4bfc97b12fe161c4c1564181fa4802a24c03b0206022a26dc46901de126c047944909b558fe407881aac7b1a0c3a548878786221a39cc3c704ee1ce296ac6fd079a0e0c96a925ca9bb0ed4a6e563b8ca6424a17bc4c909961912175c2eb05ee1912b1cc45f01062034a7e8495017558de2998144853b043c19d8126852b0a5430d829cac6b11e42f7935eac67173c1b6563183ce1f1c3df8201062608b2a29c03702ca01142399452ac5f058408881a525de050ab16d5af025152de0bf94b6ac5709240f38204ac5309bc13385d6ac4f01fc041856eac4b207495880030879588e04d82eb01c148e60ee9239025158861ae8396ac3f00e423592b0ac3b024c064561b9ce60fd4740561987ea3672b0bc2c1058e041405d561584d621d2a54c0eb2951335e66b8d82ac2703ac66056118a2257f2afdcccd02d6348aafbc15f021a050a98dd5f71bba11a46f94d43abf64c6c6a1560f82de059c66f560da562582e3c58128ac1303f404a80dcac0f066c6495605807e00ec163560381e2024405556019b060fe46b254af8b6a16eca5755ff81f603b466055fd82e6044c09b4cd799ae0cec69c547d8b6e16d4137947d0c25147e202851ea91f0e3ca478394abf709541278d30a917522c10455f9807200dc69d55f788e211b46ea52e383ce4b8aafac19919ad267e33186bf133e1d4c39755f381e203e464d55f18a3612ac21955ef806a00e466c55ed804201bc05d55eb86b24c4aaf4c17d2bcf09ac1ca55e5808e010c65855e3812a0382af0d21b0481577eaef8d7704963572aefc259049e351aaeec7970289576e0cc8d1cab930664690559381e20244ae45521810e)))) (q (q (ReplayFast.packedGroup 6 0x539627e94cface6432a1adcf5b018a3ecca6694230b9640440ba834900b2042c012801b06b6583486280e72412431c86494e501ea1254b5154cd9aca35a40b58169219642ccb5094c78a865aeaa11c02b284517a623c85ef08b10d6e0628fb30b9640440ba83491eb6016408580231aca35a41ad92b5218e039c024960c8b970d240628fb302363d6c02c802b005a06642e590c508fa534c2e896550bd213dc110849506721bcca8b95791cd5172e2e590c8a847012402390c72d8e421a2e5c0c51f663d6c07c9423219605e423f85caa84703e40cc8167021613f4913d239244706ac86745cb9eb6059cb3c80c51f6635946b4834902323d6c01a8059005610342b790c70a5a150c024953b2d42433c3ac94cd244612f440c85df08850d266b28d69299e431c1ad8393218903166b28d69018a431c1ad90c506920e4e23490c8869335a46b280c5218e0d6c86284791eb6057c022803500b2008c015802d0b96543ca11807f01ce1d643b587910eea0d242e79011289203fc73590c91dc6590c147821d043e0ccc9134349804a008c00d802b1aca35a4b5d936906920e4aa11c15f008a00d402c801b2412517c3cb94232561517e0c19011030a173e08590cf027e06bcb2d81430a5a48b49b245cb9ad2359406290c706b643147ad802b2196531c2e7821d2b76172c2de84fd08f2057c022803500b200940168d651ad253ec20f880f108e1d9cb1c82a70176517c296855cac73536c73554fb804a125405d94faab7713f40af8045006a016407392e0ab5f21342b0559d80fe5124a7dce6b093643222e7d4c70b9e16f47ad8d691aca0314863835b218a13f40af8045006a0164012801b06720ccc10d952b06ce1e2c40992b1083e039c24a9209017a060473580f12021531e6b48d65018a431c1ad90c508f23d6c0af8045027e00d402c810b0056088419c83332a561e143c587912562531c91185ef26ca5b2c0a354c78036039c90481812805527e0128023003600aca4f435b88f20094011801b005600b4a6985d1251e088419986f3298e1b62062cf5b02be011401a805902160094011801b005600b4a67835b21960314862847d29a61744b2a84f7251e088419c86f3025655e43c58e6b2562536e07a90c8818b14cc0af8045006a016408580250056101427e85f32a560ce411085bd083a203440788190f2203143b345f38a66011402c810b004a1e143c588190f224ac4062c43d2c6e039c25d80c506bb068cb53435ba99e0d747ad813f005635946b4847f0bd24314aa194db0442087c2f9835b26ca490432c94faaa8704fc011801b0056039c0458185030642cc9b2901106e608f40759688a9b716f4202815f008a04fc01a805900561d6403588191006107427b94db2a860904acdc39526c9550e23f85df088214b42b754db827e06149b286070481533e2328461219617a4862435d9eb6057c01a835d2196533ca6bc537219d533e23f804500b2042c011801b028e1e5c95880e70116508e0c19403a02247ce07c90c886b70ccc23f80250046006c01596b306b6184c9b494228be70ccc23f8d690de60d9cb5d957b0c2517a623f802b005a534c2e882210666535c8f9435d82be042c015802d29b61e4c3c3835d218a534c2e884f704420ce4095435da9b61e4c3c3815f0bd254ac2de8339044101a60af804500b2009423e90c9218a5444b1c8e6a80b300ac12380692b3a3ecc1ae90b304a6096c83190d100b211e423f847d218e432c86285f31eb656bc19c8385044216f42f445f386ba42cc12d90d104a6418c1269087048e00ac6b28d690be501661ae90b304b643441299063049a421c123802b1aca35a402c85f3ad8a533a02cc35d2166093484382470056016412045e989fa1014a6d95bb08390166016835d2166094c831825b21a2500ca6990c51eb60934843959d1f6601942ef85ef218e17a4865853300b117a6016835d2166094c831825b21a2500ca6990c5049a421c2f790c7080a17a42ef8f5b2b3a3ecc03085f30ade060c8088199070e58ba2f9c35d2166096c868825320c600ac12382210b96087412690872b3a3ecc03480650216008c29684410be6208c162879b028a0694808889f830651222f4c02d06ba42cc129906304b64344a0194d3218a3d6c12690872b3a3ecc12383390666488c44f85ef0bd2431c32c95af219653eea8090cca8070d74a7d8333280553ee011801b00560094947835d2166096c868825320c6091c11094cd0ba259e429345f3805609ec11e438d854e12bc05d435daa86434412a90630056091c2f9821d0442197c1279087047a09ec162835d27160094a7d838c8be7091c015954321a2093c843824104aa418c011801b004a0d7494784f700ca042c6b28d69067204c41a48f5b0be604ac863878f109a566cb3c90caab3756747d9806900ca59baaa1c023003600ac012835d251e091c0168d651ad25b347ad959b218e11e4b6390870492418cb6886f3069217aca8795430c255b469a28221299a550ab66c1312791566eacd8339071d566e08f835d09ee56747d9806900ca091c085812b0f1e2134acd90c529ae432cb37c5330ab1535e23e802d1ad20614b5d85cd268a535c1b5957b2cdb1744309559b821601941ae84f702561e2c409959d1f6601a41238d69080a56bc20e90cb0b7a0614b5d847f268a) (ReplayFast.packedGroup 6 0x53f4b53550d8bbe1784b4f54fd8382433aa6dce6b298f5ad486654a78346078a977c41f067216f42e0822120c549067d992ef2482517e0dc90cea5df01a486880b1219608c43cd884d219e14c4239855ea4833ecc05890cb0462042c45cd6cb028902c6118806921a23d6c01a8059021600ac0168d651ad259cc80880b1218e11dc86480f908e222e41ad819f1f6639ac02296870eb21dec3c88145028614b422a84bb248208f416580cd1dc6036ca9c5241a6ca0614add48b980d2434486484712ce6404407c80b1218e11dc1188f5b006a0164016924108aa12ec9778fb302f259ac45c8ee30086069ca11d40d29294bbe01a8059219e488e07c9222a48303e42a08fb32446433a45cd01101f23d6c01a805901a6433c0d588b90871488e02281af08734ac41aec7b303b902c686480b100b201a486882311eb600d4b39901101f253843d881a303320772058c04900b201a4868846704623d6c01a9673202203e4958878b29c21dd4085802d0872021c03f81852166488c86292412c1a02c427b835ca483067c92040b1ace6404407c82311eb6042c015802d024e0ce419d9063043a0a3c05892419cd6598486652239eb600d4024806921a2119c02c823101f21d9c4078025244510e67ad8035009201a4868846700b208c4b39901101f21d9c4078025087259ac23d90c524471014b52841b0092016403490d108ce08c47ad803501f24ac43c587591032042c012802b1aca35a42de85c120c6088410f8339024e067c73590cd2a720e3477184bf2482591484344398092016403490d108ce08c47ad80352ce6404407c87590f2253843d8808308723ecc91181db29ae2212911d01103ba06bc86745cf833206940ee4439ace640441188f5b06b60e4e91181dc86bb125421642319eb6059c0b594cf2021031625e90ce80d33d6c011839300d2059c0b5901106ba432a034c393284601a406290631eb600d402c8023003608c4865847f06ba404421c808b2b76039c07e852d1dc643240d392ef110a3ecc2a090c70126118ca06964e8873008c1ae901108fe508c01a8059021600ac0bc81851f6642cc19d81270f0a1e2c3bd87910f821ef42e783f5218e430ca2f94a72a8608f495882cb05fa3b8c0d380cd08722212a53c10b024e1e143c890112d0e050aa2fd08726ca529a118c393284601a47ad80590216006c01685f302521e143c587c11026517ca6384950b964314235961f29fa107c20c90c70b7a005423c92090eda184c84385df0462500c0ba818126c9531e7ad806928460e4c01685f32b82517e02c810b28bd17ce27b84fd218a433423e84ab08590e4e7ad8069284639ac2f994c70726432c085805929b655faa2fc0e72afd0e4ea1180590216008c00d802d08fe173486295311f66057c09487850f22517c04580e707265832a2fc15f00b2060ca2f9011218e1184a8655bbacf215baa98c47f284601640858023003605e404580e72a62583423090c72b3b59e420655318122006c23f802302f2022c033816702d24044859959d01fe5aec8648ee30a5a150486384052a61531e7ad8d651ad256ec0af816b02d23ecc86590b3298e54eaaddce6b29b639ac2f9806902163d6ca1180592afe3d6c0348e6b0be656ec24a942302160164b06845f005a432c1c990c5085a143c86655bb821604a43c587772d2955feb2490c8aa2f17ac22b45f3a8463d6c01a8059005a13dc2f990cb02d613f4862847d085a125486480f508de4b7a665c83509c117ce27b8069018a418c7ad90cd08fe00b46b28d690be63ecc0bc856f0b3210342a19011218e54ec86790c902ce173425e81ab08c6431424d87b48be7057c01a810b0b32404407885f3024e0ce419d90b3030a332a2f9c04508fe016408587850f161e4495885f328be431c23190c88be71664808856f0a5a596c86740699eb601a4b5785f3299b067473545f3804a008c08180bb06ba432c27e90c50b9712ac866435d88fe227a164c4fd2d3612ac8624069818a418c7ad806906b63ecc1ae9011033e39ac86685cb219647cc164815f008a00d402c810b25621e2c095833906760e3c85945cba022057c01a8059004a00b4b3090c50be6431ca6680bb00fe172aa66c461092a47ccb2f45f382be042c2e5945f030a1e4c8598787067604aa2e5d66b0b2e5a121aecf5b00d20d6c7d980c520c643341ae966b0b96166486545cba192039c0af8045006a0164085846f25621e2c0958339067655fc859435d9eb60314034835b1f660d74735815f008a418c01a8059021600ac0c18181219642cc19d812b0f161ef42e5820128f6005484385f32d8e431a2f9c4650be5172e02c80a525620b2623790c8857f0afc31882c886bb057c831805902160094011802b2892040c900818111320a3c859827b067604ac3c587bd28f65b221adc023033206748088e6b02ea5122034c08308be11e423f847d218e432486590c502d601a47d983492d5d01a623f90cb02d611f48628479218e1014864845f0106042c012853300d220643c896932c6e12ec25f835c869300d402c80251aca35a40ce8e6b2c8e02ec77184952b7503167ad803500b200940118d651ad203147d983490b9640440ba94cd2a2e0d6c0ce8e6b219a5124081964701765adc23c8ee3092a432486290c72b7703bcb2f5517805a13dca6994fba18a)) (q (ReplayFast.packedGroup 6 0x5a3c0a14203840601a4044852d010a20048fdd5bb2195475e22a965908b12006b6582028463023c11845df81d239aa1c6c65d23ad08c607480ac840708c480890c904060594a6742398cba175a101c04500d2020402c810b004a00b411c8f5b022a045c0628203071a177c0a287970f22172ca8894db2189177e0348081004a53f21c6c203005a08e47ad8115022e031402280690102016408580251aca35a425d838d218a488c0a287970f221e0495896252a22593401b90c71cd6480405d8ee320c6132c26484ad054f0a9c322438d8406011402c810b0b961e5ca2f8144840700b411c8f5b022a045c06280690102016408580251aca35a407a80ef1cd63b8ca9c92012d06068c1478495028a1e643c987bf101e0e34843825d04c6418c86890cd2d6a43142e0841b002a080a1c6c10b1ad203bc77180f51cd6359411c8f5b04624044a9c81a3028a1e6c4268797103a1e643df87c70396430c0348081004a4804147802d022a045c062808500b20de42ef84bb219a5ad486287f5218e132c1c6906328f60ce49be891b09ee156486547f5880a5a4a2efc06901020094900808900b200b4af182cb04f608cc44c85df04d2115c400423984624044034808101120164085802d23f6489c07a80ef1cd63b8ca5a95e30346072c1658145219e430c3cc87970f8e1fd440e8239210e0de4119822d0bbe005422b90c710eb12f4b49423980d24bec11c8874a44f47ec02292270f261e5c3c3803500b2172c95890c500d20224085802d08e2118c86890c704d209bc22b90632166182419d96bf09ee04aa8fdc035008a01a402c810b005a49043de91fb244e172c9588793218a11c43c390d104c609a4137908720c642cc0f3833b040a04ac2de84f72d7d47ee0778ee301ea39ac03192410f7a2074118901100d20204085802528be05143cc87f525de072c86190cd2d6a43148fd908704c254c497d51fb80d202040129201051e12ec6b28d6923f6418c134838d21a2132cb2290c6a3f701a40408059004a079c9b28203216617048fd54c780d202040128d651ad248041c690cca6cb0ceca3d828f24014bee034826104ba42cc831833b29b14bbe6b28d692a7149063cb9227910a488e0d18231202201a4910c0850102078a8fdc26f21a121d60428081011247ec17e9542846308c48644801a18e17848684231808a058408581a52b7a1e5c11880f92d21172e01c8469256108c6034808100b20094016819903363d6c7358115022e531c8628039219203e406292b080d301a4864419589761152058c195015901a6058901100d2044c7d98117022a01640858025005a03140c88e6b100200e4862823101fa531a118c801000608c4868802d00d2045408b80c50162404407c81131f6606940158ee30b96431c1ad84bf0efe202ca86843e8b97200401c90c500d200b423a85cb085a146c86645cb900200e4862810b00b201a40898fb3016240440168115022e03140c885cb1cd520060168069022a045c06280b1202203e40898fb302c206940228059021600ac3ac877b0f22050c0a2852d1002431c43a8ee3292a587425d82cb08aa08f4043959a90eb01a40898fb3016240440b08045005a045408b80c501f201643ac8801218e042c0c88e6b0046006c07e8875219605fc45cc477011521d6085805900d2044c7d980b1202200b408a8117018a058402280f90eb206943c888b8900301a40898fb3021602c48088161034a1e44a6b814486b7024cb274231805a01a408a8117018a02c480880f902263ecc0b081a5008a0164085835b0eb21e441188145218e14b4b1b90cb02fe11fcadd435b80d200ac0168039006e431483194d30ba204c4110423188f2042c02c806902263ecc0589011005a045408b80c5032239ac07c8161034a008c015877b0f22050c0a2852d2d8e11549b284bb245e593407e8ee2818b117c238846321a2031486341918336024401980f902c2069402287590ece488c3c8879d25d6050c0a28191031e580c05684e9264a20049ba40c59aca35a4234846f218a432c2e6950f0db102c6866859b21a501a68649241018a05d405890cb1eb60d6c27e90c500d2012402190c71dc611d407f966a80d300947ad80c50162432c1ad84fd218a4334b5b965f00d243442398231006a0164016876725d621d404181032d3639ac24a969490eb3d6c08580252482031405890cb06b613f486290cd2d6e08c403490d108e60164b2f803525621e2c09383390ece4bac01596b51cd60244055828f043a418c19d887521650e4e0dd964e86b70314b2f924100d2434405890cb08e608c47ad803500b2042c012802b1aca35a41c9835b033a020c73590cd2d3a591cb5a84951dc6431402192b10ece1e2c40792ef02550e4e92080c502ea597c03490d10162432c23982311eb6016408580250046006cb0681290092010c00280090f16431c7718777102603fc0458475218a5a5cb588418818b597c05890cb04623d6c08590110332432406292fb218903160cc810b244e00d402c839308ea431c0629220872743340cc802d2d360b2424a8e6b012202b497587af0725597eb2f9240acdf5ab4863565f9aca35a486480f901ea03bc8088e6b2c8e3b8ab1cc4fd218a433423a82c92c7156be07790c8aaff56bc3c74823904601aaaa1d0c32a630dcc85954fd8346) (q (ReplayFast.packedGroup 6 0x8e421845578aae019c2ad53f188de03ec3ac537388fa59b29b2c5330222051a97dc095296a1a1c06e40578a5e015c977c52f097a10f2920c04502ca1daa913c089010619ec192522382020384b119372a3f719e434d91f38c5e13428ebc5d10441467e26084d8a32b05c43b550d18cb21a6a865c1710ac1432601c88110ed6002420c50c7a38e1362862c6390c861352861c33b025942ce17d8644a10f069cb0e50638c5218e41605011866200c27d9c02f043d35a60f794ca9acf19e424486570c8930b63268485093d309e38c93f094e7195c244916305d70bac537c1011e711de63bc8a8114de160454447798ef2309c2c48c508ef3163c2c28c2c8d5705ec0f1430d8caa492a182c30d0c720c12313c6ad0d56189a399d2350dda17ce318873283db07b425845cda7ea12da259c4b3096e1974ad643498b7216d421842c98cae09b495a84b084e302d4119c281013d080e790919f097e46520f6c665240212e20f5c469080a12f4b40419582be5342062c1372af604d2034d2b11096157a02cc42d2d321024266401580d2022404280150a5a47ec00a852d2446080c7d981131eb600d4034808900b200b406281eb2d36432424a90cd059239ac07a96c10eea1de43b5883b009213640ca90c683d70054b3780150a5a488c1018fb302263d6c01a8069010a02040448059021600b422a84bb03d607b47718043012658343b581990efe4044a5380ca83db488c1018fb302263d6c08581ed2afe04a20f6c2031f66044c7ad819903da071c80841eb80d2005429682031f66021486480f901de404477181c702b1005691182031f66044c7ad80690216005486380c504664344134826f03d6418c85990cb067656c4034823321a2098c8438047002a431c0f590cb018a488c1018fb302263d6c01a808900b200b4b1c85f32d361d9c735849525d65b02119c015218e031491182031f66044c7ad803500d2022402c810b005a08cc8658271218a0d242e6825d210e011cb1696392d361d9c24a90cd25d65b0a2e6c271218a0d2411990cb002a431c062922304063ecc0898f5b006a01a40448059005a418c2e696392d36125486684ab1cd65b043ba87890ed60a7402390b304c2421a2e6c271218a0d2411990cb018a488c1018fb302263d6c085962c8abb194c2eb434984063ecc0898f5b00d20204012819d29b509c613882031f660d240a882332196044c7ad84fd018a488c01a806900b2042c12e9087008e1572138c2031f6635a400a90c7023235941a485450466432c0898f5b09fa01a483185c104e20984859836306762db43778b608abb58b42ae81ed10963b8cad792b084e317ec034827120c6170400a90c704063ecc1a485471ad204646b281510466432c0898f5b09fa104486985cd14e650241c74a738bf629cc3e4c6530bb1173686781ab2022166c86643498466432c1018fb302263d6c27e84110bf60054863811b00d20224016834923ae1aec2938c3e8693080c7d981131eb601a4130825d2166418c1b1833b16c508ce00a81eb218d031601682031f66046c08c80c5219107ae101959d1f6500561018fb300d20214044802d1aca35a400a846508c2119c86590c521a21734add85432a75005691182031f66044c7ad80690102009400a819920224334b5b90c5219253941a4401584063ecc0898f5b00d207ac843826121660974831833b0092488c01a8119010a022402c802d1aca35a414e87850f161e3c40c87bd256221348678233087a00542028205218a16f4ad784311dc613dc920855d02b2432c2a18506846701240348081004a12ec2618ee32482037a0f6c2031f66044c7ad8d651ad20674a9c8e6a83d707b485992271dc6488c1018fb302263d6c0348d651ad207ac134906304660a740ce96af2c8e39aa119c06903d609a483182031f66044c7ad81ed21660cec9138ee301020094024924101be037434384bb086e022401687850f1620643de843d2c5610142de90c5272a10ba0f5d0cf03da42cc9138ee300d2020401280492482037c06e8687059612ec113805921a209c42f08443103620843c387c704660dc486182fb03d6359c3e451f1851e088a6b3c2031f66044c7ad819d298e39aa3e4d0112446080c7d981131eb601a4044810b005a35946b4812909ee4844a7d41eda44e3b8c01280690102012492080dd0596037c25d805904ce09bc83190d103ce1f220f5c2031f6601249138ee324820094034808101ba06ac97781131eb6066416580df0976488c02c810b1ace358c8f990d1287617843e48a4108862a0c00681eb03da0dc41bb881b0ae21e1c3cf81270252063c37391f0a3e7080c7d98049244e3b8c920802500d202040898f5b0332037c25d922300b209a4831829d0f1647ccb1252ef84063eccb258068a483488c1018fb302263d6c01a80590346071c8088199280610e2913d2270986433a913c0492446080c7d981131eb600d4034808100b2009491384430bc24344134826f20c642ccad792b10ed21e2c3df829d26ca5332913c2031f66012491181131eb600d402c88192b5e1d62911c2031f66044c7ad8069010a02040448059004a019c02f816b02d2432c85982612b3a099c1379087218e418c86885e103ce56ec2968151219e488c77181bd0126130c06595330885488e06f80dd09760b2c3e448018716) (ReplayFast.packedGroup 6 0xffc50481992e495d8eb93875117e2304419796ed18d6193436f8721114e1d8c45187d11412062454c968515ce2cecb22c2752c89476619686df23b15d862398068aebf09fc1de559382de564a35ac6230d6a0e6a8ecc4e523b15d760c6818713f95d6e81797598b3645225a1d45516855d5e1d683a9065e0ef2588d7270dbe1c7c450883f11461f4413986310c865be414c8b110142067428284110969515e57e945715dd5d5655783c9154d5d4e4dd83c913395d46b8f90baae8f5d1c4c1574f8b82106a588cb9507922c42ba6cbb707922cb2ba5c19d1ca15056a0a89a6ae932e8ca2b8b5aae8f291ca2b8a34ae8b0a141f083a8a82b26ec4ea89e106521994909941514095d0e1979684ae830f84b4f573f91361c82962d2c527415cf60da8f248ce719cc43151d98e064762b9dc04f00a217e23e2c22d0f8a1e5ab9cc089047d5cde4508720ae6b162499a573381b6134ab98c6f1184d5c7eb8f90d48cbf197c2ec572fa34a166c82640b1812203c40cd80b0ae5b0fcc1fc9032ae57043c093559f821e059cacf5729806a00e428257278ea21d4c63e56398b5e58e2b92d6cb071e3da4aea937d02765ba4b91c07f2b815c8691b813a85070a1c1418030ae3f0fd480a571d8c96170ab8dc67521a1556eaad9450ae3302a47425717804a04dab8ac68709995c4e3e88298aaa7554caa7571183162a22b87d5fd03a15c360ce8504ac731bfc446467d866258e22fbc67d0e0a17dab84c47b085954663b59518adc305ac034563984fa58e2a67c27b2dc2199413d85b527f2086ca6756e18b6a197c9fc96e12e1542ce24490b309a10afe01f803b057d53fea7f97090bad5c2e9fc88372e1311f42165707891212dab82d113093639eab81c62f0d355c060d8901aa62b1c2498a56ff9ace16d4b4356fd9b1612bc73b56fb89823bdab7cc0a90ca20a62b7bc08500fe0c92b7ac65110c55bce1358324a9af10242495023a9ae408c7cc81c11d89535ea6b8fc903623ae2b78d02303723e62b77d0190b3643d2b76c27f065e0ebc1d553e7875e4f9a5b9cb7307062efab75c08129053d7e7af819d1cdd12b625284ad0c8939de73b819b20395ba6810819b1cf54e06987882927015b9eb2b80baa95752ac4dd56e589124a82b71c4f70afd5b862048644adbf041406056dd8c5218dc25856db8cc24ada2f9c5f30755084e1098030adb3102421656d788de4b622edc5d70bb611d4203865d08595b5604196d3810e078ab68d02103323da2b66cf69033a39eab65cb7507062f02228c05108a200c2b64c17902a9442e08381e29f8b446c7e2853722155b1e0448240ad8b44647b484fd22052cde5de83c9166d5b0e03f80e0ad7704947af56b78c1209942eb56b196765abe1e48bc0ad5b31ac61d858118b928be51783cf07962bf2517ca2f0792291ab53c4b9096e0104937455b805a156ab52c71109ce222ab51c39506d15a860428261026e0da2b4fc0db03a55a6e2ee958704395a4618d9258ad1f1bec61f568987a6164442856878cae19e42449163099a54c4a8784b4a5431a1c9505685850a0f841d6568187a6162c39d567f8912195c8b19531096d59f61e9858b0e7959e699584e90b064f0e9e188acace7196434e55478d76551a9f1c27d27c559beb3783c707822ea2b37cbdb079a2df2b36c2852469598606984d2acbf044c0aa56598dfa46ec8f4925d0c424b0ab2ac6fd174d594e188869eac9f191c36e85c4ac97192cb22549da93a1c7ab22c313254e4ae2b21c03f00f600f403c839506c55906a478364ac73083c0fc56378cb258c613f82c0ac5b1b746235357862609d49ab56258e3e226c8f483c70dfa4b0c31093d2a98f226c31094c6ac4709ec32c86449cb302a472c52c18cc609fc96053d3a7a64972aa7c32b2a9d4dae38c936aa9b31c3ca6c562184a658c291cc167247120060b18800827305f409c560380925892a52c16f29494dbe028936ea9cb1bf4a72519f88de467aaf1c1112d210e4e0778392832304440c845cf82c2173aac9c19b2b25530e07494c2802703bc009414d80f20532a0ec113283952ce30e94b2a6171b8c98554db865a536a9b2c16526c94bbe23292eea19711cc86550c382d2430a14ec16905390d6e077835aab9703bcb2955bb81de590aad7c17d2c4156b60b095caaa13059ca8454bd81d252f2a85c26f2a1554ae0b2952aaa3b093ca8e553f84a654faad0c47f2a05494e23d9252a80705e4a01537384d24dca8ebc26923ad1cce1d8873284e31234138549f8262527aacec0fd2cf9566e0b9967eaaff11f4b2a557188f65982a3dc24928f555a60cd9602aa0b05f4a8248918cd62242aa1c6532ad151361d9944ca8f30994a3c549981de5262761c0fb1d8522160af888485db097c176413d82f604f297dc0fd25f50c363a9830caa630254b2040078086001aa87c4752b59543607e95e2a9fb11ecad054f78e0a53da9fcc6f127f14f3e23a93cea47f07bc91f523d88ea48f2912c03f244953ee34380db061d53961eb95711151536e13b83d7073553662d783912501535e0d681af1df140461999010a9a3067c7b154cfa9ce129416154cb82d658b21e1c3c32aa6221aa18c31b2861531e8f4839aa963076c1ff5433876a50caa53c6150c3652c2969c26b25a5517e132821ca807150c0ab53f591161fa41bd455b885a))))) (q (q (q (ReplayFast.packedGroup 6 0x924a6a57778daa5dda951c7192545467e077919e8727024c1c9401388c6004a0a6c0710299547e329951eaf4f1becbd357318b6a5cc2a13c6e3284d5dee37c977aafb31c1c3a357d78cae515a97ac6e325e958b6371962ca5830ecc960550b8096542aa89d2090116012c26954cf808e544a9c5c60727152d3633d831b299d2af655e943316995f5635d8910afa712dc25c94e909165afc95542c98cae1a5c164869cafa307d412257cf8dda4e5a628c4e709ca3142776c65b1dd95f3630385d8a3d7036c8f557cb8ea25592be4c27907355cce2299732af8f0c6c86857c5805a04dabe1c407085d3c4e3778f12af83034c08456f58cde5bd2a8fc6752a3d509633c9424aba30594ae857bb8de6148429284272f755efe0f791d6a82b1c54a0a57bd87d6074a35cd7a90b0e1ae2ad0c26f2b415eee099808aa867198ca194c4f8b22313abdcc27b0cf60c6c18357b78a9a5ed6384923caf6719ec18457b189d6158c2a5854d0d761c24bd7d23d0a4d4fee9fd812aa9ab079ca6a8204af5713acbd557ad8caa1d4c99757ab8ac655caa1ec4850ca250f2bd4c66f0b0e1cfabd3c66f0b1a1cfa2fac6710be95c9e19683d72e4d5e9613d8308af4718bc31b8698855f5a0c184429f853e0abc32245f58cde2c5a225c60b0e1219d422585f4af4315542d344258cba49bc2128030af3f1c242a64425884a12c2bcec27f0649084e32986f104255e6ea5393d2a93b139ca4e54158d0e505292ad25526715e6638c83ab0daa359abcbc6590d315276a4e86170c3a4f4abcac1251f1d5e4e226840ea8bb517445057918ca61a5abc7c17702ad48d61d892350c625102bc6c71304ee5bd624196f4af17098c121549d8e1a222c44688ad11425272b29d30f0fa24bd4b7c85fb2ca55e26338926d8b1649b297ec50325fa15d2bc3c0db0d0e4a84321830aaac31c3c2d786692ac119ce2438672af0b0494bc057838cb20b0abc0c8a1107e140abbfd50d03a55df632c82c4aef719a42f3533b84ee193c99d5779914a503a9c2d38526695dde35f85b5244a0d92bbad6df0d391f2e39c87cb2df15dce38386d884273bb4109541784ea0c4ca0b5771a3761f2abb7c64f2c49597e0b9965eaedb114c384867f2b115dae1e8956aa7475a042c593a290fb16bc336822b10f949b69369232aed3556434b5767882e2c42bb2c26b28015d8e21a975f9f2646c427e9188aeab479cba9c58726695d260cc8f92ae8f19e434d46238e1e188ab93d4a72c49567e38987f92b3d5c4e2c193e0aad719c492e54b384ea592a7aacf550e523d4a35cd1e7262d188e31186b9111a4934457956a8c47188ca5956ff8ce20f44a34925ca54719ec95156fda28e44dc27e8f76addf193c9e956c3811e03a405756238cf6588ab22c25f064929ce539937e850715342a586cf0da613cc27880510505586ebaf83acab3f1ad4445551f8c0e1a6a141c2830c8951d632b9706a8af122425a539ba7360512a16c3e3274d5056331899f28594c2e23d8434a4271c1c3424eed808200fc2ee4213842653fa342c68507ce1d2a755c4e7261538360cc959e9687193c9d0831304ea5c4c45143578ea231ac3a88357145f062c50443578ea20d5c63548338e421f9c45343ff8cf60fc21abc75117e20d5cb2297270dbe1d44390889b109e1c6424a871b09ee0e3cb6583ff0cf60a1441983bd2dfe43d4b778d830b2e12bc61d90f31ce65cd40b780b090670a1433d97270dbe1d44390889b109e22843f1871906364c8c9ad88332e6a5d1c1f09685259e0c1c36a92c72a3d20ce14287512d960e3cb9386df0e4222843f1871909ce125438694152e9254dcb488d8f2e8e166c0ed8d1287ff1d44b65838f2e4e1b7c390889b109e228441f84950e360ffc1de90f52dde43c42cb80f921ee43cc237816f09c220cc9758a2f18765cd4260976301623bb4a98961a945f43c407c84e70cae125424491632a6212d473984112d8214121ffc7512d960e3cb9386df09ce1c84450883f114e1d8c44d884f0fc61c6432b84f704fe28bc25d93352e6a5d1c5a183ff1d56076450486370c7612340cc819b2eaa5bf425784c11c3e3834b61937c96870efcba983ad28ae0c9c1e48b429d5712ec27b83ff03b228240cc8505082212d4a8681cf2bfa3aac2608f64945f09fc3a896cb071e5c9c36f8721114e1d8c45087e30e32139c32b84950e1a13dca0a8a2f2e9219e42448d67242613348b1925728ea16e42dd86c71b06363c02880d92a1e165c25a91e501725af48684a2f8dbe28bca589746ac8b1d4419796452d0a2824b58c18915315916b7697270dbe1d4439088a70ec6228c3e896b12c895d8eb9386df0e42229c3b188a30fa21d441df964595ce282459d864f2c895d561ff81d90b421554281819914115c9602893690a8a0472b86c27506265be28e7d657017d2c4627388a1107e228c4148b1086af5c9c3a8871b09ee5c941ab838f2d9615fc87a83b9077a09fcb65838f077e13dc1d6833702763da4504812516e90d5e3a88c112e4e1d4427b871b0afe5c94635875106ae2fc2588d70d28a10d5eb9386df0e42139c32688a30fa220a41df87510e360cbc9f39757074e09cc318828b050a02fcbaa9753162202a418991cf07e6514473d81fb0822105c1ab85dd16615c96b9387510dbe1c6c27b97632d9615fc39088a70ec6) (ReplayFast.packedGroup 6 0x4e8e33a9588a70b11e422b53358cb250c2146c1f105194956151958ea3df062c5c451d38c8612c28e0c10105de5912629c3dd15e12cbe8dd928a9247213c9ec473d8e760f4c1e689748de70f4c1e68a3e8ddb11342664625879a217a30fc3d1286d180e2c493848907433477f82d321350f5e57c83d7160d0a46414848305225bd22e2cb2f0b8a495462985c50c4a1bb459786470de6180c5ec971317ba49d45e9873d14aa0f4c2c5967d0c3e248a39ec73d160e036c2698b8508a62e461e68927a5022fb239ed28b1709180e62985c50c4a2cbc32386f10de61b6c39e91ef0c06162c99c96ed14ea2604b43976714c1180e3128c530e7a1714379860314ea4f8437e8a428c07171431292bf18a61cf48f78b2f0de61b6cb4496812cfa50e43108602924747043b091d28c075954493892317762eb43019283172147be2e28b2f0c8e1bcc36d8eab23de29aca1c8b9ea3df4f7c9c28a749d57162c2c38a6a8e7b314c31291ef07a25dac338928b25021cf437d8587173e1b044928bbb1d562eb28f7c6c323de5a1457c51ef98a6189437e83cd10be5ea494085830d8647bcb428b20a3df1b0c360968512162c545998eabaae6114ca1d85690ace5984306951298a7171431286ed0db62f8c6298c71985219bc390889b23766084b9f925c98a71bcc62085c5165e1b6c36186bf0d7a1c84451889b261e46ec6298b29050a359c60292f50bf631c4b428a8498e30f4cb449281189a50ec6314c53a5162ed24b9c6fb2ed5189640b8c6b165e171432386db0e3e205c3768bf10c4a2a642e286f31892139c1ab897312de2cbc32386db1146228444d930f105220fc427973518e23044242841718a6509c282849f0942140412a816b08e203d49834c71902e1afc3798c4915325cd461d86790d7a29ca312c5c50de6205c6248b2f0c8e1c342d686f10db61b0c35f8a090e3e228cbb38c1118e2189461d4c71890e5bb4b428ae7257a2cea43dd6ed15cd1bb640b86ed145e31aa376c5c5165e191c36d83c72c4a524c57c85c5165e4ce444d91bb109e191c1e386db0e3a58943798bb5174e2eecb89818d175a290c4479733173d171637685c518fa205e35d876f8ea2493a312c67924fa5a1a2e2c6ed18d22cbc3798c470b8a189459c867118e22fbc75586bf187219e48f796ed15ca1dbc37896868edf1bb43798c4709ce189459c86710b8a1c3c4b58967165e16b436d8c0f082e1214431876f10f6210440b88250a0a1404a1392f528a2127c0b5847303fa029c98351ef8c92192c607927d15c93aae38785ad090e3aac431864b2dda2b92755c4870b0e139c42a85748a0b139c20b850498e31bb45df86ed0c4a2ce43798c47165e1b6c945832d0dfa16b445696a518d11896376862517de4e8c63446258dda31c437685c50de62cbc37886db0c4a31a46238c0f082e25ac4b386030b16161c54b8c3907c2036c269950f0afe4552301c48509ce192420b870f0b5a60749198eab10aa214c987882910c620fc97a84a1093e19a4282825508e203d40b586028c4b0a142e2870f0dda1bcc6238b2f0b5a1afc35e8d67187231a42c3866f090e139c8f7933527ce2154572864b10c517163768c710dda17145728275167209dc5f782730c42189463486f3188e139c36183ad23df0f845df8a970dfa162c9e1873e8b8b1bb463485c5075e4e8c5f745c58dda47bc59c831b0d7a1afc33d86590de6311c63484e70c4a186c1398b2f0db60b0416281fb0142556c6078d67187243442c385fb0aea55742e2555b882e556ca1351ef8dda09e4b768bee8f4f20a43d347bd8f7a1fca454c70f065a47bc4545821879a2ed2b9fc6fd17695c4e37d9712ae4f4a2c5cf53a38316281a638c3cd177d314e97a93050e3d2cbe3788bb918a61bcc3788c450d762cbcc10889b109e1cd41ab92dd118630bc545973518c12cbe3788c710db631ccb9f86fd079a314c37986f1188a1b0c35f86bd23764a2c92e8b2f0cde0a146178d67181631849d196851515314e63886f10db62fa46298c7323b31bf4b934c538de231c45f486f3188a27fc1e0943523b2226c0c38c5323d22a2c8e69213165d60a63488644b04f195c9515825915a608e3ae9434957f195c32c8abeb04331c436d872098e31bc43768c70b03f19bc2c3873691870f943a3429185221282301c8c30c056076919955d284d606e34184cca8d351a4b44581988ee116294cc593253106b679481ad1fed605e2429678b02b160c9c35813890e19bcb3c58118caa1cb22ebc6ef0bad0b8618882e08e4b1cf439288acaadb1bf4ab6580f8a96071c269580d8eba1c8ac05c44709a560263a7939685cf097c0fa82e70479601e26984d1091e5af2971c3d313911f0e12492e280231e543e18010b00b023c064580385565642537c10114de19e40715801892a5a62bffc47b0082012c08092d2affb439c7b084fd21b55fee1e58a34aff306e47e357f7866e0eb2bfac3f721fd4fee0b5810f27f55fce29f84d2afe3195c34d57efa5ea105caad48278152194441357ed86ae4e5abf5c0252fd301fc09a57e78d1a595a02bc46500ad4b1e32b96850daa4b1c95157e58cf24aaa9f9c28527e55f8e2748581262d55a697b9568855f19ec13d831b055e0b12bf0c1cb0611310e0c58c42afbf1d4ca1957dd8cae1a72962d2c526495f6e2428862a9ab)) (q (ReplayFast.packedGroup 6 0x16d44cf947d0b76088c1c48d35014a2dd42f28d8505b20b34302869906220bcc65a82d507c2554c5f54699a8fa18cc31595c50d3118162da85bb133e088ca3e86330c7a0e1c302985730e51f360e6811c8c0b51f4c3e42d5933e51f42da8a8f30be076c0da8d1305aa33c22f2cb3103fe2a9a1c4c38316e90e1e2db85bb05db098c12042d9814a51f46c18d9d05b20bb435f899f28fa18cc31e86d507da0facb6583652eee623cbf0960085b30b64176c6d50c7a0eaa16cc387071233d4a3e8d8305b216d42db85bb07da068c0e481cd2c02345c65c809305da03ac6a680c90efe1eec2b98b6f16ee2d2ca5786dd1a724b14a3d45738daa16d42dd86bf2b120d941b39479309d0e261c3947d1b0618f436a85b50c5616dc2dd86bf06ea353412091ff04c6486c1b28d391b762aa45b78b77169616fc9624387a8fa0e0c6c142d9809a013cc4440a58b6e16ec1658245014a0fac63c8d4e814b02942db82cb18f10b361c181ff1a6902962db85bb05960914a3e8d4907061b5431e83ab0b6a02945028a01134e19b41d783b1132e282c988988d0fa902962db85bb05960914a3e8d49014a5bb4b6540a5859a1b5431e83ab309a16dc2dd82cb048a34c401b947d1a920e1c1c48383062216d416c895f18de2dbc56f866d0e020ec413a931118ea1f5c3ea864f10da1f342f285e70532119c052860485b316dc2dd82450b6a16e416c8d0f0332066c6af8cd11ab23234af8986d0d2a357216cc5b70b7609142da85b9020e0c94044826d1aba61b41a4842f0aee356216ac17522150b3616c85b70b6a08ac63782cb28fa18f436a83ab075a0fc41668d6106ea0e0c6778b7103920ebc1d88d1115c631ec502819b30fd0b362db85b5045631bca3e82d5059a0c4c571899f2dda31ec5b8870d0706364c2b98c6685b316dc2dd82cb048a353c6a383f10b6e16ec165824518fe51f46a485b507060fe41898d0f039632c46ad82cf05b22b9c4cf96ed16de2ddc5b585738ae6215ac44ccf506ea353263ccc79178208ac59d547db14251f4a438348a8fb0e3ca3e98a100821b4c2da85b928fe628cc448395010e01c421785772f7562ae2da862b0b721afc92593970865627ec4f8d1eb15312ec91e5491a92211cc2388deca92352446fd4d559be617846aa589f9a1e17846964e09b13e3822c53c46d08e6375ab15cd3b2c563542c52c5b70b76565ac50d8a528fa18cc369862b0d7e629c1ab8c490a4e05f4c5058a7b14a51f431986d30c561afc34c95e702fa149cad48c48b14b51f4c51c1850c6618acc50d5e70d35627e6af85e11bd562761aa838eb1370d549e853a9a6fa4ea42bb95c0b13312d42bf5897a6fe5672c4ac63d0daa2bf41e083ad1615624e23f9890b0f7066cc3d589184da4faac47c5b50b76612ac46c75d2671622e2bb80c0b11318cc2da85b9011209acbf8842eb10716d42db826f310555e6abc842eb10f0d5c62458859926368424d8da6b10711f430955a9ab5233a2c40cc891a220a4c686587f8dba2d0ac3ec6951b3161ee0ce8cccb0f3097c93c587780f601dc192587586ae312ac39cd611a6a0a4c6474d3384a6095c69958718822149ac37c5b70b72150422c586d9a6217046a8586b8a2a6142c34c17503c5619e2fd98658c5618cc34d58638da616d42dc86bf257654840c2817d0a4e1494c30c577085d4c9e9939338b0bf265c0ff8a00b0bb0cec69e585b81b21342c2cc16b0ba5615ea988308b0ab14c467858538d8e1b4c36a86cd0d7e07249b653858b6e16e49c2585188f60d22c27c11326cd5806b008d16b09b16d42dd82ab3097099410f58499a7e17046ec58478c761b4c2da862b0b721afc23d84b70a4a10caab4cd1d192e03c40b39568b08b15042665843867641e2c1bc67b306d4eae27585630dd64eaac20cb77141604946255003820e5bca72bd0031cae0a4c80b583f8f9a1f52b0dd61b074d47ce31491f2b07b11f402c545da8ba1c7abaad755303d46668d28f25097e46628c9cf1f0986464a8ced1ad233a12fc794583b890e59e2946d2a1251960e623b84ccb06f196418d869cacf700fcb3d583588ee4b9c2a0802d08a94c8637e83cd264151b632783d128da55aac19c04d00a2154ac18c89b237660be1e69280a8ab1b7cb7f48338dc220cca2a539fa73e032ac16c665256d60ae219950f2e0e54c426958218176030432c9656a97b1304a5e48b980a222e2aa7c22b0dfe21ac3fc91cca5ff4bfc37f4621a2663dcc27e914285c70f1caa742dd85c6188416e53f586521b9c1c193f485bf19b416f581d8ce21fdaa6cc66904ee1944a6c52518eba503a784c1a71e111bfe37f9250af37139437d8622aecf1be439f573f8922036426a56e181ea5b8242bc5ad0c8e215c99c53eb8b6e16d43094b2f965e226a98ec6dd2c4947461e387f78fee4c7435491d0a63b497435187f687ab19249f542df87aa4734115931d05bd5cd6134821eadeb0cd414483acad4b595c05c56a3915a50663ae8878900b19c495c93d9100a1a8ca0c56a18b8a0dac1b38267280159f613a831310f949463359250aaef13a42c19576a83f1934a0f5655824a3cfab22c67107a21cfaa63c3c7294e5e6ca63871eab13171401f803d06d155762e2807b007e00f403c96a284bb0974b505493808e1f0aa1bc677255550c65e697e317ad4f669d092932571) (q (ReplayFast.packedGroup 6 0x2b7c6b545ab957636820a9d8a5006a3544023815319f6057c2d586990ece375407d80f91ad65d9468e469988be16d42db87bc82a7054c2fe8d6a82a7354402380350c6618f42db85b90622092c3f8830916e2054c04180d501fe115c68e8dd51ba6059cae3415382ee1a646e2863d0c660c443f88309039a054c01280df02b22dc46a8824b008e00d43f98dd702d61d9c2378dd48fe718cc31d98448fe31a646e287f101ce03cc07b80ed192e347465e8095039203723f8cd5104965bac34c8dc51aa2011c01a85b50b6e1fc43b3845f18de59746ee47f182ee059caeb8d1c8f7b597498d4699877e18cc31585fd0b7e1a6a2fec1772bcd16fe6ed8dc50d8e18cc6ef8d510c761b4c31e85b50b6e597434a8dd508f211fc6b583071ba613342a48dd705a214bc25e8b128b57092c1278d6b169637721c5c52d0b6e16e429885371bae60646e94377808e093c3b342918522041c1bb837519f605d40f181c9038e371434c8cbc86ef377c1bb8b4b1bba0a4412680470b5657e469d85b50b6e2eec5dc85fd0b7e0c846ea8aad03fe0e2c3f992b101ea2d0c3a98bbe8b570ddc5a587f11bba34ec0f3810705220b2c1268325051e1ef419c859b12521b4c2db86bf177624942f0808b1ba611dc2d5852126f91ef61c587bd040116ae69d83810daa1afc2d547f19a760e0436a86bf02f616ae66c836906762d021bbc24d008e16d42dd9479295e325c19c838b0fe6377c01986951baa4c6c07a92b08523377c148816d02e234742ce8dd685232b8c1488377049a28141b7c0471a7657e40f393ac85230ddc148803d049a011c31d863d0b6a16ec1ba837119f637140268113283a49a45bb81a3039a027c68e8cbd28f205b41b7961d2bf250321bbcddf0d2a4c6a1b7c0eb01e232f464b81cd05e6025407380dc8523310c68e838117d61fc41ba8cfb06ee0dbc66c8d3b0676079c0b495ef049a089c0238c830b562b8c6ef8c730ece1dac3ac806b0f861ee441a87c1109a58ac11786950c9637742f085bf1ba631d423b8dd51bae1584a52806909c213941ab829110fd31d62db85b908b261bc29680691bad31ce63786951bb931be22f98a708ce319ec378dd298870e045f587f106e237141ba8cfb020e57625f5c6d50d7e61341b394ae8fe333640b4824d1a76079c19d822d0f821fc41c54b6b821a4dc25a5c6951bbd2b8e12680e7169634ec0f38b711ad62b8c5b58d1d0f8220e41168cfb06e205d4aeb8dc496e303ec6ea4b6b8fe22d2c69d805f049a2b8c68e8b6b197a03a464b8b712b1e00945bb838b06720cecac58cd896ef0dd41b88cfb1b8a05d40e4815296e30ac46d04b6b95c634743db8b4b1a76079c073863d0daa2dac147899f28f654fc19c8cd91b4205ec1dc81e303960eb25b5cae31a3a1fc402f824d0c7a1b545b58dc506e20e2c6d08339075a0eda5b5c62b03960bcca3b92c904da424c2cd8dd8969728146b580ed01e632f464b8da116630adca984ae381d603c456fcda1197a325c55dc09501712aa60b38126940b61346d04839849a0dd411647d787f2347234cc5b70b760b2c16d82451aa10deeb0c8d8285ab0dec166c1a5034e32aa052c0a5077e18f41668bc10daa0eb41d242cd814a2f0434c82d5059a51f41e08b4b07060ee46c146998d3202941df883931291a665e083c901490b565e080a507920b5405283bf31290b5605283bf0c6618f42db82d523fe0c1c18d988e85ab51f405283bf0c6618f434c831b060e0e1cc3382d48d3351f436a86bf06ca0b3405283bf0c7a0eb41dd43a587960f0452c42cd8fae267c1d282cd07622fc2166c99f059a2f0405283c90d310b363eb8bc1014a0b345a588392ff50b362dd899f0b6a088c3eb82cd0c7a1b540528983877e0eb2166cbc128fa16d45f582cd15750e965e080a5077e51f431e86d50b6a16ec1d28beb15760f24585898304460b345a549838c6618f436a86bf2eee0d94c4783068faf02941e08bc085b322241dd42d59b2a0fcc6bb42298396078a052cbc10b6a029416a822905b22cec18888390fae1004403875d18fa4ce463947d79532076c50447d58b6e16ec380c25f04810b660528b3b05b208a416a831b077508a616a82d928fa18cc369863d0daa16ec2dc87d526b608a438098670fae260c1f68a050612072c06b81cd1af600c408e8357077204c45ed8c4313d128161c3986493071f5441c8a0912bf2a6448ec18918d520e636a96848e03562448e44d781fe1aaa1bdcceb036a32b2114c5b70b7618f431987d504520c24120808501020b6416a83391306257c19484d703c61c041c1863d0c661f54184822705aa51f42da8cb51a260dec0d387e915366234547422985b20b543ea83391306257c26b98670451135e2db8a05152a0624633422986720b5416c80a50faa260c1de82fd12be0ce4a3e8383051e18f43158d611b2a3524ad5822905865a0ca5a84950976362c07d84d710720c524c1c33905aa0b6431e86d5075a0ee24afc3e1077121b6bae971113051f5e319863d060e0e1c6e747d5814a2cea34ccaa70b6a2cc4a3e85bb04460b3457746058332517216ac75305b20b541d8899f17e22b9c5048277264a1ff43e883890bca16d4639864b0c7618ac188989105325be423e80a1096a30421c4c6330c561a5a16ac2d507111796319862b0d390e264cf8ae685ab) (ReplayFast.packedGroup 6 0x18cc31d8c6718e931e6232919498eb133c4ee4c738da616d42dc86bf086610bc23d852496e3040c35547018206060c0f1455782a6155c3808b711a4931be32386dd0e39307e0618c6696e318cc2da85b929fa57c425587bd085e020c68b80c105624342380c043018618cc31d85b50b723224019987b01d261ac6928d171a46319c28d989b208634842678d1f08665afc68984bf092a34b40b887008aaf030c0a986330c76155c60f94fd18ce133c63a8c6f0a3657f43f985bf16e131be0a980c3183e319c63a863b0c66133c639815329fa31e40ce8c9d193631bc6514c7982a653f466e8ce519be31be25f8c6e98eb319ca7e86c70da61522639cc99033a336a633c6330c7616dc6334c6f8a5e2dc260fc0c3008218ec2da862b0b6e16e4637923d183e01d422f847b308e4d9c25b810b022610cc27b87f31bee340c0da95d0983f18ac31d85b50b72307a2e1c0410da616d42dc8087010a01c403f81830692170c2174c6f8c7618cc06184d50c7616d431585b908ea307a2abc0c302a618cc31d85b70aae319e268923c8b875eec36986bf084e14940bd966b0269155e0a98c430b6a16e463385c330d657c463784951bca37bc0a985b50b7210cc27b81bd06b61dfc4248df70a5e155a637c6d30d8e15246398de11bc631bc8e3919e98e737bc0de835b0f0620ec8cf8df68b87054c633863b0c66030c2678c430b6a16e42e18c7308f610bc24a81bd1bca37bc077835b0f0620ecb324c738d7e1b4c2da85b90a4a10cc24a8df7037a37946f7919f238e0d6a2e1c6c70da6054c08194fd09561524060899f0b3637ac6fe852f0b85319e0818de71be236d46338ce5006a37fca7e84ab1bf203040b582b7056235046ba82511db1319e2da85b918cd31be07794952c9a068cb2f8d0298cf57c46ff4c438b6e12ec91e85be983f12dc21745bf8b7e37c425f8de696e3054c2cd98ab0b851fce79587f30a5e14c467e47f39bc614dc68045c38c6616d43158c1f184a191c36e871f11464c3c95985c28f7b1b4c2da85b90d7e11f4abc96be8e0316d42db8c35185e17fc96c46998692021c09b45bf8982130c6f0415382a637621c5d4bb01550a4623b986e82a716fc380815319b22dc46eb838b2bfa15dc026815319b200f40899269011a57f427b8ddb03563754148869901f2156442288490ef61ec4ae581dd197a066c3f9438b9bb62dc46eb81ab0e0233ec1c581110f7a1e5c40f8ddf1baa11bc07c95d109ee3684394857f16ef1254270470182a61c0466c4b718b2e377a5a5c6c70da60134028854e968304440a24ae38096508256fc2c307792aa6a2995cc940b044c93447f1ae2e48023ebc51131351f3601295228f7b04441c581448e0305840b78cfb2c22375a148cddb02a6336401e86330c7616dc2dc852d071614bc67d8dd3009a597c22e985b24d1054e0a98d87052235ac3f887d68b7f16fc68e429182a6361c0b485b70b761ef414887011aa11ef63e695db0f791f360a98d87023e095c1298d6b17d634ea3dec1531b0e05a43e68cfb021a2aa464b8adf024e1ef45024adf82a6361c2da85bb06720cec69d8da1056e088a554c7cd19f604346ea81531b0e05a408f86330c5603d4502812706720cec69d8beb2b561a6a502c10d008a37540a98d8702d200d42db85b90f0a1e2c3c892b108be4c6c2318dd308b214b40a38375070e3542494d7350d351f366ea89290f9a1e2c34c81531b0e05a401a85b50b7628146b58aa91a76043c093833906da56ac1118da11aa2377414782b706ee325c975820095531f343c58153053a361a502c1531b0e047c5f5829d1a7524a60a98d8702d2039c07d80ef01ea03e46b58cbd192e34741488095038e354417780dc8f9b1ef43e648c184be0bbc93c47cd806a375434c81531b0e05a43e692b08fe75a0c64b47cd808e35440a98d870b6a1f341b68d3b067623023e6c11f0daa16dc35f91ff06d11a6622f846f08c6319c6eb4201812203cc0554153823e00d436986d50b7616e4c528d51008e1ef40a98d6b04961fc468e816707ee37143f982cb05a632f40258201007603f404a80310f9a0372100c7f1314a35440a98d6b0496011c34c8035192e0804ab447f38d321dac3bf94f5051e080464b9531210e32f23f8cdd90b7f166c6ef45ab81fe482a100c5b50b760a3c14994ad1a75054e0a998a51aa21ef434c92eb006a080465e85ab192e023c3f98d1d0b7e0674055828f1bb2623c8018d3b059609243f881a303921664c028cfb1bae49043bf45bf8fe63474c5286330c5637642cd85bf0d2d1fce1008cbd0b56325cc528d510f7a011c34c803502ce28140cf8d3b04921dac3d881a703b916ae1008cbd04d662946a887bd008e1a6401a86330c7a16d42dd86bf28f2041469d82491b420ac419282cb061e024c2d58d1d02ce069c3b5877f019116ae0c081e328ce0f84aaa83ba86df043c55442018b5662946a881530f7a1fcc34c82011a3a059c3c392eb0c7618ac64b84b5033e0dbc147899f0156002c6ec96e302510dbe69d8249020209ac1929477059637141b783790bfa33ea3f9d31306a63682100c10104d6054c3dc98a51aa21ef434c8d3b03ce0924100832528ee37143f88035038e035c67d810f02be0de4a6747f18302442a100cd511a7609240f3818104d60a3c96b82008f7b375407d80ef01ea)))) (q (q (ReplayFast.packedGroup 6 0x20d4424856092d737842978df092cb06644b2495d82a6155c4a5c0e718ea57cc04a96b4909705bc2ac88451032212c07c80f718ea37846b7844311823552425c5591096351cb018de09277054c55484268a9f054c21394910aae16d42dc8cd916ee28142a78df3194a03e4af884ab19ce10cc217803509ee11d44a58de88a9f054c2138b77140a155c66c94910b6a16e42a784f70a3624ec6c58c8f19a603e42558035085e11d46c4894b80921d9c3c395069277054c213854f0a3625745bb8a050aae3364a48893b12952596087960c9297109c0a9851b09ee155c4a580f918ea15dcb418c9a92bb18cc31585c317d61a6a49dc54f084e155c31985b50c5616dc4ae89650aee15e449d896b0d2e1d4432486dd014a0fd438e494b8aae1d9c0358787109a432ca838cde8a9f054c2138b77140a155c66c94910b6a16e4219950f092a12ac64c8c9b009203e42a795fd190a00d496f454f9932012464e86c70da6153c6438533129601a25bbc63d0b6a18ac2db85bb048e2ddc12c825b04aa093c6b08d351a92087cc2695e096ef091c2db85bb1b2a09341208d5c940b155c078803319b252445028dfb1be62ddc6338d950aae03c401981530b6a16e4219950f092a37a40248c7919952dde0cd8556940b155c0cd8153084e28146c58d8d0aae03c40198cd929222aa46c494e1106a319c2da85b916ee10ca502c55701e200cc66c8153084e52442da85b9140a320c66f851b0866543c24a8de329c21dd4645c19b2d29320e2ab80f10066066c0a985570c6616d431585b70b72320a502c55701e200cc66c8153084e524431985b50c5616dc2dc819f15522814641cc67086615ec50189ff140e1a5c3a880a507ea31ba633c4f711b24b82502ca051bc52aa62da85b918cd281612d8557033e03c401981530b6a16ec02494e10ece1dd43c38a0509ee542409690c300160ce469e91f10155281601987670f0e16d42dd85b9069210cc0448495015a480c005828f024e087cc2e49ed84de4ad2213cdf70aae37bc0a985b50b7218ac213863b096e10bc23a845f086613dc639816f13da15644258a0501f2327c0198de500924ac412d82551b1e57ac69f4a0582a616d42dc862b0c7612dc217847d1c0527b62ab8def02a616d42dc862b084e18ec25b842f08ea11f422f8089010e10cc27b8c731c0627b412d8d8f0b6e16ecaf582411a8527be64595eb191d27b629689ef0b6a16ec4f68033190608841af8c9293df59dcadc49ed82de03e497044278aae109c2ffc0f91bdd109e69d8e030b6a054c36986bf084e1494a878de51bee17fc2978dfe8f1b069c3c645ff8aae054c69d9491084e583c50285b50da61afc292950f1bca012467080351bee1b1c2a485b50b6e27bc2ff89ec940b109c449c557033233822ffc5ff00d1109e213838f084e0d546d74699809a2812213c4271a76054c2ab86330daa16d431585bb0d7e1a6ca3c836501720ac401296df0d32125427b8def112637da213cd3b1552054c9be8135004a0104319863d0b6a18ac2dd869b1a9e02e4a3c958f084e585a6a7c025004618cc315869b2b1e0414190808a9553054c69d949100821b4c2da85bb0b721afc043808500e201fc0ae8349085e5eec27b852506fe08847018df71a7e2aa46814d4788de136496d85589a8336241fc8d6c9a77155c0a9847d03b24fac137826d272534c6ad98d8a9a3b069c1ad4d0d80e64faa67dc16f02c23402678c5330ba533be02480471aa533660b78ccd82da3632641c0370066322a63ac0f92c251e3625f87b48b8700d401b8cce8aaf054c641878d0aae31d42e180ff0d8e1b4c31e86d50b6e078c0e581c70b3a15341d692910fe632f64f88cb1989a062c5ee4c758f1a166c64145578aae320c3c6859b19891f0e08895d08f7b4dcc161478d9906155c0a98cad18ea1a54c4181530aae32b465e8c7508fa4fac6898d1104ae348407d8ccd02d200d42dc85b52d7e13dc23e842f0096010431d862b0b76098c1348d0f1a1a4ab402387bd1a4653f425b80950062042c095878b0f1a4ac4b10921d06ea61bc67547bd808e344407d8ccd006a155423787bd19621f0a65ec5b90b6a31d466c96be98eb619463a8d210b6a16e465e80f5191257c46924cbd997a34344608d0f03ce040463a986b1a4634b4690847104aa00dc02580410b7616e46778c89012a00c4085811319d60594a6783752bd2344a677cd0f008e34b469084711a1a095401b85b50b7233ec3b487c719e2344c67780a11a1e34b412a863b0b6a18ac25b851b2a1e57f4c4f94bf19d533c669684711a1a09546878047006e33ec3b487c70142079c31e826b245e11d468f951d19e20b2ca4b9585064933eec358d2302e205946898ceb04d648bc67884272bf933c62da85b919df10cc66cc51b1a4931d66968d2108e2333463a8c8901ea619466c816902d6344cbff8d2299b332f468688c11a1e011c6968255006e16d42dc876725d61e1cb6094c509ee12542194c7598ea5a0a65ed865309a345a65cc35f2b5532c62da85bb051e5cd4c404c8382a6320c1c44c978b6a16e423e98612d7d32362dd85b90096025401886d30daa071c08e4c8388fa310a633c47530c2543a621c6330c56319a2abc5571886054a63fc62b0c661a5c633d8910d39252670489488aaf155c6334c7589563492633c1530186) (q (ReplayFast.packedGroup 6 0x2040238faf29f2090c2f885ef0d35026e0218ebf008e3ebca7c8d071a0a29ec04d82f703ea08f4a7c80471f5e2aa42f78d0700863afc53d809b0996097c34d4aa9a9f2011c7d78a7b1a0e010c75f809b1a0a5f4417b409b81c200a4013809b013a48acb9c845694f7010c75f80471f5e53e46838d0505f20bbc18082f713df1914b1a869a92d70cdcb424965837658724aec3d3078a2c2a4a5c0ef0b951e36a3985c52ccd156e042808926fa04dc2e2855a8a2f1c5438c83b88a13142428b86d88f070a8c9f245c38b8645fc25f91788b87130c26091748aaf109c2e18ceb0aae04b4208863b0c5633fc0778cab2d0612c42cd8d0a8bff35c40768cc48b87170c2ab80e70bfe252c3c181810f1a00ec646920a8f1b579c3c6494b825a104431d862b09625a0c6f780ef19891e0e2ff85c3025a104436986bf0f06166429347838b86155c3c194671277267c2bf47838bfe170c2ab812d08221b542da85bb0d7e1e0ca3c83690af616642cd889319ae56a45b0489385620ef23e2c12d082256a23c1c5ff0b86155c01d80e70f1a025464694b501ba1b1c319863b0c5616dc2dc859905061334b6984588bff170c2ab80e7025a1044319863b0daa18ac35f85ff0f06009405d920109621f14aea893b06ca0ac4449493b8aae170c2ff878301ce0094315863b025a104405d84b10c6616d42dd94791127166cbee47c58c5618ec096841101ce1e0c01293bb01751e0e0bd812d082218ec36a85b50c5616ec35f85612a4604d43c6947906ca0ac49dd96de8bff170c0bd855701ce1b1c319863b0da616dc2dc85ff0ac2548c3c6826b112613442a6845d0fe61e0c3e280ef1bd9224e09684110c7618aca5b856b096259a405d47c599861674664478dabfe32cc0778d6e8f0713dc03180e703c6068c3e145ff8b8618ac31d812d0822039c2ab8025017612c431e95eb0bfe5d9444c45ff8aee626a2e1c557084e348407780fb195a344455d8d168ac300ec2dd85b915c5155e2b0855701ea109c690859d1be9155e36386d30a9a158407480f5084e018c09684110c7618ac25a8d2119fe33046f68df10aae37b467f8df10a6218f436a81cb075a32f22b0c4271912329c2cd8c9e8aaf14c409685b5022206e4ae88a7b082e2972213d5f30ac203e463a8abb1b4d0d4e031806110ba1802166c4050879054e3e28142825b18cc31582cd0d36054cc4185c30aae109c0b3803502a604b4a7e847b0b6a16dc309824704c60d4c91e8cef0bfe1dac3c184631bdd1e0e0a9812d29fa37922ffc5c30aae0b340a9812d29fa61ac6398495106a17fc27084631a8117fe2ab82cd1a61170e16685570ac303e407b8d6e86a718ec31984cd02a604b4c2885b70ac64a42166c153025a53f4166862b30d631cc31d84b6859b054c09694fd0aae17fc0a98353025a53f4c358c73092a155c1668cdd0ac232a40d385c30f061dec41d87ad03ba019c26c8c1f097e336a2e1c557034e054c096986b0b6e3474a4a98a919b515862dd85b528f2054c096986b059a333c66e85c306a653f4639849508f6155c02086d30daa012c04a88c12ffe49a46688cd3023a011c124816d30de336c2319518859b04140a98353025a614427b847b30d6155c02086330c761b4c36a82cd00960254934810b023a48e4c3781a3099a037a166c1050b7616d4a3c815306a604b4c2884f708f6155c020856125a60b343c6810f034e48e23c6c55702ce054c096985109ee11ec65a8cc1195e32ac129986f197e01242318964859b054c096985109ee155c09f82cc8ac3155c0b38153025a614427b804d00a215843c682cd821a0b3491c478d82a604b4a7e986b18e612542ab8cfd1956118c3c6456182a61584096484b88c64ac22b0d4fd1bdd153e23392b0884f054c096986b29fa33821a9c153025a53f4c358892825b054c2138c97025a0d4c127854f314a577cc528d43309a35321a9c12d0a9e158498983531b751586c528d42825b054c21394910aae16d42dc812d1bda158428d95f1193a0644afe8d008ac304b449d8de30a9e212c2ab8153084e37b407c8dfb292216d42dc960f19be00d4a7087670eea1e1c2b084f70866125425589ef193915860968cdf0aae583c2a7893b109637b407c949112c904b62a78153084e524449d884b0aae05bc1c085b50b72158424a843309ee146c4a5896b12ba174c0968cdb0a5e3392096c84b02de13dc1c0895d0ece1e1c2e9816f025a067c64c852f194504b627b86330c5604b434d833930c525ae21381532922153c49d85b90b6a158424a843309ee146c4a5896b1096155c0b7968312ca336c65484bf1a3a28163c1883b09bd25ae425855702de25ac66e80350ba5252e2ab8c752d0657ca2b0c153084e155c4a584272922153c49d85611096155c0b7838115522ddc4ae8a050ece4bac6454a059096155c0b7838112ba01ac41d8a0496ef054c2da85b92be212ac66e8cdb097e5a0c6544aa9884e054ca48854f1276212c2ab816f0b6a16e401a876700d64bac3c3883b13de2814255843309ee174c270896a940b138464d49ef8a9e155c0a9819f015a002ca84812709ee0ce4a9083488ac3212c2ab816f0702054c2da85b90ac213dc21984ab2be625743b3806b25d620ec26c8c8b1935257601a8037006627bc642484bb14a33ba2b0c55702de212c4ae896b09b2) (ReplayFast.packedGroup 6 0x437482383f9221d23fe9ca84d325f653a247dc31b2a6123e6bf2937f04da19e424484cd14e611e49f548f7afca4dfc13686570cf21224a3a84b1020a1044096927d25460c921b4c5c506d123d60cc829c91e3171428e91ec91df04b464a849b1b8d23b6306924491cb0254b4e48d78a6e578a284c17f0a121e32467c1a5028910f63c0881d0196003c21e48bf880a118420e48bd82fa4f1a454c03301ea1da2133c26706b255f4a82489788d200e407c816d0ecd221e0d881dc90af1254201842c8fef1c64197957a8fdf036c34383e1276d17e600c86870e12114c2fc91eb2e7e08ec942936902a2154a3e4c6f918c51bfe36f8c408d2316342c98a788c1703c464545c388d211c48bd44fb85ae0b4c85044999dd23b7c1688f0687873ddc0cf8e8887030e0481b83f320490e061fc97f485bf11ac20c42bf81da03cc709423f82ca058c88c421382ca051203ec40b2d7901ee00c804d260501e62a092e7005a1162020c60b0d2d00fe01c849b08d24efa00ccc871932006201dc6430969007677782d32121006600c89188037196490b4019803225c401f804100361f2403d8079072e006c1098963003a13ec11f890b12b61fbc492401b80f601e41cb801b0bf601f44ad8beb007501f627d890b11ca258c3f68924807713ec485803b007e01ec03e85bd057e184c47f86592672226c8f48887125e09fc161869527b9006e00d8968857f13ec01f828f062607fcc3b9060842713ec00e807b047a17da03bc27905bd01b6372942a807b08ac37f401f8b863c3c78884bd1e19006e348895b09f6242c3a98691003213ec00e804100f601f44b889550caa006c18697cb127225144a6841712221c1411f861312c62494849822b127e1604853401b8af64cda00ccc8d00360f4413a8019194e5dac45888b50fa21d8c4b4869112b6592c46b401b8032006c4b48655003e23fcb02827f125d007e47f801b057e590c48c8311191a006cb218beb0785006e00c896911fe0ecc4978c8d0ce209e4a728924803322a400c8c831289006600c803d121e13ec00d890311da24240ff84fb11da1c6c01d803f117a0ef472c401b807a006c47c9339113646ec94588ee80370064454801b1202475444d91bb2516248200dc2750ce2243c387807900ee01ec03e933910ae228c987801b015212648e588be80374ce444d91bb2516228c3e8890f04ea193414d81ff1219006601e890f092a13ec00c83810036244c476401b807a243c24a801907021934338801b11f224ac13a87f6803700f4487849500320e0432686dd00364cf4478401b8dba4cec99c889b23764a2c48f401980da006c00c801f1906084a1c0cc8d065e56241c0890f11ea23e4467889701521a8c5a148f587a219c4197958907021c64487864d11521b74637932727a60c4c37d88f511f655ec47b403d807a00fc4f785c5120a0ebc8f0490593de01049fc890f0c9a13ec4828907125619c41e886dd27a61bf448f490580824fe4487864d09f64cb448a8909263a24124f7c8a9192e323433889ef121e19349e98ca78dfa249264bc6dd0dc22402646c4fb121527be27d905c921f22a4487491584f260723fbc3d90fed244e4848907120a1b74bb7490f807601044a28c8d127124064878c831229239632988e4915322a449248e5807e0104be648cd84564c82454c8a911ca244c1c1832910662332472c3cd0dfa1b7c27d949d06525bfc48148a98dfa1b7c27d88a919325bfc48348a98dbe476230ed1bb0fc117c636e938689f727bc2f888e5128a1b7c99188ff2742229c3b188a10fc6193c387807900f624941ca86fd2c4a0f3449796ef1932187448c8beb06520d041fe888d062213ec64b45f19152240447f85f1190f255446b818b125d24064549323120122a64b48ca7115207fc472803d007e251464388d7024a3d52454c5ad11ca27bc4a289190dc6590c1d8892f04ee255427389250dfa22a2656c5c52aa9329e348895a990f251401e803f190e3d3a64bc03b007e01048368e75052642da643c12511ad23ce27e918691cb321c4f7870f007a0104479857912aa25a446b848524ee193449f8c97129a13ac2b197ab0a4e258c35d86db0b5e19a438e8549271a0efc21b88a310de218cbbd82730312089ca7d88e4992f1bec274858323921b7464b48f3992e23cc186896891e7321c479894d13de1b74c0a8954990f321c49c4c9b808a4e7264cc32f2ab9325e641895a991b5f5c6468969007e0e344ad893f0c8e49d44aa4c8d807601042be84b8990f15dc99b4c83807e010437785dc98f31934c0645dd8ca6177263ac6bb0a4d31ce7a2819d1c9d319e0de81b51f41307e76881b91d692fae48c838312492dde35d86c90a512c2e7ff904f0b8240e2571d74b1e8d27be4f78970955338840cd8f3e94f705b47b349ef93de1d4449794eb11ca06344aa49ef92e20f8c9c8874d264650a494d86cb2aba0ef22f8c3b30be124d620b91ca91e700f402085630a450c061e383008d231ba477645f184f6198cb024301b04a497204dc09b0cae026ca7c865306023f9c0238faf13de026c32992251f4e17c471f849b11e624d414985c11f6e1a447fa49ef8cb2026a2f8c09b0cb2010ca988ebe86033f7c17cc4752f85026e0218ebf008e3ebca7c8d071a0a026c08085f105f20c0406a89ee8be3010c75f809b0202))) (q (ReplayFast.packedGroup 6 0x26040548a189b0f02a4a284aa9a6522aa2005c2d30015319e0cd81991c61307e60f8c67034a06ac75f443d898610f260fcc67183d36160e594629af746a4752849b231135be8ce84c1097a3c6a4d7c25304ae41aa002c469000925d60ce8e70918b113c9d147ffafbe35ec6b7833106661b2c193830d0ea6361c4628985135e195413b839b13661ffc0c6876112ea1dbc4dd97531b0a26b26c3cd7b0ea60c346b7833106661b2c3b786551412236c37e89e713f2139c0c686b9130227746c2d7ad0cf2424c64195b7099a4a84b7b826d142d360e334925c9af70cbc4e24d77884600c26b7c32f1aee26a46b786cb07920f344ce8685139135de1e089b69aeb101c9184d6f9ade0f141e089749adf0cbc4bb83cb135135b6613840f006135ae373944e9abf309c9304d5b8766498a6aac4eb0aca149a6a9c74d286535460b5816f02e23cf2150c2a105660bda491c4bf072654cc21f42f18ba23eccabf429f83de0bc4027847d0ba2489414f8c272cc5242619586e112110046491889b0021319e0d38c6698af315c3af8c009a9f1c0c4dd4d4184c607e24e7d397139d34f62c192329a7704940ff8f529a6340cc0cc8f7883ef07dc1204d1d827e06949a14d0b90da2962683c6fd0df21bec5d54cffacc232f267ec19d03363d02678c1010115339e751819d1f1d337e0278263011533667ca819920b52dbe37186e716dd334e4bf858b0b26276a656c5830b0e2762622d1351eea13f48a2486580da21948e54b838a6223da582c039006e00cc72d496f970608ac58245f38b8a0cbc1d885f292cf1b64290888b882204b23f4c75328b505061e583290e2213a40a0888b0fd20df24acc337074d254e20b938f284d243e1e686fd065a243ca53889b0e45250e373832b2f351f7613b91d08fb709a413783688bab181c2ea47bba9422db43738c4481930d541bf400d81da1f743ed87bb0ef614ac00680c8927b195433b874d0d2d24de1b283310479245e216842f0dde149247ec03301e64ac247bc1650abe4c0410948d5879a21c431246a38756549436a83371969189e3178637094e595cb4e415384ea1214b8686510fa6189a008c7230e42185435192a88017092c008877f0192002c006815290c3130406648278cd25d9a3e7d1632c1251d205ed65701791ce638897da8d6f122c20746a9817e0304012943e8b8f00cc01b8039006a3d4c70c84ab1ea110ae1e3925d115a1fe43ae87210d5246fa14ac29512a6171c49b8cd9128615dc21586dd12b110ae01c865d0dde10ac66f91328b8f1934019803919a6254a14dc3e5252d0a564b38295061a250a14ac96112ce254c14a88fd05361d4c2e3429b92c2259c4a9829511fa00cc01b8937128a256414d875323e9171e931829b8766171a14ac95305360d5c4b78033006e00e433b86b7126e15ecbf692ab2fba4ef436d85fb06222564b8e87cf05291ade0198037128a2564aa886b70b8f23540c5892c853719a44a98033006e00e43a9829b126e19444a2945112b220948fa87390d6e24b214dc7530af65f3c9de891712b20a6c32585c7125a218447b884f2ea624f235bc037007200d41d8891711aa1b9c35b882685370a6c656891699cb0f3435c47fb879a5e9a1a1c1df03c2022a171c6e130290a6e13b832b006600dc01a82e3078e1ff43fd87d10fc60a6c1a186a3294d171e01b80390dca171a66fc033007200d4215838d1d223dfc15b835f2d36009c01597e92409336e39192472fc51ade41f87e32e521adc1a146dd8c8e4ce498286dc99b31b7c2739729107e5cda36ec03700721b742e34cd3890a1c8c93284a0840303cc12592f7040133461218245011200bc22b469982ca05ac799401980321a62667c01930a522e600c88b8999700649634cc180325eea65ec0192a2532d600c9424884b00642124cb380325c92141c0190505114600c8450995f00648084ca78032479264cc01926d5325e00c9368991b00649b64c8b80324d9a643c01925d1220600c8880990700649424c27803249ba5f5c019251d2cbe00c9268957f00649074a738032485250bc019241100c600c80308117006404549ef82ca33c24c3c99d0626261a1ffc49b1c790f6633b83fe87af0f5c1ed83d9170917e638b9772861700643688337066a09fca1241d58cf217e495080db0c860c2c18784d3063a0c7c22391f903be053c0ea49718b5a1b94194888a92d3058c0a1455b8ab60214044813726fa00b410c843090970124425478d82fe1e324b1c0372925180e36f8602855f1964157425d8b8a09724adc71927e5252e021894a874b0f341d24955891256da282c6e30a09253632497ee928b1924aad400f82be003a166c46105990dbe0cc836e80f311dc03c44f189e25e4a49fc57b2db524e60749804925f194c55f492b8b8a309a1b2c5c506c90dae2e2836a86cf17141b346f58b8a1bd204dc04501352496371965292431a1c859491f8cae5f4a48cc6df2939245637c956086930d2490846738e2219ca378c6f129fd244eb96971e921f0f34b2c4887803211fc13692e8824f572c9788886807f0d7cc01400f821a049a002c49b21921dd40568005001e00fa486c5c52c65212e07c884a8c17126c305443d8382057c0868537087a5772485cb2f2719242637d94c6920f3fcc0da8f26920b069c75e4903942e284421d8a129203) (q (ReplayFast.packedGroup 6 0x51e0af81469c23095c70842f184d20bc2313c63f0c4d483633c939489e3123c2784cb3805632ca302c6e10c09482601a93fa8ae701342b952058dc25172901c3c92cf947e67eb81b922d947c60d581a91b99338e67181991a4d47b60cd8c9ea1c70fe4871495d879e257279dd6571e7547ae1e292e2a3cb03dc07c90e0876b0ed4a9851e18e461b7cbc050a79f0a130475750839f2a420c89143818702429c86b45ef8bde33428ecc4d30a76388631d863309a1386670c8e20a3ab0dcc1b88faca1070cec84151d38d8e1b1479dcf3b240107b624481eca3a3190c0fc8c829e831b4436a8f40a39345cc89183f321d9471e8b8912107e643aa656c3d729e20f5c59d421f856e4814040821e8b1b471c65689db0b1a27aa8e3c9f513fa16044f051bfa96a5824b41953109125052796cf2d2d594676208812d06060bec2564f2d9e5a161c2c18c229e5b30a42c68c4c86335a0cc169530842f085c796431786320c5c04551979ee6066481651959f1e066482b51939d46066c82b4233892208ca757ceaf033a384a1a6d19303560d328c9cf9f0372415a719ce330372394a7d1d1931f4606e482d5193834a06ac7fb518fa0b2461e0cd8ea4a2f75704a914f439e86463a0d8c1b1035e3b028bccd6f12f541b683690169adf35bc8c9919ca11f423c78f513387760ee415b8368a15703bc07d8eea9e3f42ac78f51098cc65532769cfa320b6070476950efa1164e4496450c381e603d48724747a1861d1a1e1c3c32061437686e818506cd43761b393b506d543260e58ee698cf319c99850c38e921b2ca2250b98732063a7a1c4c31e39387e0cd81991c3d39367c9819d1d49389e72681990336389a726ce4d1e8542ae7f490ab06ea445a85bccaf06d542ce0cf8e70a01b40947d1837520193afe05a8ebf1e77199415486449c3b387479d50a7a02e0fd4860509d809654e404a8ebea12f06747424ddf833a3a22162c665058937666ef8dd89e3f439485591171fd2425c78f400b81da002a84bc0ed02c6002a848c24d2139423e78f81b51fd1422e17992c8a10f04d408a8f5481bf009406f50138d9604727f3c2b12dbd3d367a683f91ed92b8e7f38ae29a3b572466e49059a3a24149a144fb9f26066482c449989f6126480990d4a10b5d5c1dd506d83323d827c2cf85033a3a5a1a6c1a51fe107ce1a681f2a0d754c434184d129de124405f5069a1ea0fe48664d0f82c6343a01dc631007512a6c2884a88b9b12e4014848d0b994196816819b1d0907de8ff81f706d1417613794e29c3b06640cd8e1c9aef0a2c0704a238c5618ec258440f984e35dc2074959ab1a2564511504f851600c2823d0f507e64332809c2db21113afe36a86d31d7d4046afa8d169a3f537c2684d0f86ea002a5d5c5b71a52344c68f8ceb1a1e627c29b837517553c3e34198391e1d3ffe0448ffea0070cc41b44fff810a15ba795cf2b234d3fd61fb90fa9c630acc9994e219c4238c48308255217d3f9e0cc819b1c5538be0cc819b1c5d3216c3d8c89033606646424f418a120d3c7a04fdf9eb60fe47b14fb784da33c27d7c4892d053eae1fc8e729f4f3e7c0db903289f713ec24c4f71816a02dc0f64f5d86be0b0a7aad61b07710b1e315863d058d0ad615182b50c890d460bf923706a214227a5c1ed017537ae0cc8f709bc7378c6f54e559e96067472a4f5188ee116a15cc2a505713d3e23d842e9c9b06747264f4182fe4e9279fc383173d291e1d28a37078e291a796c6ef2a350aee7dd90ef06f2423a153c2bb054d103e0188beb081d3cae236846722e93c6eb5c86ef04413ba67748f429e273d7485c833b20c93ba680e833b1ffd3b76024804700863b72712c035007200cc7124de79bce3ba26f5cdeb1e5a058c79e4f11848e090c6c64f0f88b2606a710ce311c413bb602380451f2d379e07b8de69dd3379c07d80f31c9937ee0228dfa9dcf134c23b8e908b87118c2e14ecd86e60de484a4ec38c62474a75fc11d165d0d7607c804502c2172c1ae468581fa025434294b49d6f06940d58fe69d6b5644789836c9c1301147044e918d0639d62688e6d89a6123c22c4e0b808a382a72dc4c32211377e07b8dde9bb337646ef4e5983563f226f1c1671bc5393e1ce86d89bb303ec6ec4e45881200c2718c25904a2095c70c90749c43384470cc247241a3632708c25304b641a2705c049008e3eaa704c04700863ada6fec04f04be022a6fdc0431d7937e60b4816b223929ee6a88a7a9be3023cae54deb82d2059c0af8f9899e3012c6784de99ce2182c86d483983ce20e26e7c1111b9d0d8e132826b06c5379e6f380f101f239b26f3ce4501ea404a075c0eb1bce03d40778e0a9bcf39340748ecc81d703c407c80eb1c21378e0b681611e5d378602580fd0115377ea4c8ec31dcd3776132826b06d1376e7e581b51df537660768ecc9baf118c8cb4dd580a211d40454dd3822206e4ae9438b87165a2a0a3c10d028d1a1634280e093df01144f7454f8092153a44bc787112d373e1b9880086b718ac31d84b4859b12fc1ad95330599371e0e6941c9b8b05c44b14da18a2a57f26cecd9d217609448384d9d84a6095c8334d8d9b1a367412c824b212d36766c69085049e42fa6c6c24d04b6095c8454d8b82f222e2629c25f0479288ea08803087bf0f7c51c83db14450f7e1ef8c529b13) (ReplayFast.packedGroup 6 0x5a0c85f407989a601e40e745e7acf60b0a283d1ff2f4907b62f388510e2e1a0c3a8876f29d64f743638507170e15fc0f6875127ba2fb494b83bf0d061c5c3868b8517922c1c5f1864d0cda121498e8ab70cb24b7c84983110bf621f444a82730186191403e84d2970f1d444aad3dd252e167c86485a48a0f483424491631ace4dfc9489333007507b63a894eb03da141c4aa818b165125568e6818b249a301445394468a0f062c5da41ed8d061c5ca77857712aa4e5496980d903da10442119291025a1c14a7b81cb0b42141c28a8caf277521464288bf110a225be0c58c6a90a325bc5ee8851079a2e12428c85117c525bea1f83c710a2243c5da48518b062142448c6df17b121ae37d8583002313a400845e797e61d443b794eb27ba1bdc448896f17be2f545848b8717da19ac21d822b0bce2f94435496f98b63194a278c392a9e2efa448ccb10ea21dbc37b93dd29d619dca2e818b17da2f4cbf1866b087621543b0886f114a179c448933912de17ecbc8545d97c630a4696cb29176a553c6314bf39a5a2fcc634942b17be2f542748ce5170d50ae0c58c689a5b50ac5f88be328ba160cc098d2d16f550ae0c58c6b031630a4a158c4ca8bb37cc5e748518eca2142389c71306561b9ca4d542b8df650aaa27c18b165531960c58c64a87f062c62652ff84564bfaa17d24d114e1c8a5f9cbf3031631b25f2d2712fc62f92a15c66f08552cb68e68b2ca8530f2498e5425879219b498e5421afae4a44906540d89d21604a069316a82304c408e540d8ec25de29ffc4ed27fd431e07790c72929479e8f39374a6cf451c7ea853122a14c76b86983f282d391e272931c9c3f1b1c9b34605a3c60e0c302488b9c3e391a256c0c1240212bc2568657013212c22bec6550e2a3f9c05c82b10afa4dec04c9327111612c29fdd3b718cd4fce142979ca7d708ec641531d8dce4c729e3d04b03363a5a9dfd47327770ee48cb53b99eee066481853b795c61ca45544fdf83323f7a9a6d34d202d471601280bb231d054e0a991c4a76b0ecca3853a381b64e8a9d6d2590fde013c94d53a9ac8a5dc4b8653a38d0e0c5ca174ea5878e1ae2725c321064633c47524e23a32614447164cfd99fa392c0cc8e22a73b0ee41dd8331041e0da29b8d59d22653cf69b8902e9c8f3cf40ce8e469b230fe46c85393a06206647bb93918a224532687c0ed1a1d4e3e87483f3223d4e1e31786370d2d42fe31f84d0a0eb3dbc0ce8e8086c30d849524e119ce606747b1436d9c220db483a8251217d3d567aa8f5d21093f660dc8f9a9f433e847ec9034a6e343dc1fc90cea1c7438c88a536d8caa52329b5c6bf0da661c4096436d84b20db21adc12d08220d6a9b4c38314854d9e35f86d50da6259a10bc2f9042e37529aed35d1e0e06d47eb535d837606dc75e535b8c22183c045534faa4a0e8c145811d00613e867ec8fa0a34f3fc40db91f89e5f05940b581711e5d3c26239846f234d34163f988cf1a0906a60d48f08a68718c431c869a9f5706e40df8f9c9d9701240218eca9cd73eac7354fd9835206947ec40bd820a0ad405e496986e625a21c5c08f07154cf65f593ff00614cee125909aa66f05940b88f98a6670ad4a984fa1836e3e82998c2f92a3e4a42996c6c90a414ca637d86fd13614636233918ca64f5f9cac7428d8c8a595c1465323aaae1a6a98ec32b2b3d4c165268a53082e2922981c6690fbb193c3ee530184fa00c2151cd6728ea18e41519672a513196494452fd8c5e18dc34e42eb8cf20bac9bf52fbaa6202fc04c84d0a5ef3e54753819f20b53286693819b19414bc66419210a5d33a9c0ce8f94a5c73de40ce8e8a90e30f44438976a9c5b38b47a4819d1ca538b60cc819b1c594766bf991d89feb244c7fa9020a09f0474b7a904f07594b7e33b9672a5b75cf47f8517785f2547c91e4ff592263fd4ba84fa79f4e06940d48fd69f633b041698fb09e57118c234917681e303c480a80f31ca103c607b80f11cdd170e2e18f2aa5af11fc34f526f846a0c2245dc65724dd133e025804d190a0b5445d42eb85d6133a48cc6fd079a0ca448c52d38096014426952c786460ef2962c4e725f94ace19b83a119694ab624294d8a5370c7418f808a86470c84191808aa51f0f94bec46038c8e180a510c3c707a2288263ccc791159339637e8ce4a50b19e4b8184cca4f31c3c37c93b9257d49d61e68b80a4e7195cba3526faa4e1a72934c44d24193a9602681ce9be749cc390889b109e46ec44748d587062352696c7650c493296a338ea4922b09dc48a4191825a104498d8d2d1be632940c88d08a48f0da41de5061a0c23db2922c44d006148be24680e09c9f145c72783b8a4570ba417a86449d9306f4764521d809a05440e68c8a85a34d3c16882d71dc1486e19a8331076d248e2318922a42b3df40ce8e8e92eb25d47b041278126049a8f8c40508c21102859c46912c541860cf8e7e9ecb42cc7b04ed383323d926c6cc832e2934ae244935c9a3754c40eb436d84aa096c6c6836d20c1233e08888ce836347c469581bf1a3506b676981b1035914267a0850886171b54185400581ea0012093c0f9024d333e0e58cce82fb05f49d44f418d863d0253dc16714f5484633c95b690c303bc43048bd822a22f2467c161119d1a462c38690900b0f44402520f82be54a28bdc10322f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6462886df15ce193c5a186052d5e4f62302c1d9033e169c2aa91e0890307b400d832f2d0a07b400d84812dda1ab4302886b164251b45684605adda2ca4356946d15ad12060f6801b065e0a5c1ab968505332cec0f680a52dda2b9c43c88a30fa20a641e48aaf0d5e2ea214cc2750626193c43c88a30fa20a640cd92948037181414b81ed0d661ab43528c5b16e60e3c59c801b1b26160c634401b96e619e41c78c6909d2160cbb588ad24e243dc2ba83bd0902006a359c60518f91abe33c865722c615dc93e95312e0d1a96969896b0fde1a9435746ad8df62e1a30bc4d1242e4a32302c617052e07b435786050d5a341c435864b0e425bfc44d8af3163e46ec1e68d828d5b2da4357890b11aa1acc35686d52c35242e1e883cd15e9235635792d30cf21c641df86b30cae458c90694210d5a03642dc863d0d465af405c869a8d671b843598b5525011ace6018bb312162c9a357c3e12d2249643f783bd063a470c9d3460583da185c6358c5d16ea13a438686e1281e228430283bf166e58e4193961a8c0b503c45086e109d21c34302963906522f02302c60517791ab633c9163284249f4a984617852e07b4969861712d61fbc352d3eb2541185e30b8c5d170e192cb7f8b208c971b845b146178c2e21ac5a3864b12e62bd2325d28b1651185e6358bc10c2e0f2459d461796ea181638184e90e1a1b84194940f1142229c44687630c2e18122fad2cb08b9138e1c881ec852f07b414b839187ca0e363a89296852f07b41c6829707c20a14c1b9756871b1a945bf829703da1ab463e85f525a20e346128b2307a25bb456983910c961abc62a84e32e62550c385438d8bea4b44c1d96ed07191ab63528c7d0d4a2dfc4b886ac8d5f33945d746ad984a2d9496888d4872309d424387110d5a1abc35983912f511ab62438711262e1ae442a86ad25792b261e68afa92e32dfc35282970bea4b44c1d86fb09d21c445ac8b172c8a22bc45687eb17424c841158971186e550c618438d871a2b22352c1ed0d4a0f841429757052e60dc352cb7f03da2c645898b7d18ba30ec2c097e30ec2229457386a516752c961e4866d282d2c4e4358df316251a9624387110c9e4e8435286a710aa4c5a589cb132dda2f545624b1996fe2c6462e8b75281a30ea58ccb7f10d637cc5a98b130dc22f34b7f46a5a7421a9495e4b018cae12da57ecae716765c346084ad5964a3004b868ad4955f2abc57e970d1729186618d867b2fb90a5e0f68b0116fe0a5c63e96ed0c32604c62d487d87a24ae230cd2d1065e30945649685071b13a42fa8b1726560f4413a8313116222b445a87d124e21d8c20085750c324a9a14bcb7f03da2c045ee96ed052e317466d864f15cd0a5e1979685159621e4453876311461f444a18b1904ea0c4c43e829703f60e346198ba3079252ca5eecb7f1be621ac6114bd5a8da2f3637e8b9896ff31a46358b7f1852313493388ad0eba21e456b4bc590f2511c5604b7f96022df6b7681ec96032df463e8b0125a22f145b28b7f16b12f1658092d118722dfc46acbaf0683121c1c183290c4a235445788ad0fc649c42ba86a703320d025bfc48709d24f0c9334b7d96022df45bf8b5b16ce5f8c3b088a50d6a1c825bfd40f1136213c61d97e318b92df65808df316ae2c046f986e12aee308a5aad25111592c066348c2918d62c045a3c8ad0eba2d16a078b689603499c626494386ae306a35acb750dc231f20f6c1ed007a2b34151cb0103da00f435a82a3061a250c06d86552f5a424c26992d3063e0c7423c83430b4e362c8ef49438caa250a581c12525892c063a981ec95ff03d496c42a397ba1d4c5f18bf10cc6492c33586632496267c38a9093054619e42c19821307a46b47538bc90936462a35ac03d03da1ad4566c07d15671d3ca758655061a250ebd690930cd6154203ec74f0d061d1435d86c70d921b2c3a493dd0e2a198c88494432f5a424c96991fd055638c403e91d109a64d440e6811d02fe5aaa151c57b05451ad60f6803d03161ad2488d7cf076e498a35acc6b0d6a13dc38a86550cf21d4cbd6909325a609b4488866b064a036cb7292a109a6388497d807d089217ac1a185a70f1a319a488c753286631341e3894316d11ad61868c408cd7589caaf403d83da1ad4566874f29d64f745f685af17c61c444889297061a1aec37b83bf30122c042738aff0cd600f45818b7f178a08ac9fa931d168e354c5594aff8b5e2bfc5bd8bc30cda08ac9fa931d168a354c5584b0197ae2f345808b7d25fe50c201ed7e310aa21bc583803d17092b3635a8bf10d6a2f7435a8be330262f4a3fcc487090a2f0a35ac1ed0d6a1d3ca758be503161d3c9ee87f8957b558cb8647f99a5a313235ac1ed17aa25bca1f8b550df62f9456684e51d4a1d4ca19866f078e5e9c45888ad0ff21ad455e978d15ad2af61e397a7115a1fe43a997cf06722af2566c66f06721d4cbe783c72f4e22c445687f903161ad4566978d17f52f960c58c28957b2af4a6d8b8c96bf19543a9872c96ab25bca1f86fb17ca2d7c2728b691d4a2d525afc18b16bd2f965f9818b18521bec1e38be52f4d2fce0c58c4096ab062c5aa4be59c8e22b25efc5af24f12f5618681ec970f1bf45d64acd96be50cc566487d95965c345fc41ed83da21f45f74895a062066c744487d83da50aa428c6793042) (ReplayFast.packedGroup 6 0x2fcc2cb854a9cdb1b143224e6b8e3239acb184305860a5ee4a9846bda6d6149c35e96569cd756ac1534e698a96153438484569c933fe480282491ff5391e1bf81ce9c8713049834c2f985e390a714c2a9057a191270dc46f1ba537ae279833702390d067b990f530860d026c9d58112b20ea422690c49b174b4c92284d29b0743d486682570c423dcc8668eff228644f401a816b01f6010c5a84d75889a036417b827d182d354e25c96dd06323e1a6a8c3a71aea2562696c6bb0d82153268fc0ef1a0f1304a4a4b3d967a3a12479c38f2d8a08e47c788f3235d32f6014845698f712e46138f7095db0fccb5d8aec8467152c226844700a2075c11983eb182e1a1c13d831724dd31d6b7a8c1698cb3f1c8898f692232011411f8885022200d423795d10f225b1491e950f1baa5adc12393f1217531765b282970a5a068c11c91a51f1e46bc7f8810d08de23da62dc3b724360e849a38ca696c3444c7b491191dee00d40b5846f008603bca114b1396262d8262bcce704725b325ddcb5704724662212c6f917750836028969908ea101c6ea923d08621094304820c987f5b4411ccc3f29910836106823898ab40cc0cd8e8a98a33a740cd90508a7714fc29d4ba197423d0a61fcb570b0e5b2a5abcf3f16ad2f5601a80371e6d2e8625e84c11e2911b65ea8ba1234211b48be4c378092010c76a8f0d2b323c62619c4eb18ea4a7a618c199033638a2617c1990336386a5b6cb6d209211ac81c4b6d88de11a481d4b0b96163ba45b64bd588de2f525eeced3203929ee53d8d5117b92fce91e8bf3096a020c9af4c25848a090c013808101c1306e8318d1e982f325c65390130061304e94f814c981357442e980471f51300e0b7933696ff2dfc8154c019c923bb482a803300d12fee017802b08ae021c09a44f189e200c25fac5450d6d2fcea2b922f09692f9608282f52dcd2f7680f816902da3d125eac46908e2460a5e6c0692ec211ac8c04bbd88ca11ac8ba4ba188d611cc8c04b6788d644ba577c297029a0fac0e881d3029e034c06c9531194e09f45d08aeb17620f5ca798b6715dd2ec681381991edd2ebeb14950e974f5434bde4ba59fbe5d6c76384c1218d2e8e237846922612e8695d91db11312e5e6f59028972b3cc40ce8e38970f581c68b4b7f83363a0a5bec46f19352dd62738ce4843b09a410e4b6787ea5954b374b65af960a5a5aec12516250d1677f83451fa12d661bf891b0a992d5602480431de12d4e80f8f67033e39e25a8c46f0ba52d2602380431db52d1e2b1929c95d73d8c0cc9018829b4df409d947302990d06310848315d50a5e14b8b3706812d0e1c790252992062c5a447839eea067474344af820a1e0c2574b3d833a3dca59bc29b03d90a5e1a0874f052d2cb67b6819d1cfd2c8e7af96cd07e64b8a58fc1752a792c66a668f5a962f377c7bb4b1387062e9a56dc7812d152b4e1c18bac95971a94b8c4abd833639aa557c19d1f1521f61e8887d237a55aa429c0270c26020c05d45f59ea217d23fdc67904fe49f41ad82b12f311b6e87686a1a162448c7948d0f1fed12062408ada8c3b5754726460597ce2cb45db4345a19a343c84d4341852e0c3414b8aaf0ff64ef40f6860510be214c1a2861d06822d7c36d8b191846139c38786fb185e2d5c2d686a1173d0d0630e93bd16be1b6c55e858730260d0255ed68f0e1e2d4460a8c1709d216b43508b968c3b2c5c5634345a77a2b5c6208c2912e64e5c36186db2d0a53244858c4d2f4e22bc3f18b69024a18741a281ff176125ce56b8c4116d231843af8c0490a707b414b8605155e1fec9de885f034631ac42984950cc2247ca988973071e5b2c88691131dee118c25f90c690a72b2c5738c4910a62af2565cc3316b62fe4565875f18351fee14b86050af615e43fd8ad316262c66c098b1886832d741a08ba4963330fc2738ce517592c5ec098ad0962731046268b690c3a2ed2569c7fb18d6312462e8853afc6214c3f18b7528b22f023fdcc3b185230646118bf51a7a214c3f18b5728b22e7a30ed4590c3a1fea55ecc5716cd2abe3a98296954b02fcbf580c092e74f3c258848d243e020c900466ba02a066c7374079a5f619fc03c460583da0a5c3a9885f0c0a19ac0f089718caa19e4bd685510d2d19ae0f682970ea618140f6829710be1d4c32a8679061a5eb434b85a70cd65bdc136847f19792356734819b201d217e3a9944c8fdf39cca6890188d671684a398ae280f3519ca9880790b4d0a5e00d82970d5f07b4356c3e50c2f1d44b3a444fa6aa2ba46368c7b18262cf4224c48504eb19442d782750cda2af214cc3d12ad6490c988401b83da0a5c00d8299065e1714b7686a50892113c63e86ad2d0a2c8c57d8aa5161e2cac1e680a90b063a32227c5c52dda11241df83e118fa1ab45918afb161e2cac2c184e923ce217a224c6a50cf2122432b920d2cfe5084beb835b089e15dc22484312a3e5adc30b46ad8ce21abc3568c0f0d664ea2357c6af15b11ace634858318b51abe569981715851a9633c953122c64bea240c0a918110a6600d829703da120414c86ad2dda181435286af165221ac59046afaed651b4456988d15b91a9633c85b52c76194caa186110c1e4cbc30b96f71f6e39b214cc481052e07b414c860581b61fbc95084d3245a4e1a14ccb3b03da0a5c00d96ed0902)) (q (ReplayFast.packedGroup 6 0x4df409d807f2d9d176625294d68baf3b348ea8fc68683411c894421d9a5a5012106d3cb2e360912001c00316ca0a5c0d185d9043a0ef432c838f068216740ef81e10bae01340a8837f038e0724b0d96f50d862d1c185923118ae0ef415b820d22ee0e3c6ce88f31626447c88996fb16c1083605a820d18f5175e1a081e103be16741c785d9043a0ef413f86590e32000c5b282970a96175c31a82c319ce5b34b3d82390cf2434231ac2970bb2000c38c821d077a09fc1a0859d03be07842eb8deb0a96014432c82b70c6a19e4185844721a2586c66f81cb23a2134231ac21d077a0a5c00183410b3a34b42ec871904fe077c0f085d7280a152c1c786590a5a068c62e8c648baf34b42a595d5182604d427585211c3e18d43848025247a359c05d4341871e08741de86590bb2000c5b28297068201340a8837f232a5b4411c830b0b42586c97385d68683000c14b81cf03a20d04359c5a10ac61aca1a0c04b0cb21c64b41959d256e49a424492730cf2168492b8ebf0a2a5afa10ec5d900060a5c296838f0dea16740ef821d009a0dfc0e381c91aa2360a10ed5252e8a0a5c2a58d2d00a21af436586c90e12586c1d58245039618e4321827f2686134410e923d0a424df41a046f5852e41948cb837f1826073c36593af2a611af62a68d2d0dae326231ac37f09d6152c696805118261484384923d0cf251d417c865326b61a6a09ecd2d0a96040c09e8c1309d6148436286c70e1260848b1923c8bb30ee400190cd0bb2000c14b852d16ca433431a912922920e3c6569787047243d231ac1a30392072c1f58fd11dfe0b2c08880ed2c3a1dfc3ca82130b3a450a2ecc3b916ca0a5c2969065232e40b41bf80f71fa2233c3cc87df039e0744a9883eb051e0b2c17e933b06290a0e96793e52599021624d8d4680af1bf421240038b36021402b92d30d1e000c14b97c10506053c1bf93b715520ef41dc827f06160b0cb0d967b0baf07342694283800602146f3805705061d4c0e78b6503a2528c38c80d901b64b4c3478689052e14b40d1857f0b2e5eac94f84f709d60e3c2a58d2d2f161b1c23c844d09920bdc90b839f269e0a2428d969b043a00c45bf8613160a042c601824718122e8c5b34057810a000c2cd868f0d122d9414b85d71c5a0e3c02b45d786fe246c0e781d10a9611e49c2836d0a9a124e275814c86db1b14384935f08ae1914014802d05f65fa407040858b360212157c37f1236562c9d8854a810b000c14b82af0ea602142cb86792876036c1c790d11e220ef4554837f18260744365836c810b0abc001828316ca15fc1c7865f26860e3c2cb8003052e0dfc609851b0a3a07442a586cb0e1238645fd836d077a19641618f1b0112021422b802d02690db66f3934316ca0a5c29683ab07d62dfc17e8c03157a3002157c00316ca073c1bf8e2d071e47ec02bc2391115000e157872907720a5c5b282830a2e5a0c2cd81d307c20e740e7837f02a2165c1de82b7057a57b42bf936b00061a24b2b8e2900ae5eacbc591d080af4dac27586350926102c2a4400385060abc394857f09ee0a5c1dc8b65071e166c2cb9683039e0dfc53d81d307c237641de82b7057a14b48fd90d10bae19d41b6800322ee334423684dd00ae2d242e986f480af5324b658b571be62dca001c297055e1ca45b28283071e0ef415b82bd0afe175c1b6968323f613dc2cd8597039e0dfc29680030092010c7658b5507f23b92001c38f14f637642ec8bdd0d7a1bd45a8800300ad1bd680f81991ecd015e5a88057006e41ba35ed0bd1df2443c83980371db117661c78a7b04722d5c7c18203006a066482185d2855f166c14b82832d06073c1bf901102a2074c2cb87532bda2d942bf85d90d121a3c15797ab09a64bec4288c1b08f2020497882110c250abe27586350a9211e48bb86bd0a4e02ec05f86ef01021db430982af0dea114231ac6bb0d8a149c8e7965729ae485cb1183ea8bb30e3c8fd8aeb04723cf22e3cf311eae3ab46878f5a894f2c4c11c8c448507171c2bb859b0b2e0a0c1ad87530d122d941c784a706fe2aa44458e2d077a0ee493e8238894f0e3c1ad8753052e1a2432b8b65039e152c02584a7077a0ee4665927d17e61c24609865e894f0a5c2a58479071e379c24a8aa9182604ec9be8709005a00ac042815d08ae0bb430984bb28ae17445bf8abd1c923ff401b8eed2dae40a2141c5970b3615dc3a985c7094e12ac344865716ca0a5c141804d02a2176428b83bd1c5202d459745d9852e2d9432b868905060dfc026838f20222bac5898c4504725b9490686a524fa151c5774283839e074402580952a6203f41418e6b242e56748e985bb194d0a0e2a583eb294609ec14193851cd9171e2cd86350cae171c3a997f1268619ec33a8e7306fe48fc56f8aa88b8f49cc32b869b0cf654346ec8675095618d424a8b650b2e073c723846d2a2a35a466885c71e2229ec2ec8c370ed620d42708bdd161608e487146f5aa4a0faa31ac59b0cae3a34741837f24e62d941c786350cbf222c11c8e2c8c6b2d943a997f10c6618d42cb8e8306fe0a5c1c793430aee05440269273092a068c255950d174e11b40e98b97077a0adc1ce80b50cbe07e40188c970dea2fd25cbcba5172d3a0e32b8e831d1b19ec34d47838f0608e47084e838b360a5c98a8e738cae49cc14b81cf2a1a) (q (ReplayFast.packedGroup 6 0x68c1b0844725360fac4764361abaa13dc29682af08be0d8411c90f31ba63eea1b0d1452ba23f4a1a8c29706a2000c00a8bfb154a55945978aa91c5a2b8c445857f04721fec1de4351802a0ee414b800317f62a940e78bf5155223ec04a857f2ace563c90684471c95005600183610bde00541bf8e4c802b17bc00a83b9052e0d841de827f00064a3c28b865f03c2077c32c932f05860d4447985670d3e179c134808b00962eecb6648f38cb24cbcbd886210a965a644798b1322410d46aea8b5518260d442b186bb0e5117be00a83b9052e0d84001928f0cbe17bc1bf81c92c362d1c89096cb16262b6c92c8aed22e12b6e11c91b48bdf000c00a83bd057a2fcc9978003002a0ef4b3986750cf60a5c1dc869f2f164a3c29681a30db50d861b0865f002a0ee41de827f052e000c94785ef02a20dfc0e381c92dea1e569748b2d04724d1c6c545ef86c2197c2cc801507720ef413f8297000607840ef854b0bcf19642f3869e89bb4304128907686c3197c2cc8297002a0ee42f781c92c3648c402681510a2e1b541de96f516b207840e381df068a0af415b8003251e14b434f932f06c2129c33a8a17247a091c26e879516923db488e9117220e37e427e90ab16a1226627e8b508f2b08e48e445ef852e197c2cc854b002a0ef415e83b900064a3c29681a32ce61a7c5f9932f0cf617bc36dcf1f0db642ac11c8fcb0f2a3bea00ac003229a00541bf8003162e197c00a81c903c222642e383a891330a5c32f801500060724bec8dbf22a243e4313d12d0c4e08e49508b0a8d7b000c8a645c784fe4f921a2d5d5026a15dc012969c802b0d1400a865f052e000c35e81e103be068c2cf869f1176159c2b18cdf075251cc0e585c68d7b166445d82bb8a96014435e4015868a197c14b8003162e57542b1859f2baa158c2a581df026a00540858c130e1213dcab281e10a5a068c28d92fd0d3e11e466f967b142e0abc582824725420fac15d88991f7643cc878846f0f8522661f58b0b1d023f3489280f302c62e8c64d43458cbe07840ef829700062fcc44c82970cbe07840ef8003034643d42cf869f0ace337c1a2489997e616642a5869f11761ef4b3d8a1708f222643068cbc90b7418481244f182a2013494785a70ac64b9c11c84d30afe073404a84ab2dea13c232fcadb052e000c42d83b9077a2fec9478659265e3024600865e981330fc8ca4c0197e6074c1ce82b717e6074c1f0865902a2013413f85a70d66158c29e92e703f215fc25582711ad92b6e14b800310b60ee41de8bfb039e074414b8003251e196456d932f0cbd2fee5528ba497eb0a5c00185a30ac64efa5f9d5312d0618649bf950c8f2b044426094950efe1e541098885223a3db448d912095df4d2c8124adbb12e5a0a42dc00326c50d4636186cb0daa0d442a642bb95de0aec7e68375213116562ca8adb10b52f760018297174a319c27d857b1fce4ee25d2d56726f92e5e2608f228b8f171c7084b678d8613acbd792308a4f13ac696854b0a9a149c20386cb209d2d966188c7296c338bc72a4b59857a595c714840b00612d5636086cf0d921b4c275972096332ab455b8aa300ee2b82168c2d121ae423416d8eea954b158c2d34621afba19d445d862092b3575409a8565004a152c22380e091db32b489644a7894e08f245dc631263d1ef633c91f30d39171e58c85c7033a38e47078d0f1cc51ace34e869f0cea5e2a310c69f0cb21ef445d44a791da0912252cff3215e44848758d0f1e4d04f6234918480b32a949bd863480070e3c001405384b64242001c0030d660a5c0298b65027a0164026814f06fe071c0e48ce72d9a1d4c11c84d3088e11340ea92c712b22c2c83a4059827a000c359859d052e014c34a868d16ca152c028875303be129467396cd043a08e45899475088e01649638620894b34b42a581071826575436286cb279a1ca46ea947504ca157417c413d80061acc029869316ca04f40e487531126129435290f5047236d46db9326894b0c6ca3890f5161644a209ec2970006014c359813d0b3a041c5b2875303be224c2538db10949129e2a58051043a0c841918dd5088e129c87a44a58d2636bc993413d8b3a041c349868d06fe304caea8d2d0d8a1b1c09e93cd2dce129499946b3852e014c359805300062d94597837f232a465cb688fe7056259fc11c40538b36014a4b3d3f30d7b551435e405380a6000c349868d16ca0a5c4b38aa91c5a4edc642888b0a2e0ef41dc8e310636165c5aa804d02a2053c963844b16b2074cb0d830b24452d66155839d23fa474411c4b55839e152c150922292cf000c5b28297165e01340a7896703a623eca9896830646111c906496780a6000c349868d0ea62d5438c8967112640425aac0030d262d941f583b90636404457586a5264e08e46db4967820a259a597d1df03a22cbc0e7449389262d62029c29716ca000c1bf91df03a2073c59781010096246c2a586930d2a1a3429681a326120fac60986c70e12488c17b91fd09760364226839f051209fc9f980312dee517c123810b16fe4df460184f70a3611b45828c092ba2014c7e794a51f352cbe47d95312d061fec1f54b0b87ae5b2a577c2bb06e60dc47d448fb91f6543255ec039006e41fa4b3c4af2dcd1f7e3ca821280071d4c001472989d6259c29097b50a951bd627585288c6b) (ReplayFast.packedGroup 6 0x5cd4923492187f2363a153c00303c50a36153828c9223008c0388136895f04142579820920f1954ab748fb8116112c12048f79bba520c1b448f3a90e31fa476c0751a1923ae8f68d24847b35a4801823c91bf19dc26d43158b8a04c472293cc801b003418a48998776421419796851aed224ea0e8c66905f40dc0cd8e8e8ff71714c08479597820f045f84783a8c2483a345c68b305117262e4869e8e7f11bc5de472b8336399a0fac63103e914965f585248dbb2abc74e46db86aa3fd235ec6890d1e595a353c6cb1e81197e001838f0c4e344c0cd8c8e86e3197c1b983711c6a066c7cb465f8bde0dd4732819b2011189e9b48a328bdf3e740cd8e3a8bcf290c37e8a988b8f39840cd90068a8f118c21f93db09bd145e32c86772b465b9a278c18b14a9137681b81991ef9136e34f95030d3907d60fa84a6898f1a7434f84c58cea184a252c47108de375a248c8df0dba23aa243c29714a90db680f819b1cf10baebeb848925220baa1a8cd8914c10d1648384a485ff348c0cd8c9c85eb486422b429783162a1211cc24f0a9d000e1c780028467159c2a540cfaf5a1954849956725a609b406781e1110e285cc0740cfaf5a1954849826d2ace169c2b38cf119fe15040e7407997520f2458e40158cf64a6ca80400380f20a5c001801504665754067823927060bd45968e4d0b324b4c17f9215068a071c06c80db0a962c2c2268c74868b000c03c8015019e0a5c119823905ea57545968b131c9a166417f87c525a6134c8f981d7068a1cac58b43458a8e1c542a28c5b0e5d0bfe0018015019e01e414b823304720bd4aea8e4d0b3207840e481cb1a5a47cc39783b707c225c217ad6a928ce00a49cb857b0cc224fc374982a84730a5c001801500f208ccaea82392aca0d4211cc079052e000c00a80cf28ce2444947836c846715e41b0414d8a8a134a03cc297000600540678233029a0bd46338aef19b213ec11c857b00f10bd614b8003002a2e94119cbfb2755053600a8003052e1c1c947814d068a319a067c015000608cc96080cf05ea0784331924b2baa0a5cbec899f0e2a0bfc8908487282a54dc72684910175121e585917085ff56040ef866324964b04bec899f0e2a14b42bd859905fe071c00384d3088e5a641a193a3048e121c7b68efb220e445c88e803502d603bc44c448796262c2c7be916b09fa456217fd58103ae35d42a540cf80060a5c11997d9090e0bd40f08003002a198c92595d5052e08ccbec835106da02ec04682ff038e001c96081a30b32131c16584c522463db477d9117223a00d40b584c1019e03bc23790f90efe0adc15884dd0ed51316a6496cb162608e45ab84e7031613146728b3e898f131c89190ff1df6445c1eb84c11875131e11c8b0b22e50db62bd848685ff000c00a866324960bd4aea829704665f641a881d72d06498c2bd8abb238d0bd600180150cc6492c119970f03a6319c27d857b2d0508ce001801505ea51340e581c9133e198c38a829703be492c0f0937d05fe4e0c1f589210d0e5b9c72685990a9608cc969844701150bfe00182972aca0bfa181c03500723e0217fc0150cc6000c92582f503be4df40f082970396072429681a306a2121ca2683eb133e198c38a857b17ca5b9c17f86da85eb0054001944d00060a5c17a93832946391c57780150cc6000c925830285eb000c14b956505e90c0e00a800317ba41b47a683f916ba2d0a17ac0150cc6000c925899f052e0fac17a823915de0dfca39937d1c8e05342a5808706060db217ac0150cc6000c925899f0e2a0a5c9a982f5174a4544b5292f6898b448c5ae8f94868b0edc02c93b8864340940cd8e7e85770f8414292cc855f1a7c34e84790cea115a00ac29700060aec94782af06fe054400a8321038e0724b0d96f5068a224c1d0879486a32cb411c92e8868b0aec15783210392071c00a8107052e000c947837f1b260ea42e387828643005419083bd0562000c157837f18cd0c8600182af06fe0f0c15d914d15de0a5c2788cd88577000c14b82af05760724bec83b906fe36fc87c9151162e189c8a642bb80060abc1bf83b927710abe00a8003052e0d440ef810705760ef419082b3055e424c9698a17110e152a157c01505760ef41598321052e0d4444982af020e000cab297b1068a121e56d9120868b077c2cc854b1baa285c9c3989885771af4157801506a20a5c00185990a96014415d8447068609b4bf2963b05f230cc2bf42bb852e0abcbd8857f052e0abcbd883510b32152c00a80030a5a068c15d845f08ea451c7bb8fd5226e13f43e142bb8cae16642a580511a5a077cab2834306464a6c13682652556176c9c386392a1e0aec25a83eb1a350abe00a8351020e077c0ec82970006559429681a3023e304caea81350d961bdc27b85630046042c2a5843706c2146c1a282af07720ef496390872d0a0a3c159845f08f2111c4ac83bf0d2e199c24384c5098e574488891011dea39e424d84c12985131e7e18fbf1c6e3ae426084da898b446c47b8fc8890f5b2ca64823916ae121c39f86b9116222b4353882f0eba1e8c26284c70342024ca25849d0e3e2dca1b0c5630b3d0abe1a881df026a008c14b95d50ac6304c3848015020e000c1b0896705760224136863121260aba1b0c3512baa0a5c2b1854b03be04d4085802318261c240019565002a)))) (q (q (ReplayFast.packedGroup 6 0x1534151869704da285c3f989f0803318cc3638745014a267ca33863d0daa00640ba80d70bca442c66787c5075a272c4e083c711dd035e0ba94670c7a1b542f2910b199e071c1d68c8b02a207b200cc6330d8e18ac35f872f133e519c36986d50d9a323407f85e5309a006434b83b704da222419240c9800a027e3a985a680331b544798368800b001406480d7023a006431d863d013e06460e3941c81af00142cd80c9023a05ec36986c70a9a18cc3a2863b0c7a1b542f2910b0036035c9508e2103960eb45f2411d977a032606480050b3636fa06bc6330d8e1d145a140c9800a040c2cd863d023a032406b817503c60724842411d8206166c0bd8bc10aee1fc406bc2b10bc9032636986c70a9a18cc3a280a5167e04b436a85b70b7204742b08e2108ba1fcc06485bf0d22330c6558ca90036043427e94ca81934dac09684112b523052002c0c901ae0b5414e8191058e57f427b8019025a18ec31e8b87013e080434a988f1182350c6d38c9316aa0012100c37f0c661b542da862b0b760804494836484032e1caf598a504010b1e16395eb003218ec31e86d50756027c3a8933506f6566c90e83ee85ab035c0648aa516b90a760648dbe8447579c1b24191977a035e06480d7032257f400c817306fe15dc04a82232bce15ca111c019012a3884b0081130d8e1b4c31e862b0b6e16e4af582c10182020c22b85492f1d06462d380d701922cfc09680390d8e1b4c31e86d50d9a16d431585b70b761afc2ab8aa50a9a0644111869528f257a41b295e112b22eec3ac86a90f2215dc9be813b010e042c9b787f317562bb4b2d8d012ec23422111c0c901ae064431e862b163a0b020c8c6d30d8e153436a863d075616dc2dc953105aa38840e7845d0fe625f40beca790316293a06bc0c90daa16d42dd80d7202205f40c8869528f20dacb0a8cd70b82268a0c8d6010c6618ac5f5417d8daa40442da85bb0bca51e41b58389188611e456f95c30539035e06486c70da61b542db85b9202204742b082d50a9a38840e7845d174503262d3817d044606440648b0b2bfa13dc00c86c70c6618ec31e86d5013e0d6c34a88c117760bfca0e81a3039a035c3a583ad210a029414783d71a32564c64a42ff825a0bfc6f6800519390d6e31e862b003218ec04f86d51b8e3d520c8c5a7044605f4552855706b62cfc09680390afe13dc1c3869517ba1f544ac8bbb00d61dac0c8883b0f62197c3428767034607746908c891197126c27047678aae04b401c863d13021d9c25d93071d6e34823b3d2c921160c6c8424685954a155c096803900d6213417f8aef0ba6432cc2a465f9916307c0e781310cbe26021c3cb3f0c6618ac468869b0da61b1c2a68aa50aae04b401c85b70b7232e4b5e8adb2b721fcc3ac85d30f22348c4678d0084472ef40bec5a70ece05f47f38abb0aee57f4469417d82fa2c2c1118adb0d0a57f400c8577012a38844658b3f0c6618aca0e81a30d361b4c363812d00720e1c9c287512bca152452e858d087234a2342c22302fa2b6c46586a90aee1b4c363854d154a2b6c319862b11a6238434294b52a1a074400d869b05fa2d1a470c4950da61b1c2a68aa50c661b5436685b70b721afc25d93952d7a4dbc04495b512cd234e36986c70a9a16dc2dc893a8d531b4c363854d154a2cfc09680390b6e16e4b4186a91c42073c60f84f708ba56e43f985d314ce16fc66147678b4e1b543b3984d05620ef447b8a708ecf4dac2d38bf317ea15fc24a86d5165e2cfc319863d0c5616dc89983ad077e1a6c3a885fb127e029414782b715b62e949b881cd2c1212ec9ca82cb086e220c3b3895111c20624469476795b6232c09680390ece4c1ca7a8f12974b1b4c36388cb165e2cfc09680391c420e1c9c295e50a9201ac5d2883b0b1a138468e4bf594e2169a5f9c5a70c6618ac5388bebaa961a6a3b3c12d00721d9c96c87871a420dbc66e4a718daa1b4c363936b0b6e16e408e854d0ac224ee0e78c1f1c4211743f9897d14e224ec1ab4be586b6274465688ee97bb09aca4b48d186aa23425dec35b17792f360438c7e978318cc3158fe70d3905f61aa948502f92ef69b5857e8b8304b469c85c11b752eee5dd825b049e35225ddcd95049a35721bdc37b1a2d231e09685b5118d088e2da85bb056e0d7c1114ba5ab7e34a244bc10b02ad0a760968d2f1bea35146748d9904a6225c14e4b438b1a381a56fcb43118233ba100c12d007236ac5aa8c931a7235946a6846b0526011c10048d18c7a18ac9898ade9197109c69080fb1a21231e46888cb082e231a5d1c7f312f92d7668b8cf5034a04b42088d17310a02c46494b559a2e05bc6d54b49b1161fc256dcadb1a66094469a4aa599f62a925a3c6d30c762cfc09680390d8e18cc2db85b90aae15344ac96bd256213343cb858d15d92c2e5858ccd1a452d0e0248043197d2cfe096846908d637b2597d60f2bf52c76af59600962f14cc1664b0b82e205bc6894aef9a52066c651493b8b7216dc710845d0d2224ec5338c1d0b1634a2576cd051a512b6e6998d60955f0f4c523493b83b6299a354c93b0d511a462df8691198d259e6a1895912cd297605286d30d8e152400d965f183e1fcc53f8a6714f249dc52e4aa59a46059467549678aae04b4208931b00724b646f6948917992566023804519d924fe36a85b50b76) (q (ReplayFast.packedGroup 6 0x2a5c03a81fd070e4d542bf84eb14c22a143269447090a49dc451889b14d646ecab98a910b5e19a437c92810856218c1df8a5504e60db41d6438783fa2a621b6c32f092507f648e80750afe17640fe8bc52672511ca078c0b27f22d3a0fec3d309d6226c8dd818927be4a04614957318c501d603a857e82ab5a0c05f80c1183e009403f815482fb2a5c53a9455145501d60fe8f2d00ea07f425485e506da2a642f8817d0b0629444848a3086db00142f286790976196413f812d242e586c052848f153217c41c3831b071e189c86885571bce0db446a888b000a189c1c78e770a3a1434b2f8e4f0e1617ac30385ed1c1612442e38c030e7e092c983438789020e1c513864b2dfd1796b768a99090205f2267c65904f60c6c7ae933489530e2c48e42ff98be161463641fd80ea169c0fe842705fe2a642f285e909510bfe17f86591c5a18ccb2f867b0c79109eb768427153217bc254c5ff099d109e17f96ed0e3238b4213965f1f420e74254895e83fb01d42d381fd0c7518f61f78fa08c77001431d8a99070e17942f483b90bfe5d6c213873b07ea2144a4290f68bd34fe42f4463b8cf2196417f8633800a38b4213965f0772307c7d0835f291a0fbc17d82c283fb001433c84bb0cb21c64096827f242e5bb41d683ab091e0efc0fe84a91c5a5a0c7f391fb0aae0fc2254c005077e147428686d90dee1cec4569271095217fc5318a7f26ee2a1a2ffc8ad0eba1d945a244a9877e1cec456875d095217660c48c68895306245a241fd9532176435a8721114e1d8ca5881db16da414c81f904d080205c401c818901f6095c4ab930680eb169c27b81fd077601d479683bb0d4a2aa45bf965f08ba17fc0be85830a6228542548a5e8bff5c4452c4075800a451489f975b226a109c6db80f90072066405f80c12dbe1a947ba80290d7a020c867965f229e11547e9825900ea44e20fec5ff03f918ae2c887788bff16444af45f194fe160c5434591871629f4240c58315090e2e2c58591189907f62d3838b12be1204456875d178a07f4b4180bf0182009403f8155183e17be536866f09a907f64af8481115a1d745e287a31c5a047c28e850d03fa19bc26a8189180e2b640ed946a89031204b4180bf01820094145807f2eae05541df8c1f070e1cea240c0051c5a109c28e850d077a07f4495866f0dee1cda1c5c5a709761a94716851d0a1a07f60028e2d2cbe026c21383bd06be24ac2ee8b050dee0e2c0fe8189180e2b640ed93c083fb286c5468a630152394c72f8e9f1d3207f4a52438b9c5a597c5e2889b2376120439b873b0ce20efcbab838b050a28aa240ca990312076c2408e528bd3178454245e5950e062c52b45e1951629842f88a7c8bb3062463643db947e0f6c51445c18b0627c22dfc18b17a516ee5cd95731765124e36186cb09264d222dcc17116a116de0c48d0a8b6b26cc2c189b08ae715cc4fa858513f915ce2c5859113d515864fd89d3302e27ca2abc6872d063f9c26985e90611151e1e38a508a1f162c62744d5950e29fcc0b8a62899f29f49338a6a895302a471c44a7878e26a21c4c3ed0711128e89284c11df911760d58fd8884f5d6c0cd8e86840308047d0438b9f423eac0d281b30bdd0e26554968303510e1e37d8a7c83530e1c0df8387035206ec7684387870e06ac7644387835240d21bdc3d706ae01e21b5d1eb078e25da1adc3f121090bfeb4182ff183d0c2e1ab8a7685ff0564b91815a803311a400c42d595a62d8a163cc53094d0836629820c853b5f2c55942998ce20a6210bc2172d310a469698d8c81af128c06b41f585ce07d2100c1ab1f550506074838a825b1964185411d8132176206bc50f095103363818140814b1c64351407588ca27ba027c6e312a5006624d80f52d2e4bb42704005800a04b420880a51c06006451180748033013c2ce801880eb04b40028075193e035c06680050d9a387c02795d5025a10442da8daf06be612460540d7800a37dc3668e1f025a338427e8bfd019b126c6f740a5800a04b420880cd14460292066c04f0b3a11fc63f40a5800a04b46fb846b00ea327c6f7849b01ea138441a8005025a37dc23586cd1c3e013c01c80a52a4657540898d03248236bcc4d835f1b1e094c69f40a5800a37dc0968ce109fa1b340028e1f17f901d60029683198a010c6fb804f0d9a387c8bd8ce102d604b427e946708d600e46d78fe7056e35c42ff8d3f04a24b82027c005025a1044511804f0b6e16e46928def084e01d42d28dff014a11dc14884571a0612ec7108161035e03340ee968311d503360968469084e03263d9881f09bd02960028dff1c0604b46f784690c6618ac6f28405097a1d4434d84df0a8e029441a88310bc2202c3bd8d5910ea61e44608591059603346624075800a16d42db989308fe35c4b2e8920809f00142d040199c0a001600c8599003200142cd8b4b11da0144027804d0b6e01d200cc00500de008400c8579133e15ec4889201190a231a03ac7f31291006600280510da61b1cc19804d0032165c3f9894e803318cc002804b0c76014426a86d30d8e60cc038802300ea1d142d3856f296e15dc66495ed0b7e133c00d88c8800b00142cb86330c560064c498696803318cc3159500800b1b1c31986d30c561afc00285790af603242cd872f0e8a17940838bcd221600649be95fd0762) (ReplayFast.packedGroup 6 0x2f8a01dc36d071201d42bb817d115a1d74458886f2506169c0c4920d086e00ec24380032dca102437c86690bc617ec939831126720dec1ed883707bd10260c58bec87bf12045dc43db90f22c620bec189250600ec212845080770014906844724d219e432b848925061c6402b982724fa19140be96870d4a0a24145803b0006484465780310b8a32cc097935b0ab6022a1c4c0750aee621c2d3436d80ea15dc00d85a7310e0db46348189152d0db61b6818914fa5c4c53a436d950a1bfca348c4c86b7062451a40758b8e01d42bf407b87a2266203ac07b00ea28242ea8a0680eb01d4285807b06b62824994850d13a627ec4f985610b0613a4c09867126ea277c4ce87612e8222cc39e435b94120db450342958dfa26da075c6310c721a5a03dc5c700f502ce0e18f9880f715fc03d80750a1603ac243829501650bfe0c58bee852b055414a82e3976a243c5f142958036062c5c28bc91be619343918bd3113655cc8dd842482ab124c63540eb80ea146c27b807b01d6055410dd6ed0005055654b96ed0822055445188a1114e20a43f5876302ee14b454c838f14f6189c53088e711c628cc5428a430c9a30b4a2883cd2642028407a83fd04962d445a9417782ee2a620d4c67b2f8d05de5308a33150a0b8c53e4155a88e2982075c0750a3601ec07583bd00060e3c3138aea81d7001403a850b0a3601ec49586f701d6006c3fb84112e8605540bb81a9166a497457288b1181e1f4441486512e1a361c59541a987a22b220bbcbc51146226c41491bb02ee06a4485864f1b0e5dac1e68af083535dac1e68a9c82ef226c8dd88a3105255ac940925d164e2a8458686151b0d05562278bc511461f4457e40eb800a24ac0aa87f70dee104407581a901d62f14451889b105246ec10d83bf2eae0a140bb83db287a0f7a10dd281152106a65438a63143629145498485015219441e684a124924a020bbd76b14190556002892b0dee1c6420880eb0b2238b435280bf01825b7c9e780290516020c040807f085e5d5c329951f077e0e548e7873b1202199c456890328321352075ca6515362a2428e8a1d0c9a03aa0a6cbc5113646ecbb58a2a825b5c2c2194109947a160c51f40eb81524994a2840df87860ebc1c7862710b501ee2bf81a300ea146c03d80df01d60c6c33d90d102125a0c1f681a88213001423e80eb063609ec32c81a315520b0c1dc821b2cc60fb40d8962281d7068c1f7895d0bc9037e0d183bb071101ee00280750a32142c28d871900f6196413f80df01d619ec18d962321a2102408e957f058503ae13f85a7034603ac1f881a9075a4b248bb923081d7068c796842681bf0014b76827f0cb21c640d18679025a4a2436c961b091e0fc418d90d12646547cabf870b05860d6cb41814c80f7001438c85a703460bfc33d807b02aa5ec406f80bf0182473c01480830bd1037e002852d050a5d5c38c84f71552389c5b283bd073a11bc3fb854501d6222417e8e1d1bce30bc023824b021251fc06f93b282132d9453d817681d72d94713846f0cf603ac0848695063a47f45b09483185e3b7453d824f02ef0a542e9410982120c248ff8369290e05dc55f407b800a0a14bab867b0e321a947168aa9077a0e74254835b0a8a134c26680d5111218bc2479323250a10a4178861100f60da21adc005183e152c17c865305ed0bfe0d182ff07e206a49f4975682ab068c0aa862b1c590bfe0028719034619e43528e2d15520ef419782ff07e20d6c29386430a8a133217fc1a305fe164428e8c6b114616142ec45e98ca610ba2ecc7d115a9143e09d937d005a176217fc50f05fd17960d4968319f91766043842c80eb01d42e3c7510b4d155e5348a3b144a50945084387800a19dc38b84af3042020c04088de80eb01d4503838700ea171c2ab45d5938a243c4db45c78afe13ac1b6c9d106da26dcab983cd140631e494045c1939a162c4bc455780ea28221c3c0750aae282c4e989fb13e613a42428583070d155e03a850d941214342e089f88a1b27444fc925f0c4a26da1c3c5750ec222cc31289b886db27444fc927713b90bb64138a0281a350d4a238bfc80eb0db403a80b3a8562fba03ac075003615fc2758003293e17149a4813306da034417686750e12112c2ea85490166006c27595730006527c2e29349026603442288bc5113646ec487956d0cde16fc5e842ed80060e1c9fc82ed07ae1144240c90f17da31bc5f44387978a226c8dd8387084a14346f9818b090114365d98aab26062e02240cbed16f64a041df81d488a32ed40c58b84884b243c5c84387978a226c8dd83d725022fb41c3890f0849034600d8c7d000612049fc851d0a1a19d4384844b0a9202ce19190d10c1a1db4045867d08a2034405981088a1b0bb4286451da88e3042176c67b0636133c13d90d12d060c24131885305d9143644d91e90c0a124e0c58bf089032f14573889b23d212048f78bb689034c945f8436d800a01d4001801b0afe13ac49587f70dee5bb41b68c7d2e862cd424988b109021f645618c0d161e2c945c94493aed655b457d448191621f44572970d16710db60028003003613ac49586f70fee2f1444d91bb06da5dac2409743079a2be2240cbc5113646ec00192812e860e1e5e2889b23765dac599436d80062f1445187d12e862bf20feca910cd255b4521407583fa))) (q (ReplayFast.packedGroup 6 0x37843b34773a1d61664873874ba1da04440dc874b21c91d9e6838eea8e9711bc5c1440b8052102c7a54745ad060deca98473da8061cf239fc1ab21d91cf629e80748e6f040c905812d00060d54869412d8302040c7b0810f21d643b42cc81e321ca439c0d1800302d611bc19c812d0256374c3c28fb90ef6071c77590ab1a0d04b627b97fd2d6a12ac014812d018109be1378a168e4b1c9477c9115097e443a392c7251de212f477947258982396a0a6c14d1f891c2e3a2862a8dff5f5448344518caa1142378c67b25361a72376c3f107b20c22371c657091219e49bf842b056a563a01dc03b0b51080e78b81b51fc5007e00f8f8309fa080a36cc4310052563a36ac86d17cd1b4e001859b0b32152c0f68b3728b6006a343cb3705451a06343868124790f7e1ef87728b47027c2d1455784be155a366c78311091b1e450883f114620a498784e70c9a1b7c20b942725ea141461694510a02095423896e08d7f158c624406da6ae1f9403642a38546006a1eec81f0f410df6370872107ba1bf4450889b114e1fac8dd876306fa50e40d791e28c2b0e0c37092d507fa18549f688068ca3027c2d040e5a7d2194407245f3861a55542bd97dd0dd2247cb6e869f0cea5afc23e80290c26020490044d5861a195438a955524c615ecbee86e909aa247a2f3c34f06fd178665690748ba700b437845579ad224da26ec44f07d50e1e9948d4f13e90a8e00185f305450db60bd81750439035e24480d70cf2195c38b87510ba64cba140c2812601069e0d38f2503563b3a0d3c1a7037a415a0d6c1ad1e9206f475441ad8356069c7584177839e07441f380e0829b14cc298910e825f161c8b940df90da27242db8be681af19e4268409d813e027406f86770e2e3ffc9ee86bd000a1dbc35d9297029a1c6c2bf865711f250dc363836d1ea211fc309817f22f21c6c2bf87171ffe538cb13812f255e4fcc19280d72dda4fdc31382ab0fdd04be716812f1509053633b8fff27ba1af494b940b0e3615fc32b836d0359037e35f89810e361afc04f809d1ffe589c2bf80df02fe51cca5b856f0d8e009408a92d70fe202e4156868a81bf137438c88f90c56336204ec6cd013e15ac28885770d7e05349ee92af070e02747738f511ade25ec52d80df0aad053635f86cd013e15dc2f083f1153205349f38176829b179c0a645e18ad615dc2b680150ca6178454c409da7ba0274040810111bd1afe35f809e8d9b027c38d856b0a2215b436984dd27ba4a5c1f4983725361b3400a44dd87da260452384dc8da7502c1008c1f07da0f641f482f327ba4b7ca8086cd8d3e0eecad093628d8f494c2b7952708fe4aaa35fd40b1f45178654285e10b0629f204ec0e301ba00a404e8f0e8d7b4b5c46f46b58dbe5e14a0f46a993920f044dd46a384aa41ea348c6791ce91a2e2e296408b0319641704223adee612c11144f38ca64d6c34b412f825e1602148cc830dda00c211dc4f304760a42342d16922ae13f47bd4667878e49d2097c5850b1204ba32fc32b1229194604e82988c9713a435c45178cee145cbba46458e9e4aba04fc09f007513c60c484f08c7b06240c58a4c8c772b5ca198b688c672674312ca03136e27144ee954f13e1186e5cf8c3504562c52302c3b9099e0eea2c0ca6b0b0229f22ffc3cd148517e62c584af8b0e29b2002c005095d17c6002868a85d700141754517800a145a2f7c00516b114ee002853a8bdb001458f45eb800a21422f4c005274912b600284ac8bcb00149b640bd800a02f22f1c005264d0ad600282b48bb300149444509800a14222e9c00526650a36002828c8b8f00149594591800a48aa2b0c0051e75151600296e68a4f00148e742b9800a0ae228ec0051abd0a8600282a0853f001414f4519800a256a286c0050bf1142e002878c89ab0014b524493800a29ba240c0051969114600292a2889f0014b114437800a359a219c005125510ae002965688530014b234427800a599a17bc00505ed04e60028138884b00142a24409800a50221efc0052a750f6e002953887130014aa0437b800a539a1b6c00529190c060028f3885ff001491b42e5800a22aa170c005242d0a66002864480eb001436c403b807627e42e3803b140e00ec03a838905320b94170836d13ba19bc17f42e182fa5c4c8b1920d018610dc4f8928313025b9417086f914050b8636f82e117da0c044cd42e18cd226741e8976b0e3a220c458861b0bf61f641709272860319c418042ffa7c21c9437e84a685cb01d401d838905320b9417f836d8b0e277217fc29527c10b9600286572e261c6436f84890cf2458c6b3895b24c2030c139899d0ce20bfc94183d100ae5dacb7788b113221f64172822b13090bfe3389329131a0f44b7742998aee279a0bec18d138900ee2e3803a825f06345e7403b807631a401d838906da01d42bb818905fe04bc6238c3916ea2efa097c0050e324a0c244920d0cf249a46b3805724fa0a2414596870d4a00c4beb817d000648440a88c17025e37549ad855a82fb001433c927d0912195c4ad8a93145a286c522822b053100ee03a838902fa15dc37f803b18e105f603a8389007615dc0be8df30b7d05f60c4817d1be63064a1a889b23762e7c9458ccb162905f66f98a6a80770e241b680750aee4a0c244803b000a1f246318c4128aa19a4594842b304e) (q (ReplayFast.packedGroup 6 0x2502039c073088623a201ec03d11b65f2c028804b09a61d4494b8023009a307c474403d91b65f2c028804b09a61d4494b83e700470f9401e402192da0084011893311b601bc03881e30886062c46e44438096013460f402391b6000c2e2802316bd01ce026804b039d008e025804d039e236c028804d0da5008646d80210fd2000a010c021076217144838442804301cc038802311b604d403781e300424ed490093fa872f11bc983407387b201bc010875309aa02ec0398071072e008c46d813500de078c025804d1116307c31345939fda06d47904401a13e0dd487c415982c605621f3c07100de078a1cdc8931f450cb6a7694050a46152437782f885bb2e848cc429d8b26162463642638e9e4f7206ad6f1034a396203ec7090cfe49fca1d973b04c611fc2b4808b0ede134c266966101aa03fc080862f2a02538c1f88ff480ef53ac03b86ad01ae1d2c03e899d13a2281c4e2864d285e473203ed3830d5d01de03b874d270601f2113c6070bed035ebe580d70ea24f74a1040778ea201da061c3830e6d01de03b93dd0e9101de14e80c30d5a0cb43a582270ea24f748db8b19258649344538879167201dc63b42278e96030c1e0832d07ce5a7c0ec88b715822b942009293288d030e1cd870d0d5a0cb43a58ab717922f8c32784850cda58f490983bf160e2f1490188a317da1f6493f8453044e0b7406184d28cdb1ab435789c487371ab45e58ab90ea21d2c35693dd29d62fb4584866d2852271a196c6170d5a1d2c1df83e70ed21de455b832d236e1dcc1cd477986261da41f386ad0e962c1c9928773a49a229c5e2476987ce0a743b4831316711da614e8ae48ecf1d443b34749a2c6122434187172fca1d249bf938304da51dc15a94208e27139c3894767a70625523a5c76f0e0e1abc4db473f8b8a32bc03a427d8cca09f414c473796d22694001818914651c0e00189a48cbf126c57f45958a9634b427597b7279914e628d84ab22f514d633a85018ea6135227fd0250356448a25bc48d016a12da27cc6eb16bd12761e98b88892f2154458888e88933f4c0d2902e88870ec4a3741ad983e50740d643df87be150ca05435d8e221122055c1130156055a118c6bb26590526ae78148830b11bca884159849a0dd464d414188de05c43b4413999a625fc4fe858913c104b61ac9590825354d4a4a4127869e01d2058c003133902b6485974c8157150c29e8138802743ac0098fb90156439c2cc961120da02c405590e70b32405c0098fb92c223d840b390e501f21cfc87681dd0f5a1ecc40c881f015a158c2b3854121be12f43fa88752cca215c86d40ad816202ac8738599202e1cfc056897c816302ac87380131f7205e42968159015b02ac873859921ca004c7dc96111ec202b4775906d202e03e439f816703ba1ecc40f90ed0162025407e812709761634a75950c8163004c7dc80ab21ce166487296111ec241b480b80f90e7e043c91c84f702ce07743d792eb02f239c46f480b108f612544a3842c824f5a0cb5a84952ce2436a056d017015a43b2065c1ed003648d400140ad82ce066409340ab80263ee40268555013e43b4055852d0a5e437caca80131f72439423790ed02ea15546bf8f61006a05ac08780ad1ce2040c21480071dd642ac26081bd292a431c3bf84950f121dac0608247025a3754bfe8128815b00d40098fb921da43940ba90c3033a02b40d181e1038e001c77584c1292a5a343bf90db0ed6091c6ea40ad802651947dc40ab815a004c7dc804d0aaa027c0658e710282507405581c71dd5050673890e508de43b40098fb902ea15547b0816b021e532c27b84ff2ffa13e40a08eeb01fe071c0f14141821e024426081bd297a0504b458595092a125c24e877f0efa5a6440587890f3e437cb95818f0cbe110a065c0131f7201342aa809f21ca11bc8768d7f08523bac85584c1012606f450280ca815b004c7dc804d0aaa027c872846f21da35fc05681030852001c77590ab0982024c0de90c7019612543bf969d01822124012812d2a4613dc39b855902e24302096cf61025a00d40b590c121a60adc4d7876a815b004c7dc804d0aaa027c05681c7283a25d2056ce711dd625d4055c0131f7243b487284c108de5074afe81a30a36436c24d90c6802743940c290e708de02b477580ab0ee6405c39f90eb013e014448890df09ee14cc00995d0830b02b477580ab0ee6405c875851102fe43b426094a90a5a14dcad290de815b02ac3b9901701f21cfc8758d7f009602b4a9883db2d0603f404f891b095605fcb7690db21da06140f6835d11ae091c45c90de830b1dcc87580ad01565a0c25590db0072012c04f891b0b8a35fca5b82ff021605fc07e901702c21cfc29685670a7e0514b3590df0f2e091c42540ad8ee639c49a680ab0ee6405c07c81610e7e43ac0ee87af25d60244b4b80ad21b6125428d969921be235c87640ab8ee6405c07c90eb02c21cfc6be8d791ec204340c28e711eca077491c87ad0f5e1ecc3bd879125d61e1c40f95bd2bee003c272870306521b9c3b8887f107a02ac775804b013e15542808469119502ae11889392d16023c24b849d257a02aa0c2cf61021a1dcc80b80f90e7e35f46bc874b21ce43b42e78e0d03321eb4af188d72c5e48e43bd85350a72437c19486e708ee1dc441e850106ba091c1c290c1030a) (ReplayFast.packedGroup 6 0x369407d80550b6616c40ae92390f5a13dc3aa8049081a368a102c1a31b4a005c6b185b30b6216bc0e481c71b3636cc65b892305ae010c0498da310c24b9c3be810b02261d5c01a8cd48253368466a4067996e07341fb8d9a80a7155402f401780a6005c02fc09f1b59005e0298d150bfa36046d280550b6616c40bc847b00be36e41368fb7011632dc0828043192200cc047806702ae56540858cd51552005c27b856e80cf16c429685411b66368c6f8953310e9017e0bc80f900aa16cc2d8825b08e2017c69b8265009a33c40828cb71922010c0199511011e019c44b875480bf096c01b80672b2a335410294c111e9014e2fe8d810b5e16b41178da908f6110c03881291b72014c1328d4b1a6e017ca0595950392071c66a8d9b196e0cec16d94d480bf00dc2d785ad00be019c1a98820845f041c0ba85fd1b02369402a85b30b5e11bc2338dfd009a352c123826d04ca011c6dc8d37082a00dc439887710ba01ac3e088a901de08bc6488cb7059602540e380dc88cf16c423e84751b72368c20a887310324bbc6d9416f88d605ba102c5b30b5a0cec102444184da022a20ac5af0b5a096c239860082df16c42d684fd0839057607c81dc8253097c03840678a82368c024805500be119c411406581f2369202fc5b10b5e14b42a08da308ce110202dc24b049e358c2218db880ab015468a816119e6059c66a811302da36040b78da900ce057464085b10b5e16b4aca80ab25ce14b427b85151b4658fc6cf405580be019c2d880551b0205c40b481631b523354679941d2b2a36cc0d181c70a5a150465b8da3098604a202ac41519aa0e3c0af8cf302d636a4087805f00b601540328c810b6616c42d683390b8a0f7c0d181c9038e366c65b80930eae1d6c3be87bf12ca594410282cb1a9635a469b441580ce32042d885af082a206c26a8cf32b2a0dfc29685c5069611042128da289ab0594250cda90b3a36f220ac06700ca16c42d687b9101e10541bf93d119e613dc0b2841d1b5214546cf44158b6616b419c8359040a34da1fdd0fd03823bba162c6cb069e17a205bc31704f6199416282c1016e085402643d59fce198405c848d0052041415893e50be215f4258925b08610526237853102910d6e0888b82833f067c500430b8cb215b42b583230d35067e01d89fc80f30c6c13d9782807700ec50480030b6d00ee50480790b7a00ec0cf857b0ea6135448f85f3244e1b64b6e419f8b7a01e401d9687077a0c2c0cf8f77000631240929841146a180c5ad403b8e3201e413f8437051e31242de8b6f092a217c185819f18fa0d6c323871f114a1ea4450883f09ce04949358503082a155401d81d903420244a258f888617000c62498750616180c4a1419fa8e6575401d40798f922ff45178bdb0ebe1dcc3a68ba90652054c6258649090a1b941c1920507aa228c45088a710521f8c3b1833f25e607ec25080a104fe5e0c188831b00f227a40cf83fa8f9328bc3e489c90006037a3e4c75f0f921214273874d0fa21f540018a088fab09fc20b8649130235ac935884115360ecc33193808fa3062450447c993aa000c0c48a64802f005cb05475f8e9a1b943af89e913aa265c0ff893510d21f9ca55475f80061d34608875f031229da3afc0030ebe062450e422d845a1f1c45447c580fa55ca3b9cc4918221d3497a88671086105c2738d6b14111d364d3835b80060d6a35dc7530caa1a5a228d5312d52073a061c0c3136d054e3f481530006279a0a9c9e70f8a1d3432a86bb18821d4c42f838f1626054c33d845109aa5dd45fe877321264454c1e8e7d093644123b9d361027639f40ce8f6a82a70fc40a9877317f9054e58d8acf0ce2054a3e2c74d1882162c2c3858314ea1d4c00189e3019e275a3a6cc490d771bfc3a6838f1626279c14d86550e2a19dc26a851707661dbc95786bb16be1e14445869d0f675bdc88547b1891214623d1c4690cbd1e163c295d5013d1e363a8878c8bcb19542f2869c8f1b53ac5f184f1138913a6274858317bd1e1618694728f070dfc60940418cea01023bcc6e10c9a4f4a3b9c7532aaa135436194448ed3158c4f3407d88a601f239fc46f08e646421bdc59b0b2e1942028c05106f50086010873e8b4700842d1403b804200ea328c0210ca11bc601086f085030084140429180420a42279c02109e500560108014813b008404e409f8042027a18ac02106291d3e01088fa8a4b008429245ef804217ba3a5c0211aa10d0e01083428e9300849ad471b80424cf22e3c0210b8d1c36010929a8dc70084827432380420c8a18bc021062d1ab601096a68cdb00848e84607804242da207c021081d1476010851c814b008405245f7804227b20eac02103a91206010889e8887008444343e780423302164c02105910bae0108480844f0084657422380425122045c021256901ce0108c9680e30084643406f80422202028c021184d00c60108030809b0084045404b8ea2012c1d786770cae1a7434b826d009a041c9578324809b5594026804b075e4a5c33b86570d2e11fc34e83e32dee15bc2bb85a4809b0084a2d803a8097012c33b97dc80970cbca1686770cae5494b7683ab058e5bdc11186432bce089c1b28265064a560c9b98696807b1b8c175402180e601c403781e300e600f4010871b11b60144025804d0036152c269859d1ade))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc89d914108c602ac06481dc82cf02bc0aed03103564542035c0af00d504ae05797a0825302bc81881291eee059c2d385412276158c8a0852d22a205740d5812a82bb02bc03585a68257118c03780af206205743da87ad092a20643fa9693226e100cb844129815e169c2b185431b86142a055c179015e40c46e1816d02ce43e40558f7680df02bc25d91512282169c25e806e815f45448a08129015e13040c88f00815f04a4a0e8dc30252044c0479147228211bc057852d0346071c78080ef292a1dfc4058849229a548c478958b0a3613dc89b85590fea05c489d90f906961092094c08f228e450423791511eee05ac09481951e0203bc260816f0346000c8a68339021e377c8639495092a1dfca33878928665b8c095419582523ddc6e184291bbd05be0948f7702ea078c0818dde8253023c057852d228e450423791511eee043ca6596fd09ee167c6e181291d1210a42558f012d3206f40ca89808253023c057852d228e450423791511eee043ca6596fd09ee03d40b79695092a5a6489d84bd025220d426f4195a2a2450489d84bd015e023c0e381c90e96134c89689ad078226fa0b7c7750253023c8a3914108de02bc2968f7702d60416424855e815f51940479151038e451c78081a3228211bc07784c1140a5252047c599229901bec1a913a80bb43e4129805d20f501ae9c995fd2771019e07c914080bb43e46e1824d04ae096c84f90d322a60a7c016806a8003450474480f50302041c000915304de17dc221913b226e451c24d80098a3e4542000c81322823a2407a806f04d6000483d808f228e514ca418fd480033a248a0806f04d6002402e80008013204c3bb91411d1203d4037845f2276002423d913709361014033841b09ee16f413396c11eed002689d826b00123ddc02ec359279100268a391411d1203d4019816b0a9e08e484f81ef247644b43bb87811d12377c02e8393051e4704780400190261ddc07a8f7708be11dc23a9147226e5bf40b5849b0002107c16f80af0b7a0024147961f244a093c84f408f88be11dc23d913b226e101424d974e811b0ccc1b2406baf7e534c14f833302620d9a033c40508c21062032c1f1054a5cd202fc5430811016e24a82f080ab09a42e88fb329a501261328070807313ac19640178072367c64085af009236a423d8017006a258466a817f0a2a142c029c7090add005e0338d151b4a005c6798111034a015465b809300a5015602a808d0122324407e803900be367a02ac0671a2a005c67981a50222369401c8d9f008a01542d985b10eae1ebc02d8c9101fa025402fd6b51b59016e0cd815c809301240338d1480a703bc01c8d9f002e33cc02280550b6616c43ab80530f2612ec25f81451b4614b49e740538b6616c49cf40498aaa076402f40398b6216b401c81291b5211ac0b7841b083a335424a84f71b5a369424d8c9122f6027a01cc19500923454032805b19aa00e440180531b52005c679804500aa01ac0478d6304ae092c12c82511b02352c6dc8d3714e60d64a42408f802e33cc0228055100600e4035824700a636a402d8cd502fe203c6d2808f196e33c423f8db906ee09546a58d3705de35a2047c0531b52016c66a817f009234544088775101a206401c808f1b46081c082860b1921023e2d885af0409016e0248d15101e1ebc047805a840b12fc21f408f8092019468a405b802e173c679405380a6012601c8195009213dc02d8da909fa335410295d480b7065440887751006203401c801719e6011402a85b30b62369411780e7020e03fc081806b1ac632dc648805b04ae0944add808f1a96360469b828f0eaa04b40868cd4845f36940c18195101a206401c801719e6081c6d181eb1b65081e4018815002e33cc02280550b5e16b423b88b9048e01ac07780fb196e358c7db83531b7106562348da48093200c3c7880d0072005c67980450b6616c40248cd5021a065490787550672000c66a8017190206740498c91213a32da024c80d0f2200e400b8cf3008a015464085b30b6205ec024810b0eaa024c0488cb7192203fc1ed81a3039605140a18db31b3614dc1b983790a62368c6c08d4b1b52098445c4049809236a4a968dac840b0ce44068791102a1efc00b8cf3008a015464085b30b6216b408887550126024465b8c912a620f6c14781a30396081c0a18d9b1a6e0dcc1ac8d80809336cc4078847002e33cc02a85310ab1005e02a85b10b5a005c6cf804919aa044caca852d05ae368c9738da908d6569c0248cd5022608bc10242d7840a012466a95950a5a044c00b8d9f0b5e16b48f8881b101e22fc117c4f72a45012610280171b3e00e42d985b1021e01240e38cb70086024c3aa880d02de1282024c205002e367c02a85af28ca14b4024881b108e47c46d185411b5211ac27e85588093081408780171b3e00e42d985b10b5a203c0b78da90a82368c02484610eae106c0498091092a32dc4728c90840b017c094cdad0b2e36f200bc01700cf36b42cd8dbc802f019ca0e8cd5002e358c68a81290f160dbc1fc8339071e3602094c0671b4a16c440e805f281614b42a08db310ea368a033cdb31b4a019c6d4846f0346005c6b180fb025207240e38d9b196e0b5c2608a0510c104a632880678252081468a80171ac608bc0498066845f043c1028d15033200d40d180171ac6) (ReplayFast.packedGroup 6 0x11c126815d02863e9471e8feb1fca00dc0f3817108de03d41168b5107a20d5a0a1c24d028505767458fd722ce458401980f50222058c5be41598bae3f5c1ba90fa828f051c029812920ca0d54b748149015e244c0abd5fd020216842b1808e829304fc0e8414780a604a483283552dd20d7c0828253067250747d380af06e2050e08888008253014c094837f071e3e9c001812b8c4e5ba2094c12900a500268b88053231e0024094833906be0d54840912103223fcc1b9912104a604440db8800825305ec07f82a6821b1cac8054105a002066c72e40af9c7a066c7cf408b838e00acb7a9523195a158c06d859480d71b24275842680a72b8c07f806700a602bc04581cb25c60dcc1bc96cd030201ac064ce67033a3d62047c003011e504c0f6408b99ce2b8c07f8067015e022c7c240af9e66067471e408b95c6078c0c186dd00df11bc096405395c6019c07f8e4d00a638ac799803302222cf42ce86dd0d32022c0f1920b24425b346738f850a6203d42378c9b02b2094c12d82571eb23d4c7c8806f1ebd022e571806701fe393459e859d039602bc571806701fe39340298e2b0b3a1b7434c8f330222068c0a18797103e1e4402281df1f0a03d42379511048e37544658f7e80a739345718067033a167436e8e3d0116014c0d1800319ce0ce429886cd09ee13f49a084752d32101ca87865d0b8a0d0c2e696290432089c1b44053833a2b8c0338e3d011603fc726859d0dba05acb6a8ce71f0a06e40a484f709fa4d0402996988117067474a8ae301fe393484b859d0dba04fc9b287970f362074426808b039602be2a5808f800607b415187332dda1abc44c408b8dba067474a8533027e11940b58ae32daa1564673854b1f0a13dc27e81b9097a21d49a08a67080623fc216406f921a0aac0f996f716be0b62035d487157d019e07f81c730d1018e149800c801706d400540618346000c85c83b680bb52140f140179cde3a2c1f98e7a8003000400b8f0101de450200bc00100c6039c00b914700d63f540048dc300ba02541ed81a326ce4534b5a96fd0f8501760008e8901ea4502000c061002e451c0358fd500123ddc08680670002023cae84001815e091c02e806f00ce022c41a8017228e01ac7ea80091eee043427b96fd229a023c1098797013e06048a8914101923c0407f80011baa1b4a064c017228e00247bb806b1faa10f48cf9801227500066e1950b07b6454c00082590025023e035808f1fa902be0338017228e01ac7ea80091eee04340af8035008a02ba02ec067002e451c0358fd500123ddc086815f006a011402e80af8eb21e44109808f8372454202ed0f9002e451c0358fd500123ddc0af805d226e5bf42ac8845108e1e443c38147070a54aa033c01700ce451a045c017228e019c047406f802e451c0358fd500123ddc0af806100de44ec2328105106a450400b914700de44ec2329151097a137a037c017228e00247bb806100de4534b7e84f700d63f54b4c849509563a240459150811f005c8a3806b1faa00247bb815f0209022e08681b92d824b94109406f802e451c0358fd500123ddc08694cb00cf11bc8a04061802e01ac9b3401780d63f540048f77021a057c6e08017011e40c4033806100de022c91c81dd09ee1eb43d787910f0e2214afb800f0a5a13943738329070a55d487c87e12d660cfc12a91528117002404793b880df022c8a08061011e40c4033806b1faa00247bb810d02be118c23884692276454c89b8407015e48e40ee84f70f5a1e4444295f70a5a01ba057c08f00120f0cab8914c81170184047903100ce01ac7ea80091eee057c01a8045277210e2030c08f02b9014e69584b280134504029800901ce03fc780812b228e01ac7ea81b5022245449b384c123ba084a004c12b00d63f540888045228e0594237800900c23a24a88879122a24d9c0dc821280c30024029914d228e01ac7ea8165022214e489b80611e0206d44a5879726ce084a030c12900a601ac6e183db2a62072ca38936703da27c2004d14d228e014c0bd824700c201340458e890a7244dc05784950192454c50b80092275032612d80c921f102be0298539226e01ac7ea917b11ca3c040ab913b08f2454c057825b21f1055e0da8b168117091c029914d02f6055c24a849b226e146c287805d01160d64351915282af01848a3846f00d63f5408884e122a24d9c41a81b90fbd04a609491370256451c235806b1faa4544096c1b906b504ae04780528253014c047805302523a2429c859e825301ac696854b22a2451c296805302f63f546e1812909ee5a6424a81110372084c3cb881f2282109c23780f509b21c24c544129a2a2451c0358fd51c364502064c25904aa093c869907b213e0ab409640afa2a60954127907b213e0d6475a40ab87f2004a029c5a302fe01ac7ea903122a206bc6e1806700a614b42b181370a1600b4085853f2b7a578c89d8797229a225440e9571228244dc25e87f480a745442d1903100ce014c9c885a280a705fc0358fd5206206bc6e181370a1600b408580532276235c29b88952b7a45343cb9571228220740f5913680a711dc029981880df01ac7ea96b3245a1002035c06b015e168a035c06f025202bc818817900d6059caca81571eee042c033923880df04ac8a384f7081a02bc81880670256451c0b3806b09ee)) (q (ReplayFast.packedGroup 6 0x7a4b169339111a15c46344105a2663de4acb888521421e643df947a81f300ac33e813704ba0e5489940f78a5a372c03580731ef2079444294b90a55005e057803f03a20024a98808d0562077c00b839504c20c1200bc00901fa000c01f808d2a620ac49f380af01b6023c9098795271e199c00b85be81af1b2c36b8227016e154a057c03f001254c400193e701fa543406b80af011d035e01f81d1001254c404682a92d06199407e8dcb05ee03da05bc40708150236004808d1b620f6a046c0092a6200fca3880d7016e03e40468717195a372a07cc00901ae02dca8680672a6200fca3880fd09961a0c65680f7811e152c078c59d22e10236b41950d091254c400185c528e2199404a80fd04fa0a340ef92b7272a023c2038dd5052203e40468131175d035e6d880d6816f19ec00496832a6200fc07e8067016e18fc0ef80f6816f54c4b418665000603c413d85c5012a03f43a2805109160ccc07c817b05fe02dc044808f0e12090434582ad060d03e600183330c0e0d9c10a940081ef000c33280b7243208cc04740d781ee000c0049531007e51c481980d7232d03de00180092a6200fca3881d91b62465c89480d781ae0742078d3e305de19f206bc5c52a6203f4b41959502e657f40358053016e5434057d63d1959014e044856507cd00fe00495312d06025407e80af0006072c0e696ed00a60fac0049683015e072ca9880030cca0bcc17d803f0582465c1ac9069205900fe00480af03965a0c0e680d7233a0bcc17e80032a620a3c59880f1007e3e7c7da81991e660fe41aa8fc6807f000c19c803f202a40f4825900108d203ec4b1816302be40841aa8f46807f000c19c91e502c200fc83390e12166436201fc19900060ce401f947b1ea60d541fc9070807f1edc3c8803e81e3417c8448fad20164294854825101ee01140b085cb0f2e00fe01f852d119d035e00480af039654c40018db119c6349c15883551b2235ca057d20707b5014e06b8176807f05240a340378ac6165200bc5870ccd0026029801720ca627400b96e9194241940048053007e03e4a0e80af0222058c0a5908b0cd603c412b93c7025200dc28481050a5a14fc8c9834d021a12f40a284632c061e5a082c62b232500de650812904ae422c078941d015e011462885a90e4e055c082803702821f1c0a183f082af18bc314835f05720ef20a5c053002e3284b74803f01f2507405781630976011483293c7069a16842d2814b0e4e1a4c329868f0cd603c4248825707f24104983414b82fe18c4314847b0a2a5f141a4410da08a066c74a40f9821a03e40a4c6af054503e6317810d002e014c8328003069e17143148ca10b4214ec266403f802e5ba401f810d01f1051e01182a2821b005c00481cd015e058c088805320ca000c1af81050672068c65081290b420a8c0bf85090a5a158c3848145026e1e6401287c702863094070810d02020dd4b10866a82870b2c17e8839021903e600b8ca120ca002402980f9025316842d287410a1103e60048017007e5ba4029941d015e058c088906523260d34315852d028a0fc4313879905960bf41af87c7021a20e4082403f8012005c65096e9007e419402985a10a1203e4a0e80af02c6011435393c72e0e12ec1a6862707da0fc41af839f05e60bf428c810505ee03c46ce866d091e00dc98381312e123caa07cc7410b4900fe00b90650012014c00181cd06be02bc082816304a61d9c00b805320ca000c1af8105006e00240e680af022201141a785c503465c1c65082a30a5a05143cb8791278e16840bf853b0ac604dc01697091e564ac4a8880f8802f002402980ff02f608a2004c00900ce014c0a1800906fe0d547fa8157283900260a181290012014c00b8c55028e31440a496e9007e0fd4728414984c2525a0a3c1290286014c0a3835504c24d120a3c0090252050c00b8ca1015e3fd417791c105660524249403f80a604a40a18009002e5ba401f80af02223e9c62a89690f22058c0228185278d00fe1298257020a00fc33540f981f2394200bc05301fe05ec2ce81e3000617141af834f06aa023c00b808b8d8a1b3c2a6401782f603fc0f1859d0a9614b4035850d00ea1c240a380db09961324122978b2fa20a6404587271fae43ec8b3916122de421402281630542005c6ce803301ea5d820a3c17b00d601d4384854b0e52548c016802b2d8e115a0a1c05320ca03fc0bd82a7028604a41a082ef0aad050e029906501fe04a413088bd241656bc0018359291d04a60048053025217140a380ff02f6050ca0981911fa20114088814b06960d64905859d034607b48a1852d0a9605940a295490f2e1e4478487c309ee548c2ed948f2bce521c0168431048e433458293f111fa3a5a0a5c0530252051c0c88143282603fc004815d0b3a052c0bd854b03da078a0aec1a30312061ca0e8b810bae47e20a5c14321ea04a4029814702f603fc19c814b2cf6452c12d80671fa204446e7880102b30564850414b8286014c0a3817b01fe04a42e28365011a551c36b952303224b2c290822708ea078c06c854d08a9050e029814702f603fc0948339001216741af835500ce078c0d1808f0a5a050c84a90a11f5a42b482f8e672152175c022811102c6052c129815c8287011c0ac814320e239ec7e3911922260924088823f029605763c881848287) (q (ReplayFast.packedGroup 6 0x1e12114c22706c908960e789808227044c11241278b8a049a112c73d2b2908662b7809e842b061c14b4213a0b6519c753407d88a601f4bb684d30a9654bc328420585f210dc91e412b82be04aa096c2050259081e33d875309e508161c783bf00f659b41d893e7050a42120fec3bb000107ce32a872f306e0eda096c6a9079a129a03dc99d00f60f244dd412b808a00d45b5405980061cdc02c8a970dc21c846f9886b113629ac53e91bb02564a0c0fe412b8006016454b886b14fa37cc535873714c204ac09681f314ea158c32841f39232290a096c64d00061cdc3708721001603dc0bd817514ea5e54273812516221ad47998413025904ae0018a9714c2193439b86e10afe5eac54885ff0e39016639b80030e2201642bc837b0af629d453084e70dce121400b944d06a207a404f85551606160c755812b14f907a60059467033504ae09286e70aaa01f42818a9100ae20f42d787710652290a02cc003002e217c0f4830d02561d4c0018a1914ea1cdc9de8059151648841128d3a8257000c9e895d50c6a04aa0f4c00314c21d4c03f405d830201720d0c8f906f61f3a0cdc19b02ea166c72081830336166c750819b0b363a9c0cd859b00de3a6a0cdc1831d3a3a5c0ba8e3d00de3a8a073d30d28ee0bcc32c849280bf130425e8f028017039c005800303c65b54910822300ba03fc596805f033606f4974419b9d66067470a411789820e5a073c00b0006078c07f96d52442088c02e910b06fe4df407380070026045c7608e411f963fa401982571fe6166428d8ff71fde3f84260846f02e2197a08bc4f700be445c89085992246386c88e40e78006002c0f180ff06fe039c0de81b91d81039e0738115836a3ca2073c37f1fed002e001859b03c603fcb6a922104460174005911f01ce0dfc96d862681cf166c673400b8006166c2ce81e903c603fcb6a92210446017488580e70015017e00186268017000c005805f09a62c8c1bf8135022a4d7401684590cfe134432183ad03e6291c87d405f800618aa005cb2306fe04d408b802b2f3e07cc1208ef721763f1c02f9095047e002a073c0030b3616740f481e301fe039cb6a9221044601748858205040e5b347af81a104ae2d5c2cd8f850b3a1b7426991f32e0e066c998846f021a010c712930683371b74237810d008614b401c96991c4a4d045a8865f0335081e001859b0b3a07a40f180ff2daa4884111910b06fe04d49be8115005a00ac10384d30426116469693cd07da0fc412082850d020c22109c59b244219fc268864307da13e41d583bd2a3e0884bc142078b2a18aa102c003097602541bf937d006e18aa0f4c75103d1080e25d845705b907ce001862703e30624a6441eba7ba4e0c74841e980065b54885922103cf4f7446f41e58b3600020d0c17102d23e2a0cdc4fd1c5506662cd92e880bb000c02e4195a992134c3928c288323189c5ab85892991061621185770a5105fe32b84b482ef148c0c1817f22162ddc3b7856302ee1964997862b236905fe1868b770006171437a801b118607b20bbc52316ee158c8da817728ce39320bbcd532dba1c2a0b9c013130e1954952416f87f63ef20b6c43b0b1e080a0b3d7090b3d0586191979681f703ec0798e9a813b02742d2415d967a5aa48cb40118df6004209dc3bf03a900f632b803c80b301648c740a18a024c6491383d480b31fec6ad805880ff1fec00180a10cc61cc439683b30dd601fc31e8c4080ff0284331873102ba0adc15887150ff6000c1ed807f02761cb4375828f092a4ef40b08f471d9e40545ea90010246049402180ed04a2059c81e930b0b51059e20b841329150586050866302ba01fc39686eb092a1fec00193bd2daa1c04bb1415d9c9a01fe05086630e5a1bac24a87fb2baa01fa09dc0a10cc61cb437584950ff60764ba4807fa6fa04ec03f91c481431fec05081d900b2461c050405980b213ea050c15d014241643fd84f90c39057624a8ca520b105660418081020e131a0abd6df01825dd434f8083010213120a7ccad22e10536aac869e8297038c33c83008293052407685de82933b8c0798e0e827f04fc0a641478e2e145a0a1c73506d5050634985e282531b442e3410d80123aba035c6c100d5041636182c480471abc01140fd879a185207cc02f118903de0c1836c81af0f4c51040af88ca1cfa04ac009214d023e2b08544811b195c2584075859a466a02fc5d702b101469f284ac807f110c2cf4017890e13c40c38be28013002401f801707b6372c38c87171c0206fc5234017801254c404682b1002e019c05780511a4e0fdc6b94051801200fc07e808f001254c40468003002e00fc057805f27ce537404a9683029e054406b805100ea1b5c07c807280a353743658707195a03e433d805080eb00240468003002e00fca9880670562171403a83471fe9035e2e286f5280a13ac21185430041017ea98800327ce171404a80fd2d06044c0b995fd069e5654035805f0a1a0f9c38d8cad046a19f2057c009002e54c4046800300ce00fc15886db1a61005e004808d007e03f40e880af002e023c598907d01b654c404a80fd0a5a0ac486a82511fae04448b68dcb1b92076400193e729ba4d642e2833903460a3c05081df006e035c07b80750dee1c2407c8105023e0d540d090fb0f4a1eac0b188a7028a1e643df852b0412) (ReplayFast.packedGroup 6 0x215498791cb1325013e032830d0e6e01b40a983b300761d4c69e92332ea6162c4c0827d2466162c4c09753082e192424284e703fe24d44a2804f10ce029c051882b1086127c282846f0242137c1ee80608077019403680cf061a00ec0cf800303122a3a03fc2950c4501963a987fb0af25f3cbef85c500da033c03f81250caa1cbc0a180d30cf61a5c34e97752ed204bc04f806513e2160c8c58ea7235a024400c412f8b3211fc0bc801481a71d4c0a187ff2fbe1fa4092807f0ff615e42e2806d133a0f5c09785a301a627740a6876909ce5d4c35c88590d624934be489c4825f01b409287e907ae1d4c0a1807f2fbe07844b8812f13b905364f883870c95050e3a985c50caa1cbc3f4812500fe1fec2bc806d019e07b40a1809f00ca0f5c0a6812f87d604ba032d5670cf61a5c34e870d063a010423c854b246257f40e480672bce0da40fb8065061d053603f87530ff6050c04f81e10caa5f7cbe780cf02ae1fa409281a30af20f5c4b883eb22ca3a3c8b5846f01ea137c418877b2d163c2c6c280e10f9a48520a1c75300fe1fec3f481ed2ace19542e2872f024a16642b3801507ae0ec4bde83b507d620ba092ca09024a1fa45f84125831601b203fc06d0ea61fec2bc945b2f9e5f7c067865500fe04940a18189141e294c9828a49149a02a4a1e894d104a20b42fd884f0fa61a5c84997532e1a19ec512414380da1d4ca2d818b024b05f44c0407f8ea6516c06f406d8ea601b4092945b0daa1d4c092865500fe5f3c067806d28b627e4542826702ae0e6c0ac86ab07da4852050c30d0ea61c54050412580fe033c3a9871513f20c344b980a1a4c615ec2f980a1123d01fe3a98663249601b4a2680cf00fe498c2bd891f0c32140429a82b107de5b7434f847d098e5974910838080ff01fc3a998370ea650cc116866324963104036944d13f2050c092873682870fbc06f82671ef901fe3a989f900fe301201fc5a525fa00fc9c340d7ae0a440a036cc6b019e1d4c06b87e9000626844fb89b306520e0c036944d131d01b61868c4100da21944ce84170cf614044e640d78ea6050c12a80d704ee1d4c0a187fb0af23104be780cf180a31840a687fd29b62ed20a6c92513f1050e00189f881af035c00189c281af033c3a987fb2fbe5f3c2bc89c3156a2f1c0548c4117c2105c3a9865502ae3a4cbb48435244e0532067c7530cb64ef42bd81732fbe51040a1954304d6061c5f686690df2033c55a8bc701ae29440f69567040e2ca4a128b8081af076c404887d06224a9458340cf84d61d4c32d81732882033c55780cf035a139c1358753277a550c32d81732882061c5f686f90cd215ec35c80d7149649b45e140d78ea64ef406b865b0cf61a5c38a81732fbe15ec2939441019e050c8fa86e9271260f42ee835f07da1d4c90a40d78ea64ef432d81732882033c0d684e704d6550c0c38bed0df2050c8fa97df0af64e2406b8b070d72094cbd686a50f665bdc0f98c6684a7292cbc48bc2819f06b4273826b0ea64ef4aa1865b02e651040c38bed0df21c3c0a197df0af607b4ab3820707ae033c58386b90ff22ac413a8bc2830f050c0c581870ea609540b9418784d61d4c9de9543028605cc32d9441067215ec146818b030e07b4ab3820704a5061e0c58299052e19a40c38a8285330c44189869d0cf6061c514429784ee1f2a146c753277a050c2bd818b180909ae3a993bd0af630443a981430cb605cca20826b03da559c10397df15ce550c4b78be717da0d7458342078cb61d4c33d8207063e1a72135c7530cb605cca2080de83e704dc1af85d2835b050c3a981730cb65104bef93bd0af64e245fe8c41035a062c5ed41ad959e550c242871103162fb43348275160e0624b3c867b149a2f5c34e86972ace0c7c3a441438ea605cc32d94412fbe4ef42bd9389028627a45fe89c11882262c1e39543255a27920a1c75302e6196ca2097df277a1ba49c4814313021ffc0d6899d13260fac189825903e6078408081d283e75bdc19287492b0e156c6ee40d38ea61c544b8955f01a64764b1341ad8ea6050c4c0865b2a8619ec34b86110c1e19ec26d83430de2168c0bcc17923bd050e3a981730cb651040a181ad1391050e3a993bd0af605cc32d9441028626f40c689cc8287068c3a9814313f2162c919876111660634413954317d906b60c689fc82e705cc13587530dd24e24aa181ad134a07cc4ce83d113f207a650189c513ce16bc37c8712835b000c00b817384d605cc39b8003035a09bc54241ad8ea64e249de8153024a0a342bd91f5076608b40ed8189035a02a456b41ad800607a40d691bf1c2d0a363a993bd0af63014137c18900b105ce3a993bd23ea0eccaa1857b0dd2269413789cf02e619a418892d5135509be4fc87532a864e240a984e7090a09bc4c083d30b1615d43b088b305d909f64c680cf131109be3a9954300ae12149c48153140619a43a997552cf2277406789f084d72824001895e84cf0f4c2a342658b12162c4a1426184c20a7461585f91879098654384af153509661bd801284ab0ce431d425398c62ca45da863b284a3012127c543086506be7de901b035e43f2125d46b0f4e50f2107c3310cfa083c1b282610d15092600180c2827f04fc7e28fc90a5e3f0211cc1b9037a3af2119c32f2d4108bebfc911e844b307c112422d8af2)))) (q (q (ReplayFast.packedGroup 6 0x5ae45d855101d504fe1c683e50e0e0f8c3a1875102421c1491096d502d65004a3284db01ce1ecc34896ed08b604fc0618627031206520b5c07109b5056e054815a82431c1c090875102d60f8ca758ad1175a29f49f383cb04c105ae3838b210e0e1d440b583e503421c5c3a1870502422b4432c80e50b0246e4131822b02ee3b82115cd6f184208ac5cc4263af1647dcbd141a18e2e1c1c382875102d61d0c1f2812115a2019632c95a3060201920b5c75102421c1c3658617072206840b58263153e284c9ea8ac484c71d4438393e704c30e3c16a90fe834306841e783cb15e5068651383c9147905de53e8b21018e308a0b5c25507590486382870702d204840258bff175a2c844f8942518b104861478109024105a63a892ae82cf042400041258e32195c3d881a080fb049403e415f86665042099cfe507fe3f7208ac62d0c820b0c0fe4075822a3fda02ec35500b9001e72680751c9a13ec08180bb004a00a48a69467056e3f9c009968302ce13d47c981331e4e4204076825102be46c40b4800708be11ac48b9188800f3e4c8d8816b006a5a0c79380070eb248243bd975f292a5a6416e416986720cec02e912082bf39348a68fe7002613eca3382b7020602ec0b3908104a25a0c79380ed1f2600d409991b5004a00a40039709235246242348d1f0efe1dac0af81691fe65e3c89041679c9a13ec08180bb004a00a48a69467057a5a0c7f381770b3e11ec7a78513090258a493d86872d920d1203ac26100ea158c01c40758a5a098427d8103017600a48a69467056e3f9c0099683000e059c18191891f2604cc793908101da09441318ff300ea46c4baf846b30b101d6296854100ea46a2131c88502be1e5c2e591a884c309848bd85a484c30d843438b710b49085e6ea82f9247a182410b4255850a4fa2129c4792a2d02f63468693017908ee22e8448803f007c623422d803e098210cc01f0c09006e00f801a842b007c9ce4213803e4212103c01f2c3507fe00f975683fb007c1dd41f7803e29b20f9c01f145907b600f8a4483d7007c50341e9803e30e20edc01f152d06b600f89fa834b007c4ca419f803e277a0c8c01f1525061e00f8b3882fb007c63e4179803e2ba20b9c01f17ed05b600f8a6282c3007c603415b803e2e4a0acc01f15b1055e00f8a1a82a7007c2bf414d9c6606ac0d28e3e828f03cc97c4143803e0ee209dc47108e64632077c01f0afe158c04f40b9a34603bc7914097803e02e41588097210904ce8da81bd1e4d04be45d809724a9042600f83bc818b00244824061803e2dca008c01f09ee2ab4008856300c20dec04f857710f2033c00081d928ce226c1de880523761fdc0628109136626744da85870b164a044d6813b1301042619c8879114a1ea444d91bb100a14b40849281077e0f4c0978a39171a2bc46f981d5171504be054946b1d363a840b5810f08de56c2084caf71766162cba18a40818b2ab410992bf136a02a45c74061936e007c5568011021204bc2b180030b8a50140998131176a37cc3b291491c02187c95f83bb020a031457b8061173904be008812f136e06245da412f947e37cc3b28a3b257e5eac5204109803e2ab4008864f136e04245da8df303161c8c2c58a3b146e226cbd591bb14821be4940946d077e287c1429756821304242c38bb482132ab4008856309d604245cd85bb0df219a4a3687dd15ea01845c04109973e2ab40088563136e000c2e293cd0822193c39188a3105250f40c5940502665eac556967f00ae2de42d0946d01a64eb45784011803e1cd40088109003616d2084c38b021100465d6801f0df61cd443c8011113646ec39d89b300361bca092c7c524fe114c11d41218ea20002069c567088e602c0e3854a819f007c0fe40a7803e0ee400040a39f1a067474f40a187da34c2043c3a5148e0f1424e407f85024f9202fd15d00be3c14261915a80f329ac3e28a9080db19d4026860d02c1013e1eb8926807716bc3348738803f00ecbe5801f0112021c0418079009e00ec3a986550cee4a5c34e86bb08fe285c04f81e32bb253ac05094330649007e01d8753003e1a0cb3a806d0bca07aa036cacd0075007e05386e90ea647d432d803b00f2098c22d85790af6013c38a8677252e01fc051869d1302179406789f107d201b42c893612db2056c2ee822506be01244ee858f02da007c4f240cf80f215e401d8753289a191406740a7807601e42bc87530caa19dc94b869d0146029c1f4944d019f1eccb7b8218814f00ec13187530cee195434e831d0c2624f2051c03b0ea6098c02794eb053618ca050c249071e04fc4f8407980f200ea03fc03b0ea619540a3404f8076013c03cc81716bd013e02780030caa1d4c01d86770a02051cbe5822d252e098c37f85e500ca0e3c036944d0c8a1a743d98e2d0322222a036c3b707d201e418d8506809f1d4c01d97cb0fd207b494b804f07d10196c039092809f08543c6403b861a00ec032806d0ea6013c13789a500fe356c4e283c70a6a60dc0f4899c80ff019402780cf0141013e02787530001013e186806500da013c03f89e7000618f203fc065009e033c18687bb007601b427380a3134a27141e3832b00fe2712027c04f13a2028e036803b00ca09ba027c06d0076019413780cf009e27fa030c3e103a9013e032830d0e6e054c1d98417009e) (q (ReplayFast.packedGroup 6 0x26ca054c0cb2ad622bc3f5868901510336b768003002e0e3c0618719019a0dec27f8b2d01ee0f6c6ed40cdadda000c00b838f0186031c0668ef703823f1c07b96d0819b5bb4001838f01861c641ed96cc818f5bb4061838f223e0dec89140b183d626dc05487ed0d2a280c99c951f13fd02a633881eb136e233407e877914060c440c089d0814b5bb438c8677072205a4054875102b619640728017133a0e3c06189a51b2e3bec06389ad033e27644ed817d0199007686896f52dda0e3c0618003014a16041bd827f01ae5e0c00e82bb12d61474b41401da79602c403d90b5003a3ebca8640d7871e030c15b91d70972035c4e840a584fe0ea413f977d2c6e1c6486885fb03f60dec052821103de04141ed86ec820b0efcb76800307c205b450482952ad622c498781eb2c9e27fa052c27f2efa58dc32c90d104d25bb4110951f075602948e1959d2f661bb4241816c81f3196438c98370295034610081d1002d01b6734845480831964020806c814f050c00080d1020a005c053837f04750346053807706f6465a053c0a702865d640828017037a034207bc1750015034603b8105002e06e4005817502f63aec67b83db1729015e8b981bb1e51013e2b193cd0462148c2e28782802f03dc39b80170e6a013a00bca4306524da400b81db153203e406889811066015c53a40f981f2005a068c01703b603e40688a6a81ef005c0ed804f0ea203e40008a6b075e034432780f6802f005c4c041818cea5fc2061c2490c4e07c4061417d8dc21cda0b6c391167605b439a899d00060cbc0c381a30e322a8c3278af9003600ecabd872330622cca0b6c21b133902c69f380b081070dec34e40538106014a01cc751007102a607c80a882d713b40c24129866a04a20afc4ef02bd05860de8d1e80d71b3c035415b8ea22272042c0f50109013e02781da81bb03fc0e380dc81f31d4407c40dda7fa009406e415782d6040445d4055a78a015484141259ade04920aac3430ace006a096c161155904961688b148243056c55640f7825a055a071c59b0d3901e608185ea807301e45048155310e16741bd8a0918d600e432b812101ee002c2e280e3280a4ffc5738131096e00c41d7820e824331ac0908a08807305f46089447114a1ea401c812180365ac201ccc1103b203dc01c800b023e51ac43d40e3851e621c1bd8a0902fa193c19785c50e3201e42ce967f18d6002461d82dd19b60194212859480f30dec504835712be006c35f85a0809f2a640278981153201e4032886b150901e654284eb1be6062c535807914aa04945218a6118f260ba068ca852f96336c03240578242191c3268a65151e4e649c5805680b30aac1b4405794d62a0431586ef0aee2a542fa933e809f260401dc735007605b400d82e300ae50d444d91bb0dbe05b400187351be6062c5e9804f1792054c32680e3162210449fc81fd15962ada027d2832dca013a02bcc4103162f6201dc18110d637cc02c80650076015c456875d267250d443c944701a224bc60c81590cf212241704057ae86015c03e97271629015eba180572ed62cccc17818880770164197886b00ca37cc53a8a6b024a50d403e8a611146226c548864d007646ec940827313050626ba18af883031cd46208a85286a226c8dd801b176a60bcab6928b18c619bc5949733185105de0c4817700ca0f4c6209435113646ec94c9281185201f46314177ad1221ac4569823188105b600b807682b305340ac8ae6829b2b5c0ac814d06f604b40b68df3158e59fc03e8bc515c2226c33491bb2ada2ab20b6c01b10d626320a6c00103fa2ab40ac8ae70dfa0f34096816d154619c4bb58ad7115a1d749549435159e4ce456e8583029a01920b6c3e115ae45cc2c1858700ca0754563416187920f345534159825a008e1c687512f960a6c0118076827f3fcc0dc91b4825b04b450c813f155905369cc8bc4827f2b9c37e8ad70b161d94b40413b83fa10cc084403d807a493a096c751019e048601e876e820b000c03b40f9807a4b72071c891271a2f8c5f88931125a2f645f497130d8d036611c92da80ef01dc0f540cb8ea2282203bc0770baa282203bc077138a1d44a758981031a27e203bc0cb2f96032c3a893dd071a26741f480770c49032e504899d138a09e433894e5136d02be0f080af02ce07fcba1816a815f077c06580af0e8e5bd438c827f2dda51c41d687030d860c9c3658337020a17b40eb80e30b1a036406d803100f603e487f8f7d07060cf44dd89b1136613a44da40e3a1060aac8e440cb8e8e032a057c747019606043a38399034604b48b980e3015e45940e38f0b0126347c3be879f112e063a071c12d22e102be096859900df3f6c8b2806f22d502a61f4838c813b17141ef406593e201946588391003502061c687510ede00f400081fd306e0fa2032ca7d03123132030c3330662089c203840e8097129409d80af234100f61c683e50ea21c1c09f809d03d61c143a8838d07c60f94383813f013a1c5c3a1804b00ca00f4030906b0b4a168ca058121029a054c711858502c202a40ac406182da2602025c38d07ca1d44383813f013a168ca0583e30e0a3d44040804b071e0184811872503ed012e1c683e50e0e1d4409f85a328160f8c382804b00020ebc1128c1f02d9020687780e301021af20b6c19103e607b40b6942502ad) (ReplayFast.packedGroup 6 0x41cbad914300d205c47428039006603d402d80091dfe010c72140698d1a1a4c0a0854508560ad400582ad091608a4053405b82e227e446c858300d101660ac817880af09a46a040559bba1f6c34f404580b25a82011c023010100f68068e571559006606880190b32166c0379172803345b400c801703ae03440ec838d007a006c03b80af0b1a036c0b683870016032c43e814d034900f600c801703ae00f40048076807b034400c801703ae03fc0058d1b03fe18c431c828b050a0384b8380f101a2006400b81d701fe077c07080d3009a091c25d96f500e6152ca40844d074e081c14886e302be0d7c1aa9699157a43ec7eb8e8b22c245540b180450f4500660d1800f801e00640528019002e003c0dc81bd00f600f488581751d8100f600c8017001e06fc0de8f0b00f65b5491081e70032005c00781b9037a0fb40388ec0803301ec91096d500320e343a880c2803301ec07f81e30306135c03380a907b6005c00781b9007a152c00c837b043a031cb4c8009026617045044019802e00f403d80ff03c6060c033854b01520f6c0cd809109ae488400781bf03723f6c79a80e7033a3fa445d813900320bdc22685c91fc100f60078017095215ca007c07b001e05d4a0e96d52442088c02a807b001e015c01e805b00e3019c9108175221651949fe83f10056046408d82852f66002c1d582410e1204ea02dc07700f6003ca0e96d502ea4884111805480af01ec00780a9283a016c02b83db00a9015e03d801700e206ec02b916c80e3005c03d8f2500af166c02b405b80b601ec007801700ee02c402b405b871a003c03d801706f645b40dd8f25013a005a007c017001e469c007801700f6166c7fb81b722e5003e0078017016601d2007c07b01520f6c26b800f00ab0664673400f80f602a41ed80ff03c6066c91080e70b56135c0388017014601540668f2f0136076411790e91fe2095c7c780f3012200cc007828f028e11bcb97400f83fa04241ce833906d2003c095878b08e611ac2378777235645fc02d96c0819b04fc00b405580f602a41ed80ff03c6066c04880710b56135c797809b0b36096434f8f951fee043c891825701e600cc2aa91ad1f2a11bcb248147025613dc1478054814701ec0f29148813b02c48f5407180f64884b6a809d0ea25f2c9ee803d28ca028c03886bc814702a403d8017019a3fb405181b509ae3c8204ec09d23660dec8d740cda4425b5400b822307b605d42c9409d80f6060c0f180ff0b3a02a400b805700ea0fb404e800b02124542061d3dd01ce237a052c017014a02ce1bd80d8814b0dec03d859d01525074a3293fd023202942e29405084a02ca052d3fd02321d4405380a527dd02ce3a8801709a604e4132822d02ee31aa01ec751007a01da058c0dd050a02c2054d2070e321c5c00b80a91b9a0f4c06f40a980f6005c0df81bd037233e40338cba80f7005c03d87190e2e0fb40d8407b815201ec00b809f034d02a603d80170152165c0d340a9802e01ec60f809d014e005c03d8c1f013a002c0b3407b802e01eca0e80c280f70f6c03d80a9013e2b8c03b40a9816601ec053809d01a25f2c1f6407b8166002c0668651013a02a42a0810900f60eaa066c017018719447d18597069902ce00b80b3019a030c11d40cda8161942061c0a5014d02ce05985a10166030a063cd2b1601030e2e2801707be0d32059c37b002e3e8c04e809e81531b0c1ef40a58016042203dc6390c86133412a401d814e002eb7680a500060e4400e807b001602ca00ec01d00164b3a00ec0c7014a0e4400596ed00060e3c0548067018601ec06d801c8187002cb7680b3871e030c06a90fe8153029400580a903a100762c680b3063619ec00e40b38b46159c2b48317070102a606380a507225bb4001800b071e030c13f9471075a02a403d80db0b1a52042ce8599224102a606380a507225bb4001800b071e030c87f865902521674a40858c814b002cb76838f0186031c13f8017015202cc05280ff019a03e406ac37b21f503360df80168167031c00b81bf04fe031cb7680c3071e002c0548067002e06ac80d40a9802e02a405880b32e023bba059c1c503663b12058d7f727f902a60b781c503863ae2052c1af036602ca005d6ed071e030c052837f0152005c00584d701a9002e05480172dda02941bf838f0186031c811817b0016269406b80cb1bb502a6b7680a5071e030c06383990346000c1f0816d015202c40ec817b026a042c06680030186032c14a8870819b3bec04980e4816302a4b768e47014902a61f0816d2dda000c38180a5077e0e3c061828f0396033406582952ad602a445788ad0fd61d743289473061617ec05840cd86fe3f2c81285a32b5a51cc28885151cfe0c64ace40a5877e033405283e101ee07340e5816d2dda0e3c061827f0e320a3c07e81051f9640942ec95ad2a1a39fa082c6370cb25bb41c780c30e320a3c07e8fcb204a00fc34e95ad000a39fa07ed6ed071e378c06381a301860e641bd80cb052a55ac45a8763020a1eb407e8870820b1e443ce81930b062d047e340fd83ba4de41fe40f7814a033406396ed071e030c1cc81a301ee3bec1bd8ef681ef024c07b837b222605843be879f031e043c7b440f781263db408780e5831e1e843c08161222d029600b96ed019a269406380a51412035e2c581ad06fa))) (q (ReplayFast.packedGroup 6 0x40098017155254c40e9800e802f004c0068639000207f408483a105120a2c00b8369003602fc04b821f2fe204bc2e8837b1d85006e000801995c60dec6334017802607f414286430c721904318800128fe5bcc047808315c5004e00680050c861904005c00b089e008c656400d8002008c0068013002e0a141d183f1000608cc8cb90dd013d005e011800d0c7218c400083eb050e0ba4041815c8027190c320800b09b900361cf83eb04f607f2002c6430c7219043188001000a0dec6989129001e078404792e2800b003c0008005225234c432186390c8218c40f0808f1c99001632186390c8218c40008083000a03ac0078cfd04da000c03781df03c20d0c2e284411aaa05fc0a94001801a008c1bd800f00de559c00b8013025e22ec0fa95e70002006c6568018803722ec075826d00164fcc0ab810703a5000601183eb073e000200cc52d22ca428c87f80191d1e011c12695fd2c2200cc07a84f70b7245aa009c017001a003c1bd806f0a5a000c2e281a30046006c04f801307d632b403895fd00ce146c785915922ca374400082cd0bce10948af4013801a003c00d809f03c20dec037956700065bb45a4800d0036027c00780032dda07fc0e486d303960cbc1d5835f00ba01bc1bd956700d610cc384801702da1c640f0852d0b8a068c0098059064a3824123826d270e1574102817f160a11b40a984f7004200947f08fe91c823fbc7e5802702e20212012c0250f86044405c939a804f3fa42608ec0804346cc3e18ff68027003404f800f0da6078400b806f06f6559c035852d03461a7c3de978b08f2285c036923d048e00b4582952309ee3824009908f1f621a8407d802516a22e5c010402582c6059488e402196a204f4983401b802e0034007806f06f6000c2cc94b72c2203bc0158025039e195c163801b0e32002c000843708a21f5c1af80e102020c84055803c8037003400785992c22074400b802307d5005e006837b306e003c0019743019d003600b817b004600e400d806b00060034081802100f245ecb4180c10176158c02780372dda009c04c859f042e07242a492cf0d8a083465680bd00be126458a4021802e05ec0118039003601ac001800d020600fc2ce80490c7e18dc2458489091a04740108051009e5bb4afe854b00e2094c0d44049802e00fc2ce849502f6008c01c801b00d6000c2e281a3001a040c04680490262014c9ff83e700fe012cb3f9531006e07240ff821300ae32b4386828280af449c8958efd224a11bc25190c68097040c00185c527fe01fc24a81a32dda02d419180610e3619f411a8057046e01c41f58cad24e6019c91e805f009645848638f068093005c01c80230036000c006810302f657f43f8808b2dda113c038403f802e00e4011801b00060034081817b0b3e00fc16485630cf657f43f896ed00e100e600b8b710019005e01c8017283a031201cc6510046006c2b195fd00c90036006800f0072000a006c00f00060034a3a817b09722c0403781e10c7e190c31b848b091a01ac01f822700421674384923d0a9657f418a83e7041607e402b825f2fe100360078003001a00e6832834f194200242e281cf02261942006c00900060ce40d1817b00de0784296800d1b6200e40a48e851dfe4524866804906b2521c1ca8abf20f2091c241806280933bfc0d190f5208e44a40e48fd102c62d043cb878102c244f201cc00300de00340bd95e7009200e42cf40498b8a158c2b380492a8e0e22006c1e100de008c0bd80090006171419c81a306be0d3c1aa800d00b2016c03b87192dda0c94136855d00f616742b1853b2616170c16e8f27235235ec863407b801205ec03781e1001a016402d800306721714011835f069e0d5403b87192dda01ac219816d064a09b403d81c91bf6157412380890e1214b40d1854b05f2013c582846d2a4600b4085820300fa08fc0a2939b0f2e1e04040968b01ea3c72040ce131d46058474b407d9d7a3f9409990c680f701bc38486f700060d3c01181d90b8a047c0eb82132bfa044c212864304624a1c20882dd00f602b4096824b02e651b45fc407b8c36428203bc1fd07d632b4038828f0646372c78390fb1d16428483e811308be03a46e2916680b7016c001405985ce37f422591fd23ee4b3c109400d80060d541a7835f02f601bc035852d0046076400485c50672068c6ce8077024e1c2400681fd07325a140b6807b04260efc0e480592f16090c122855d011200bc015842f009e04da02ccd9d00b239bc7da908921760dd455692950241016602c807d0526384c1698e6680fb3b5c169905e80b30afc0118aad00b20204169807d20bd020676f8ebd06ea3bda03ec09305a60b3c84a8e671f5a355c0b1811116821e643c987970f7e4bac3cf878104125b0c0cb94950c9219cc24b407b873e5f4424c400d80060ce40d1828f2dda133cbc183eb195a5f4483e8f0721aa1264076800c80ef1c6408a40758ac60872038c3eb195a0062037c4e30035007e624803b003d01a604380a080cb00240e7405bae860862008c1eb13f2016c008886b00c900464fc807700b6002c14a814d00d20044b51982f303e01bc501406980d2016c14a89e714064f5c037c07d13b901a603b800b00b6053432789b713ce0f3436f871c80b7008c5044039a27a1a548a5847121ea096c6d881d90b3a) (q (ReplayFast.packedGroup 5 0x5bb400b80230002003c03781df03c200141bd8599008260dc038806702a200248fb83232bce19f4069804500622d9c13881528013008c00580032dda00141bd983700e2019c1f580170cb24cbc35982af02490016007806f0016000cb7685c5004600140009407001200641f581c924525eccc1b859d0116152c0d48b4d0ed9006600580032dda008c00085c5001e01bca0380090346007c9678cad22524b8c8b68f071ef20ac415b8043006a048c86a907d01da094400c859d22ce045c8b040198046002c00196ed00124b3c0a7401780160074011800b2dda0064007806f00360dec077983724d2005a00dc00b003200b4007806f03465bb42e2802f004619640028001232e2b8c8ca80150cf6501c671800905d660dc2f798871742006a00cc00f00165bb401480230002078400c80bb00420decc1b8cad07d64852010c06f0032078401480bb00120004673802f005a02546c5801903461714017802900460004003859d0a4a008200cc1e100de068c00585c5005e00b40118659000205ac93480190d5a02dc00482dd004330ec00dc03b03d100660ef800b06f6006425584210646188200cc06f24d20784014800b06f660dc07096ed00460fac6568659005e0b1c2cc81a30b8a00040b5801f00e6077c35b8685088a0c8c78582d1162a13048b24017974e003200ac001195a0fac698401380160004914800d195a025c5d8400b801600140008015021207f41098719065e008c00c946702065aa4009805105ca10dcaec801b0052026433a80170cae000417a806f0a96167402a81548033002c0fe8109065e001410980150002003c0379685039207846f5816d0036005c03a80011ebe0434169801904ba032200cc001280208f4064401783be0784000859b0da6015450b869e802b000400c9531001604240fe800f039e1944037853d049d002e007806f00460014001941b0002002c8cb8aa906f6027c07795312ace159c32b80152f79002e00280032836003c01181a300020784b5086d1001654c4a3382e5092a0fac65691290b32015a005c003001e0004b50833103be0784002941b00de008c0058b3d0cf61664a4081c900ce4b3418783630e9d004e38c810307b20142001c003001d003600083eb195a33f2005c00107d61782002c6430c820034002800b0026005c0f0800e802f000400b810903fa0e84142801b0512004c31c8631001e077c01087db0d350086a00804d26860da430797348037377419240178026005c31c863100022cf400d810701c5006e00780130002000cb5086d70d9618e4318837b010601bc2cc81df06c603ac50b8548802f040c9f24013801a) (ReplayFast.packedGroup 2 0x110002002c32c8023002e000cb768005000e0dec8cb8ae3002a19ec0d4800900de01942d0815120ba0854671842b00610026003837b0006002c00296ed0046000403440078016196400080090cf60c6c30c8083000d0026001800b000a5bb40118659001a004c1f5932f2efe003a002c00b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38307 : (runProg 6 (evenMask 217) (s38307,get4 s38307 0) p38307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h13 h30 h32 h46 h60 h64 h78 h91 h96 h104 h109 h111 h112 h120 h124
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38307 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R Z7407 u46 46),(R u1 Z4 1)⟩,⟨Z885,(R Z4893 u78 78),Z885,Z885⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5679,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2690 u60 60),(R (R Z6692 u46 46) u111 111),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z169 68),Z3806,(R (R Z7563 u46 46) u64 64),(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),Z5028,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,(R Z5914 u30 30),Z1871,Z1871⟩,⟨(R u117 Z2845 117),(R Z6839 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4182,Z7707,(R u68 Z366 68)⟩,⟨Z1174,Z5225,Z1174,Z1174⟩,⟨(R Z2157 u46 46),Z6214,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3014 57),(R (R Z7000 u30 30) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4748 u60 60) u78 78) u124 124),(R Z7806 u104 104),(R u68 Z589 68)⟩,⟨Z1394,(R (R Z5423 u91 91) u109 109),Z1394,Z1394⟩,⟨Z2412,(R Z6493 u30 30),Z2412,Z2412⟩,⟨Z3386,(R Z7151 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3649,(R Z7440 u46 46),(R u65 Z24 65)⟩,⟨Z914,Z4923,Z914,Z914⟩,⟨Z1739,Z5720,Z1739,Z1739⟩,⟨(R u53 Z2729 53),(R Z6738 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z228,Z3876,(R Z7601 u46 46),Z228⟩,⟨Z1104,Z5068,Z1104,Z1104⟩,⟨(R Z1949 u46 46),(R Z6016 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z6877 u64 64),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z450,(R Z4346 u91 91),(R (R Z7729 u46 46) u64 64),Z450⟩,⟨(R u120 Z1221 120),(R (R Z5282 u60 60) u124 124),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2183,(R Z6326 u104 104),Z2183,Z2183⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7028 u111 111),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4791 u78 78) u109 109),(R Z7835 u104 104),(R (R Z678 u30 30) u46 46)⟩,⟨Z1478,(R Z5462 u91 91),Z1478,Z1478⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6538 u30 30),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3446,(R Z7199 u111 111),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3712,Z7466,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z967 u91 91),(R Z4961 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1789,(R (R (R Z5765 u60 60) u109 109) u124 124),Z1789,Z1789⟩,⟨(R u117 Z2750 117),(R Z6763 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3987 u78 78),(R Z7642 u64 64),(R Z280 u78 78)⟩,⟨Z1124,(R (R Z5135 u60 60) u124 124),Z1124,Z1124⟩,⟨Z1986,(R Z6078 u104 104),Z1986,Z1986⟩,⟨(R u121 Z2933 121),(R Z6916 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z512,(R (R Z4544 u60 60) u124 124),(R (R (R Z7758 u30 30) u64 64) u104 104),Z512⟩,⟨(R Z1311 u30 30),(R (R (R Z5324 u60 60) u91 91) u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2224,(R Z6390 u111 111),Z2224,Z2224⟩,⟨Z3244,Z7073,Z3244,Z3244⟩⟩,⟨⟨Z723,(R Z4816 u78 78),Z723,Z723⟩,⟨(R u32 Z1554 32),(R (R (R Z5507 u60 60) u91 91) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2576,(R (R Z6567 u30 30) u64 64),Z2576,Z2576⟩,⟨Z3498,Z7241,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3775,Z7501,(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R (R Z4999 u60 60) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5825 u60 60) u109 109) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2787 117),Z6807,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z330,Z4103,(R (R Z7674 u46 46) u104 104),Z330⟩,⟨Z1153,(R (R Z5184 u60 60) u124 124),Z1153,Z1153⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6154 u46 46),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2953 57),(R Z6970 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4697 u60 60) u124 124),(R (R Z7783 u46 46) u104 104),(R u4 Z551 4)⟩,⟨Z1334,(R (R Z5379 u60 60) u124 124),Z1334,Z1334⟩,⟨(R (R Z2268 u48 48) u60 60),Z6450,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3337,(R Z7117 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u112 Z793 112),(R Z4858 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1593,(R Z5560 u109 109),Z1593,Z1593⟩,⟨Z2623,(R Z6630 u104 104),Z2623,Z2623⟩,⟨Z3563,(R Z7271 u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,Z7414,(R u1 Z11 1)⟩,⟨Z890,(R (R (R Z4902 u60 60) u78 78) u124 124),Z890,Z890⟩,⟨(R u65 Z1692 65),(R Z5686 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2696,(R Z6710 u64 64),Z2696,Z2696⟩⟩,⟨⟨(R u68 Z173 68),Z3833,(R Z7574 u46 46),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R Z5035 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),Z5970,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2890 120),(R (R Z6847 u30 30) u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z384 u104 104),Z4230,(R Z7712 u104 104),(R Z384 u104 104)⟩,⟨Z1178,Z5233,Z1178,Z1178⟩,⟨Z2166,Z6226,Z2166,Z2166⟩,⟨(R u121 Z3039 121),(R Z7006 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u13 Z603 13),(R Z4757 u78 78),(R (R Z7814 u46 46) u64 64),(R u13 Z603 13)⟩,⟨(R u32 Z1400 32),(R Z5430 u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2416,Z6506,Z2416,Z2416⟩,⟨Z3415,(R (R Z7162 u64 64) u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R (R Z7447 u30 30) u104 104),(R u65 Z30 65)⟩,⟨Z926,(R Z4929 u109 109),Z926,Z926⟩,⟨Z1752,(R (R (R Z5729 u60 60) u109 109) u124 124),Z1752,Z1752⟩,⟨(R u117 Z2737 117),Z6743,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z248,Z3880,(R (R Z7619 u46 46) u104 104),Z248⟩,⟨Z1110,Z5087,Z1110,Z1110⟩,⟨Z1967,Z6030,Z1967,Z1967⟩,⟨(R u57 Z2918 57),Z6886,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z462,(R (R (R Z4360 u60 60) u91 91) u124 124),(R (R Z7737 u30 30) u46 46),Z462⟩,⟨(R u57 Z1239 57),(R (R (R Z5289 u60 60) u109 109) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,(R Z6338 u111 111),Z2187,Z2187⟩,⟨Z3200,(R (R Z7035 u64 64) u111 111),Z3200,Z3200⟩⟩,⟨⟨(R u13 Z708 13),(R (R Z4799 u78 78) u91 91),(R (R (R Z7839 u46 46) u64 64) u104 104),(R u13 Z708 13)⟩,⟨(R Z1497 u77 77),(R Z5472 u91 91),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u112 (R Z2506 u104 104) 112),(R Z6549 u30 30),(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3456,(R Z7217 u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3727,(R Z7474 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),Z4967,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1797,(R (R Z5787 u60 60) u124 124),Z1797,Z1797⟩,⟨(R u53 Z2759 53),(R Z6783 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z302,(R Z4008 u78 78),(R (R Z7646 u30 30) u104 104),Z302⟩,⟨Z1128,Z5146,Z1128,Z1128⟩,⟨Z2016,(R Z6098 u64 64),Z2016,Z2016⟩,⟨(R u121 Z2937 121),Z6937,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z518,Z4604,(R (R (R Z7763 u30 30) u46 46) u111 111),Z518⟩,⟨Z1316,(R (R Z5337 u60 60) u124 124),Z1316,Z1316⟩,⟨(R Z2236 u111 111),Z6406,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3261 u111 111),(R Z7079 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z737,(R Z4825 u78 78),Z737,Z737⟩,⟨(R u32 Z1558 32),(R (R Z5529 u60 60) u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2598,(R Z6585 u46 46),Z2598,Z2598⟩,⟨Z3506,(R Z7245 u111 111),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3783,Z7510,(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),Z5007,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),(R (R (R Z5835 u60 60) u109 109) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2817 53),Z6818,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4112 u60 60) u124 124),(R (R Z7682 u46 46) u111 111),(R u4 Z335 4)⟩,⟨Z1157,Z5192,Z1157,Z1157⟩,⟨(R u57 Z2095 57),(R Z6166 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2977 121),(R Z6978 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4722 u60 60) u124 124),(R Z7788 u111 111),(R u4 Z560 4)⟩,⟨Z1338,(R (R (R Z5394 u60 60) u109 109) u124 124),Z1338,Z1338⟩,⟨(R u112 Z2275 112),(R Z6456 u30 30),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3352,(R Z7124 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z819 1),(R Z4867 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5574 u60 60) u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2646,Z6646,Z2646,Z2646⟩,⟨Z3574,(R (R Z7282 u64 64) u104 104),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R Z7424 u30 30),(R u1 Z15 1)⟩,⟨Z897,Z4910,Z897,Z897⟩,⟨Z1712,(R (R Z5706 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u120 Z2705 120),(R Z6725 u104 104),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u13 (R u1 Z180 1) 13),Z3841,Z7579,(R u13 (R u1 Z180 1) 13)⟩,⟨Z1082,(R (R Z5048 u60 60) u124 124),Z1082,Z1082⟩,⟨(R u117 Z1913 117),(R Z5989 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2898 120),(R Z6859 u46 46),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u13 (R u1 Z398 1) 13),Z4275,(R Z7718 u104 104),(R u13 (R u1 Z398 1) 13)⟩,⟨Z1182,Z5257,Z1182,Z1182⟩,⟨Z2175,Z6302,Z2175,Z2175⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7013 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u13 Z621 13),(R Z4763 u78 78),(R Z7821 u104 104),(R u13 Z621 13)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z5451 u60 60) u91 91) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2420,(R Z6520 u46 46),Z2420,Z2420⟩,⟨Z3422,(R Z7168 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R (R Z7452 u30 30) u64 64),(R u65 Z34 65)⟩,⟨Z941,(R Z4944 u109 109),Z941,Z941⟩,⟨Z1762,Z5741,Z1762,Z1762⟩,⟨(R u117 Z2741 117),(R Z6747 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z254,Z3884,(R (R Z7631 u64 64) u111 111),Z254⟩,⟨Z1116,Z5104,Z1116,Z1116⟩,⟨(R Z1971 u104 104),Z6050,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2922 57),(R Z6898 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z476,(R (R Z4411 u60 60) u124 124),(R Z7743 u30 30),Z476⟩,⟨(R u121 Z1270 121),Z5302,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,Z6350,Z2196,Z2196⟩,⟨Z3208,(R Z7043 u30 30),Z3208,Z3208⟩⟩,⟨⟨Z714,(R (R Z4804 u78 78) u91 91),(R (R Z7845 u46 46) u64 64),Z714⟩,⟨Z1533,(R (R Z5482 u91 91) u109 109),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6556 u30 30) u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3471,(R Z7226 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3735,(R Z7479 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),(R Z4971 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1805,(R Z5795 u109 109),Z1805,Z1805⟩,⟨(R u53 Z2763 53),(R Z6789 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z309,(R Z4028 u78 78),(R Z7650 u30 30),Z309⟩,⟨Z1134,(R (R Z5162 u60 60) u124 124),Z1134,Z1134⟩,⟨(R (R Z2027 u104 104) u111 111),Z6118,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z2941 121),(R Z6943 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z532,(R Z4631 u109 109),(R (R (R Z7767 u30 30) u64 64) u111 111),Z532⟩,⟨Z1322,Z5363,Z1322,Z1322⟩,⟨(R Z2240 u111 111),Z6418,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u120 (R u112 Z3298 112) 120),Z7087,(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R (R Z4846 u60 60) u78 78) u124 124),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨(R u32 Z1562 32),(R Z5534 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2602,(R Z6600 u64 64),Z2602,Z2602⟩,⟨Z3531,(R (R Z7253 u30 30) u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3792,(R Z7518 u46 46),(R u68 Z161 68)⟩,⟨Z1018,Z5012,Z1018,Z1018⟩,⟨(R u4 Z1837 4),(R (R Z5860 u60 60) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2821 53),(R Z6828 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4134,(R (R Z7691 u30 30) u104 104),(R u4 Z345 4)⟩,⟨Z1162,(R Z5210 u91 91),Z1162,Z1162⟩,⟨(R u121 Z2123 121),Z6190,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2981 121),Z6985,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4726 u60 60) u124 124),(R (R Z7793 u46 46) u64 64),(R u4 Z566 4)⟩,⟨Z1346,Z5411,Z1346,Z1346⟩,⟨(R u13 Z2308 13),(R Z6478 u46 46),(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3359,(R (R Z7131 u30 30) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5585 u60 60) u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2658,(R (R Z6662 u104 104) u111 111),Z2658,Z2658⟩,⟨Z3581,(R (R Z7287 u46 46) u111 111),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7434 u30 30),(R u65 Z20 65)⟩,⟨Z905,(R (R Z4918 u60 60) u124 124),Z905,Z905⟩,⟨Z1734,(R (R Z5714 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u53 Z2724 53),Z6734,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3868,(R Z7588 u30 30),(R u65 Z208 65)⟩,⟨(R Z1100 u30 30),(R (R Z5055 u60 60) u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1931,Z6002,Z1931,Z1931⟩,⟨(R u120 Z2907 120),(R (R Z6871 u104 104) u111 111),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4302 u60 60) u124 124),(R Z7723 u46 46),(R u65 Z427 65)⟩,⟨Z1211,Z5267,Z1211,Z1211⟩,⟨Z2179,Z6314,Z2179,Z2179⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7020,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u13 Z653 13),(R (R Z4769 u78 78) u91 91),(R (R Z7827 u46 46) u111 111),(R u13 Z653 13)⟩,⟨Z1447,(R Z5455 u91 91),Z1447,Z1447⟩,⟨(R u112 Z2493 112),(R Z6530 u64 64),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3428,Z7191,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3694,(R Z7462 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨Z950,(R Z4954 u91 91),Z950,Z950⟩,⟨Z1770,(R (R Z5750 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u117 Z2745 117),(R Z6754 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z3975 u78 78),(R Z7637 u104 104),(R Z275 u78 78)⟩,⟨Z1120,Z5113,Z1120,Z1120⟩,⟨(R Z1976 u104 104),(R Z6062 u30 30),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2929 57),Z6906,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z490,(R (R Z4502 u60 60) u124 124),(R (R Z7751 u30 30) u111 111),Z490⟩,⟨Z1288,(R (R Z5310 u60 60) u124 124),Z1288,Z1288⟩,⟨Z2208,(R Z6362 u30 30),Z2208,Z2208⟩,⟨(R Z3233 u64 64),Z7069,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u13 Z718 13),(R (R Z4811 u78 78) u91 91),(R u13 Z718 13),(R u13 Z718 13)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5496 u60 60) u91 91) u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6561 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,(R Z7237 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3741,(R (R Z7485 u46 46) u64 64),(R u4 Z147 4)⟩,⟨(R u4 Z989 4),Z4978,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1815,(R (R Z5808 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6796 u30 30),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z322,(R (R (R Z4039 u60 60) u78 78) u124 124),(R Z7663 u46 46),Z322⟩,⟨Z1139,(R Z5170 u109 109),Z1139,Z1139⟩,⟨(R Z2052 u48 48),Z6138,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2945 121),(R Z6958 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4681 u60 60) u124 124),(R Z7775 u64 64),(R Z544 u91 91)⟩,⟨Z1328,Z5371,Z1328,Z1328⟩,⟨(R Z2264 u48 48),(R Z6434 u46 46),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3323,(R Z7103 u46 46),Z3323,Z3323⟩⟩,⟨⟨Z758,(R Z4850 u78 78),Z758,Z758⟩,⟨Z1568,(R (R Z5548 u60 60) u124 124),Z1568,Z1568⟩,⟨Z2609,(R Z6614 u46 46),Z2609,Z2609⟩,⟨Z3540,(R Z7262 u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3800,(R (R Z7527 u30 30) u46 46),(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R Z5021 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),(R (R Z5867 u60 60) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6834,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z352 4),Z4166,(R (R Z7696 u30 30) u64 64),(R u4 Z352 4)⟩,⟨Z1167,(R (R (R Z5219 u60 60) u91 91) u124 124),Z1167,Z1167⟩,⟨Z2140,Z6200,Z2140,Z2140⟩,⟨(R u57 Z3010 57),(R Z6989 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4739 u78 78),(R Z7800 u111 111),(R u68 Z581 68)⟩,⟨Z1358,(R Z5419 u91 91),Z1358,Z1358⟩,⟨(R u112 Z2386 112),(R Z6489 u64 64),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3380,(R Z7141 u46 46),Z3380,Z3380⟩⟩,⟨⟨Z859,(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),Z859,Z859⟩,⟨(R u32 Z1623 32),Z5662,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2665,(R Z6678 u111 111),Z2665,Z2665⟩,⟨Z3591,Z7398,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R Z7410 u64 64),(R u1 Z7 1)⟩,⟨Z887,(R (R (R Z4895 u60 60) u78 78) u124 124),Z887,Z887⟩,⟨Z1659,(R Z5682 u109 109),Z1659,Z1659⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z6694 u46 46),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u68 Z170 68),Z3809,(R (R Z7565 u64 64) u111 111),(R u68 Z170 68)⟩,⟨(R u117 Z1062 117),(R Z5031 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),Z5923,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2846 117),(R Z6843 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4190,(R Z7708 u46 46),(R u68 Z371 68)⟩,⟨Z1175,Z5226,Z1175,Z1175⟩,⟨(R Z2159 u46 46),(R Z6218 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3015 57),Z7002,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4750 u78 78),Z7810,(R u68 Z590 68)⟩,⟨(R u32 Z1395 32),(R Z5425 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2413,(R Z6494 u30 30),Z2413,Z2413⟩,⟨Z3390,(R Z7155 u111 111),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R Z7441 u111 111),(R u65 Z25 65)⟩,⟨Z915,Z4925,Z915,Z915⟩,⟨Z1743,(R (R Z5722 u60 60) u124 124),Z1743,Z1743⟩,⟨(R u53 Z2732 53),Z6739,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z238,Z3877,(R Z7604 u64 64),Z238⟩,⟨Z1105,(R (R Z5070 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1955,(R Z6018 u111 111),Z1955,Z1955⟩,⟨(R u57 Z2914 57),(R (R Z6878 u46 46) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z453,(R (R (R Z4357 u60 60) u91 91) u124 124),(R (R Z7731 u64 64) u111 111),Z453⟩,⟨(R u120 Z1224 120),Z5283,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2184,Z6330,Z2184,Z2184⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7030 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z705,(R Z4793 u78 78),(R (R Z7836 u64 64) u104 104),Z705⟩,⟨Z1484,(R Z5463 u91 91),Z1484,Z1484⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6541 u30 30),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3452,(R Z7201 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3713,(R Z7468 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z968 u91 91),(R (R (R Z4963 u60 60) u91 91) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1790,(R Z5767 u109 109),Z1790,Z1790⟩,⟨(R u117 Z2751 117),Z6780,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,(R Z3988 u78 78),(R Z7643 u30 30),Z281⟩,⟨Z1125,Z5136,Z1125,Z1125⟩,⟨Z1995,Z6082,Z1995,Z1995⟩,⟨(R u121 Z2934 121),Z6934,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z514,(R (R Z4577 u60 60) u124 124),(R (R Z7759 u30 30) u46 46),Z514⟩,⟨(R Z1313 u30 30),(R Z5326 u91 91),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2225,Z6394,Z2225,Z2225⟩,⟨Z3255,(R Z7076 u104 104),Z3255,Z3255⟩⟩,⟨⟨Z724,(R (R Z4818 u78 78) u109 109),Z724,Z724⟩,⟨(R u32 Z1555 32),Z5521,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2581,(R (R Z6568 u30 30) u64 64),Z2581,Z2581⟩,⟨Z3501,(R Z7242 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3778,(R Z7502 u30 30),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),Z5000,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),(R (R (R Z5829 u60 60) u109 109) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2788 117),(R Z6808 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z332,(R (R Z4109 u60 60) u124 124),(R (R Z7675 u104 104) u111 111),Z332⟩,⟨Z1154,Z5186,Z1154,Z1154⟩,⟨Z2083,(R Z6156 u46 46),Z2083,Z2083⟩,⟨(R u57 Z2954 57),(R Z6972 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4698 u60 60) u124 124),(R (R Z7784 u104 104) u111 111),(R u4 Z554 4)⟩,⟨Z1335,(R (R Z5387 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u112 Z2269 112),(R Z6453 u30 30),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3339,(R Z7118 u30 30),Z3339,Z3339⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4859 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1594,(R (R (R Z5563 u60 60) u109 109) u124 124),Z1594,Z1594⟩,⟨Z2634,Z6634,Z2634,Z2634⟩,⟨Z3566,(R Z7275 u111 111),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z7419 u46 46),(R u1 Z12 1)⟩,⟨Z892,(R Z4903 u78 78),Z892,Z892⟩,⟨(R u65 Z1698 65),(R (R Z5695 u60 60) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2698 120),Z6716,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z174 68),Z3835,Z7576,(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),(R (R Z5044 u60 60) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),Z5974,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2892 120),(R Z6852 u46 46),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z387,(R (R Z4242 u60 60) u124 124),Z7713,Z387⟩,⟨Z1179,Z5234,Z1179,Z1179⟩,⟨Z2167,(R Z6230 u64 64),Z2167,Z2167⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7008 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u13 Z609 13),(R Z4758 u78 78),(R (R Z7816 u64 64) u111 111),(R u13 Z609 13)⟩,⟨(R Z1418 u60 60),(R Z5443 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2417,(R Z6510 u104 104),Z2417,Z2417⟩,⟨Z3417,(R Z7163 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R Z7448 u30 30),(R u65 Z31 65)⟩,⟨Z935,(R (R Z4934 u60 60) u124 124),Z935,Z935⟩,⟨Z1755,(R Z5730 u109 109),Z1755,Z1755⟩,⟨(R u117 Z2738 117),(R Z6744 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z249,Z3881,(R (R Z7622 u64 64) u104 104),Z249⟩,⟨Z1113,(R (R Z5094 u91 91) u109 109),Z1113,Z1113⟩,⟨Z1968,Z6034,Z1968,Z1968⟩,⟨(R u57 Z2919 57),Z6890,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z464,Z4398,(R (R Z7738 u30 30) u111 111),Z464⟩,⟨(R u57 Z1242 57),(R Z5290 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2188,(R Z6340 u111 111),Z2188,Z2188⟩,⟨Z3203,(R Z7036 u64 64),Z3203,Z3203⟩⟩,⟨⟨(R u13 Z709 13),(R (R Z4801 u78 78) u91 91),(R (R Z7840 u104 104) u111 111),(R u13 Z709 13)⟩,⟨(R Z1498 u77 77),(R Z5476 u91 91),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2507,(R Z6550 u30 30),Z2507,Z2507⟩,⟨Z3458,Z7220,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3729,(R (R Z7475 u46 46) u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),Z4968,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1799,Z5788,Z1799,Z1799⟩,⟨(R u53 Z2760 53),Z6784,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z303,(R Z4012 u78 78),(R Z7647 u30 30),Z303⟩,⟨Z1129,Z5147,Z1129,Z1129⟩,⟨Z2022,(R Z6100 u64 64),Z2022,Z2022⟩,⟨(R u121 Z2938 121),Z6939,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z519,(R (R Z4609 u60 60) u124 124),(R (R Z7764 u30 30) u46 46),Z519⟩,⟨Z1317,Z5339,Z1317,Z1317⟩,⟨(R Z2237 u111 111),(R Z6409 u30 30),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3263 u111 111),Z7080,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z739,(R Z4839 u78 78),Z739,Z739⟩,⟨(R u32 Z1559 32),Z5530,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2599,(R Z6588 u46 46),Z2599,Z2599⟩,⟨Z3527,(R Z7247 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3786,(R Z7511 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R (R Z5009 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),(R (R (R Z5836 u60 60) u109 109) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2818 53),(R Z6819 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4113,(R (R Z7684 u46 46) u64 64),(R u4 Z339 4)⟩,⟨Z1158,Z5198,Z1158,Z1158⟩,⟨(R u121 Z2112 121),Z6174,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2978 121),(R Z6981 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4723 u60 60) u124 124),(R Z7790 u64 64),(R u4 Z561 4)⟩,⟨Z1339,(R Z5396 u109 109),Z1339,Z1339⟩,⟨(R u112 Z2279 112),Z6462,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3353,(R Z7125 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4868 u78 78) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5576,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2647,(R Z6650 u64 64),Z2647,Z2647⟩,⟨Z3575,(R Z7283 u46 46),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,(R Z7428 u104 104),(R u1 Z16 1)⟩,⟨Z899,Z4912,Z899,Z899⟩,⟨Z1723,Z5707,Z1723,Z1723⟩,⟨(R Z2716 u124 124),(R Z6727 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u13 (R u1 Z186 1) 13),Z3854,Z7580,(R u13 (R u1 Z186 1) 13)⟩,⟨Z1088,Z5049,Z1088,Z1088⟩,⟨(R Z1919 u109 109),(R Z5990 u30 30),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 Z2900 120),(R Z6862 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4282 u109 109),(R (R Z7719 u46 46) u104 104),(R u65 Z415 65)⟩,⟨(R u32 Z1184 32),Z5259,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2176,Z6306,Z2176,Z2176⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7015 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u13 Z622 13),(R (R (R Z4765 u60 60) u78 78) u124 124),(R (R Z7822 u64 64) u104 104),(R u13 Z622 13)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5452 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2421,(R Z6522 u111 111),Z2421,Z2421⟩,⟨Z3424,(R (R Z7169 u46 46) u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3690,(R Z7457 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z942,(R (R Z4949 u60 60) u124 124),Z942,Z942⟩,⟨Z1763,Z5742,Z1763,Z1763⟩,⟨(R u117 Z2742 117),Z6749,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z257,Z3885,(R Z7633 u30 30),Z257⟩,⟨Z1117,Z5106,Z1117,Z1117⟩,⟨(R Z1972 u104 104),Z6054,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2926 57),(R Z6900 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z482,(R (R Z4412 u60 60) u124 124),(R (R Z7744 u30 30) u46 46),Z482⟩,⟨(R u121 Z1271 121),(R (R Z5304 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,Z6354,Z2198,Z2198⟩,⟨Z3209,(R Z7049 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z715,(R (R (R Z4805 u78 78) u91 91) u109 109),(R (R Z7847 u64 64) u111 111),Z715⟩,⟨Z1535,(R (R Z5483 u91 91) u109 109),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6557 u30 30) u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3472,(R Z7228 u30 30),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3737,(R Z7480 u111 111),(R u4 Z144 4)⟩,⟨(R u4 Z984 4),Z4973,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1808,(R (R Z5804 u60 60) u124 124),Z1808,Z1808⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6790 u111 111),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z316,(R Z4031 u78 78),(R (R Z7651 u30 30) u64 64),Z316⟩,⟨Z1135,Z5163,Z1135,Z1135⟩,⟨(R (R Z2028 u104 104) u111 111),Z6126,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z2942 121),(R Z6945 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4637 u60 60) u109 109) u124 124),(R (R Z7768 u30 30) u64 64),(R Z540 u91 91)⟩,⟨Z1325,Z5364,Z1325,Z1325⟩,⟨(R Z2241 u111 111),Z6422,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u120 (R u112 Z3304 112) 120),(R Z7091 u46 46),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R Z4847 u78 78),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨(R u32 Z1563 32),(R (R Z5539 u60 60) u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2606,Z6602,Z2606,Z2606⟩,⟨Z3534,(R (R Z7254 u30 30) u111 111),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3793,(R Z7519 u111 111),(R u68 Z162 68)⟩,⟨Z1023,Z5015,Z1023,Z1023⟩,⟨(R u4 Z1838 4),(R (R Z5861 u60 60) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2822 53),(R Z6829 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4143,(R Z7692 u30 30),(R u4 Z346 4)⟩,⟨Z1163,(R Z5213 u91 91),Z1163,Z1163⟩,⟨(R u121 Z2125 121),(R Z6193 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2982 121),(R Z6986 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4727 u60 60) u124 124),(R (R Z7795 u64 64) u111 111),(R u68 Z574 68)⟩,⟨Z1347,(R (R Z5415 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u13 Z2310 13),(R Z6480 u46 46),(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3373,(R (R Z7133 u30 30) u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),(R Z4874 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1611 32),Z5586,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2659,(R Z6666 u104 104),Z2659,Z2659⟩,⟨Z3585,(R (R Z7289 u46 46) u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z7435,(R u65 Z21 65)⟩,⟨Z908,Z4919,Z908,Z908⟩,⟨Z1735,Z5716,Z1735,Z1735⟩,⟨(R u53 Z2725 53),Z6735,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3873,(R (R Z7593 u30 30) u46 46),(R u65 Z213 65)⟩,⟨(R Z1101 u30 30),Z5056,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1937,(R Z6006 u104 104),Z1937,Z1937⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R Z6873 u64 64) u104 104),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4303 u60 60) u124 124),(R Z7724 u111 111),(R u65 Z428 65)⟩,⟨(R u120 Z1212 120),(R (R Z5274 u60 60) u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2180,Z6316,Z2180,Z2180⟩,⟨Z3158,(R Z7021 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u13 Z654 13),(R Z4779 u78 78),(R (R Z7829 u46 46) u64 64),(R u13 Z654 13)⟩,⟨(R Z1469 u30 30),(R (R Z5456 u91 91) u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2496 112),(R Z6533 u30 30),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3430,(R Z7192 u30 30),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3696,Z7463,(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,(R Z4955 u91 91),Z956,Z956⟩,⟨Z1782,(R (R Z5751 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u117 Z2747 117),Z6755,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3976 u78 78),(R Z7639 u46 46),(R Z276 u78 78)⟩,⟨Z1121,Z5114,Z1121,Z1121⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R u121 Z2930 121),(R Z6907 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4503 u60 60) u124 124),(R (R Z7753 u30 30) u64 64),(R Z491 u78 78)⟩,⟨Z1302,(R (R Z5311 u60 60) u124 124),Z1302,Z1302⟩,⟨Z2217,Z6370,Z2217,Z2217⟩,⟨(R Z3234 u64 64),Z7070,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u13 Z719 13),(R (R Z4812 u78 78) u91 91),(R u13 Z719 13),(R u13 Z719 13)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5500 u60 60) u91 91) u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6562 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,(R Z7238 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3754,(R (R Z7487 u64 64) u111 111),(R u4 Z149 4)⟩,⟨(R u4 Z990 4),Z4991,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1816,(R (R Z5814 u60 60) u124 124),Z1816,Z1816⟩,⟨(R u117 Z2784 117),Z6798,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z327,(R (R (R Z4040 u60 60) u78 78) u124 124),(R Z7666 u64 64),Z327⟩,⟨Z1146,(R Z5171 u109 109),Z1146,Z1146⟩,⟨(R Z2053 u56 56),Z6142,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2946,Z6960,Z2946,Z2946⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4682 u60 60) u124 124),(R Z7776 u104 104),(R Z545 u91 91)⟩,⟨Z1329,Z5372,Z1329,Z1329⟩,⟨(R (R Z2265 u48 48) u60 60),(R Z6438 u111 111),(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨Z3325,(R Z7108 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u32 Z761 32),(R (R Z4851 u78 78) u109 109),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1571,Z5550,Z1571,Z1571⟩,⟨Z2610,(R Z6618 u111 111),Z2610,Z2610⟩,⟨Z3545,(R Z7264 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3801,(R (R Z7530 u30 30) u64 64),(R u68 Z166 68)⟩,⟨(R u117 Z1053 117),Z5023,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),Z5868,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6835 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z353 4),Z4170,(R Z7701 u46 46),(R u4 Z353 4)⟩,⟨Z1169,(R Z5220 u91 91),Z1169,Z1169⟩,⟨Z2145,Z6202,Z2145,Z2145⟩,⟨(R u57 Z3011 57),(R Z6991 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4740 u78 78),Z7801,(R u68 Z583 68)⟩,⟨Z1363,(R Z5420 u91 91),Z1363,Z1363⟩,⟨(R u112 Z2388 112),(R Z6490 u64 64),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3382,(R Z7142 u111 111),Z3382,Z3382⟩⟩,⟨⟨Z864,(R (R Z4881 u78 78) u109 109),Z864,Z864⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z5664 u109 109),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2666,Z6682,Z2666,Z2666⟩,⟨Z3593,Z7399,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,Z7411,(R u1 Z8 1)⟩,⟨Z888,(R Z4897 u78 78),Z888,Z888⟩,⟨(R u1 Z1663 1),(R (R (R Z5684 u60 60) u109 109) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2692 u56 56) u60 60),(R (R Z6698 u46 46) u64 64),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u68 Z171 68),Z3823,Z7567,(R u68 Z171 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z5033 u60 60) u109 109) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),Z5958,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2847 117),(R (R Z6844 u30 30) u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4194 u91 91),(R Z7709 u111 111),(R u68 Z372 68)⟩,⟨Z1176,Z5229,Z1176,Z1176⟩,⟨(R Z2161 u46 46),(R Z6222 u111 111),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3036 121),(R Z7003 u104 104),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4753 u78 78) u91 91),(R Z7811 u64 64),(R u68 Z592 68)⟩,⟨Z1396,(R (R (R Z5428 u60 60) u91 91) u124 124),Z1396,Z1396⟩,⟨Z2414,Z6498,Z2414,Z2414⟩,⟨Z3412,(R (R Z7159 u46 46) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3671,(R Z7443 u64 64),(R u65 Z28 65)⟩,⟨Z916,Z4926,Z916,Z916⟩,⟨Z1744,Z5723,Z1744,Z1744⟩,⟨(R u53 Z2735 53),Z6740,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z242,Z3878,(R Z7608 u46 46),Z242⟩,⟨Z1107,Z5071,Z1107,Z1107⟩,⟨Z1957,Z6022,Z1957,Z1957⟩,⟨(R u57 Z2916 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z459,(R (R (R Z4358 u60 60) u91 91) u124 124),(R (R Z7735 u30 30) u104 104),Z459⟩,⟨(R Z1229 u96 96),Z5284,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2185,(R Z6334 u46 46),Z2185,Z2185⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7031 u46 46) u111 111),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u13 Z706 13),(R (R (R Z4796 u60 60) u78 78) u124 124),(R (R (R Z7837 u46 46) u104 104) u111 111),(R u13 Z706 13)⟩,⟨Z1495,(R Z5464 u91 91),Z1495,Z1495⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R Z6545 u30 30) u104 104),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3454,(R Z7211 u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3725,(R Z7470 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z969 u91 91),(R Z4964 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1793,(R (R Z5776 u60 60) u124 124),Z1793,Z1793⟩,⟨(R u117 Z2752 117),Z6781,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z290,(R (R Z3992 u78 78) u91 91),(R Z7644 u30 30),Z290⟩,⟨Z1126,Z5139,Z1126,Z1126⟩,⟨Z1998,(R Z6086 u46 46),Z1998,Z1998⟩,⟨(R u121 Z2935 121),Z6935,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z515,(R (R Z4578 u60 60) u124 124),(R (R Z7760 u30 30) u111 111),Z515⟩,⟨(R Z1314 u30 30),Z5329,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2230,(R Z6398 u64 64),Z2230,Z2230⟩,⟨(R Z3258 u111 111),Z7077,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z725,(R (R (R Z4823 u60 60) u78 78) u124 124),Z725,Z725⟩,⟨(R u32 Z1556 32),Z5523,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2582,Z6570,Z2582,Z2582⟩,⟨Z3503,Z7243,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3780,(R Z7506 u104 104),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),Z5001,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),(R Z5830 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2789 117),Z6809,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z333,(R (R Z4110 u60 60) u124 124),(R (R Z7677 u64 64) u104 104),Z333⟩,⟨Z1155,(R (R Z5190 u60 60) u124 124),Z1155,Z1155⟩,⟨(R u57 Z2086 57),(R Z6158 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2955 57),Z6975,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4699 u60 60) u124 124),(R (R Z7786 u64 64) u104 104),(R u4 Z555 4)⟩,⟨Z1336,Z5388,Z1336,Z1336⟩,⟨Z2270,(R Z6454 u30 30),Z2270,Z2270⟩,⟨Z3341,(R Z7122 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z811,(R Z4863 u78 78),Z811,Z811⟩,⟨Z1595,(R Z5564 u109 109),Z1595,Z1595⟩,⟨Z2635,(R Z6638 u46 46),Z2635,Z2635⟩,⟨Z3568,(R (R Z7279 u46 46) u104 104),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R Z7422 u64 64),(R u1 Z13 1)⟩,⟨Z894,Z4904,Z894,Z894⟩,⟨(R u65 Z1700 65),Z5700,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2699 120),Z6720,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z175,Z3837,(R Z7577 u64 64),Z175⟩,⟨Z1070,Z5045,Z1070,Z1070⟩,⟨(R u117 Z1907 117),Z5978,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2894 120),(R Z6853 u111 111),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4254 u91 91),(R Z7714 u46 46),(R u1 Z389 1)⟩,⟨Z1180,Z5253,Z1180,Z1180⟩,⟨Z2169,Z6294,Z2169,Z2169⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7009,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u13 Z615 13),(R Z4759 u78 78),(R Z7818 u104 104),(R u13 Z615 13)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5446 u91 91) u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2418,Z6514,Z2418,Z2418⟩,⟨Z3418,(R Z7164 u111 111),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3679,(R (R Z7449 u30 30) u46 46),(R u65 Z32 65)⟩,⟨Z938,Z4935,Z938,Z938⟩,⟨Z1760,(R Z5731 u109 109),Z1760,Z1760⟩,⟨(R u117 Z2739 117),(R Z6745 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z250,Z3882,(R Z7623 u46 46),Z250⟩,⟨Z1114,(R (R (R Z5099 u60 60) u91 91) u124 124),Z1114,Z1114⟩,⟨Z1969,Z6042,Z1969,Z1969⟩,⟨(R u57 Z2920 57),(R Z6891 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z466,(R (R Z4409 u60 60) u124 124),(R (R Z7740 u30 30) u64 64),Z466⟩,⟨(R u57 Z1248 57),(R Z5291 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6342,Z2189,Z2189⟩,⟨Z3205,Z7038,Z3205,Z3205⟩⟩,⟨⟨Z710,(R (R Z4802 u78 78) u91 91),(R (R (R Z7841 u64 64) u104 104) u111 111),Z710⟩,⟨(R Z1499 u77 77),(R (R (R Z5478 u60 60) u91 91) u124 124),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6553 u30 30) u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3469,(R Z7223 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3732,(R (R Z7476 u104 104) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),Z4969,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1802,(R (R (R Z5793 u60 60) u109 109) u124 124),Z1802,Z1802⟩,⟨(R u53 Z2761 53),(R Z6787 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z306,(R (R Z4018 u78 78) u109 109),(R (R Z7648 u30 30) u46 46),Z306⟩,⟨Z1130,(R Z5149 u109 109),Z1130,Z1130⟩,⟨(R (R Z2024 u104 104) u111 111),Z6110,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z2939 121),(R Z6940 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z523,(R (R Z4610 u60 60) u124 124),(R (R (R Z7765 u30 30) u46 46) u64 64),Z523⟩,⟨Z1319,(R Z5355 u109 109),Z1319,Z1319⟩,⟨(R Z2238 u111 111),(R Z6410 u30 30),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u120 Z3292 120),(R Z7081 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z748,(R (R Z4841 u78 78) u109 109),Z748,Z748⟩,⟨(R u32 Z1560 32),Z5532,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2600,(R Z6592 u111 111),Z2600,Z2600⟩,⟨Z3528,(R Z7248 u30 30),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3787,Z7514,(R u68 Z159 68)⟩,⟨(R u68 Z1015 68),Z5010,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),(R Z5837 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2819 53),(R Z6823 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4122,(R (R Z7686 u64 64) u111 111),(R u4 Z340 4)⟩,⟨Z1160,(R (R Z5205 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u121 Z2117 121),Z6182,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2979 121),(R Z6982 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4724 u60 60) u124 124),(R (R Z7791 u46 46) u111 111),(R u4 Z563 4)⟩,⟨Z1340,(R (R Z5405 u60 60) u124 124),Z1340,Z1340⟩,⟨(R u112 Z2281 112),Z6466,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3355,(R Z7127 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z825 1),(R Z4870 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5578 u60 60) u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2648,(R Z6654 u104 104),Z2648,Z2648⟩,⟨Z3577,(R Z7284 u111 111),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3639,(R Z7430 u46 46),(R u1 Z17 1)⟩,⟨Z901,(R Z4913 u109 109),Z901,Z901⟩,⟨Z1726,Z5708,Z1726,Z1726⟩,⟨(R u53 Z2721 53),(R Z6730 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3861,(R Z7584 u46 46),(R u65 Z202 65)⟩,⟨(R Z1097 u30 30),Z5050,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1924,Z5994,Z1924,Z1924⟩,⟨(R u120 Z2903 120),(R Z6865 u46 46),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4290,(R (R Z7720 u104 104) u111 111),(R u65 Z421 65)⟩,⟨(R Z1205 u56 56),(R (R Z5265 u60 60) u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2177,(R Z6309 u30 30),Z2177,Z2177⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7018 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u13 Z623 13),(R Z4766 u78 78),(R Z7824 u111 111),(R u13 Z623 13)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5453 u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2426 u48 48),Z6526,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3425,(R (R Z7171 u64 64) u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3691,(R Z7458 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z944,Z4951,Z944,Z944⟩,⟨Z1764,(R (R Z5744 u60 60) u124 124),Z1764,Z1764⟩,⟨(R u117 Z2743 117),Z6751,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z264,Z3886,Z7634,Z264⟩,⟨Z1118,(R Z5107 u109 109),Z1118,Z1118⟩,⟨(R Z1973 u104 104),Z6058,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2927 57),Z6902,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4491,(R (R Z7745 u30 30) u111 111),(R Z487 u78 78)⟩,⟨(R u121 Z1279 121),Z5305,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2202,Z6358,Z2202,Z2202⟩,⟨Z3211,(R Z7052 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u13 Z716 13),(R (R Z4808 u78 78) u91 91),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u13 Z716 13)⟩,⟨Z1544,(R (R (R (R Z5485 u60 60) u91 91) u109 109) u124 124),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6558 u30 30) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3475,(R Z7234 u46 46),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3738,Z7481,(R u4 Z145 4)⟩,⟨(R u4 Z986 4),(R (R Z4976 u60 60) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1813,Z5805,Z1813,Z1813⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6791,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z317,(R (R (R Z4037 u60 60) u78 78) u124 124),(R Z7656 u46 46),Z317⟩,⟨Z1136,Z5164,Z1136,Z1136⟩,⟨(R Z2029 u111 111),(R Z6129 u30 30),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2943 121),Z6952,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z541,(R (R (R Z4638 u60 60) u109 109) u124 124),(R Z7772 u46 46),Z541⟩,⟨Z1326,(R Z5365 u109 109),Z1326,Z1326⟩,⟨Z2242,(R Z6426 u104 104),Z2242,Z2242⟩,⟨Z3317,(R Z7094 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z756 u111 111),(R Z4848 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1564,Z5540,Z1564,Z1564⟩,⟨Z2607,(R Z6606 u104 104),Z2607,Z2607⟩,⟨Z3538,(R (R Z7256 u30 30) u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3797,Z7520,(R u68 Z163 68)⟩,⟨(R u53 Z1027 53),(R (R Z5018 u60 60) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),Z5862,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6831,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z347 4),Z4150,(R (R Z7693 u30 30) u46 46),(R u4 Z347 4)⟩,⟨Z1164,(R (R Z5214 u91 91) u109 109),Z1164,Z1164⟩,⟨(R Z2131 u109 109),(R Z6194 u30 30),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z2998 u124 124),Z6987,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4736 u78 78) u91 91),(R Z7797 u104 104),(R u68 Z577 68)⟩,⟨Z1349,(R (R Z5416 u60 60) u124 124),Z1349,Z1349⟩,⟨(R Z2316 u46 46),(R Z6482 u111 111),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3375,(R (R Z7134 u30 30) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z849 65),(R Z4875 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1612 32),(R (R Z5660 u60 60) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2660,(R (R Z6670 u64 64) u104 104),Z2660,Z2660⟩,⟨Z3586,(R Z7290 u111 111),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R Z7438 u104 104),(R u65 Z22 65)⟩,⟨Z911,Z4920,Z911,Z911⟩,⟨Z1736,(R Z5717 u109 109),Z1736,Z1736⟩,⟨(R u53 Z2726 53),Z6736,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3874,(R Z7595 u30 30),(R u65 Z214 65)⟩,⟨(R Z1102 u30 30),(R Z5058 u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1940,Z6010,Z1940,Z1940⟩,⟨(R u120 (R Z2909 u104 104) 120),(R Z6874 u46 46),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R Z436 u77 77),Z4310,(R Z7726 u64 64),(R Z436 u77 77)⟩,⟨(R u120 Z1215 120),Z5276,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2181,Z6318,Z2181,Z2181⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7023 u46 46) u104 104),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u13 Z657 13),(R (R (R Z4781 u60 60) u78 78) u124 124),(R (R Z7831 u64 64) u111 111),(R u13 Z657 13)⟩,⟨Z1474,(R Z5459 u91 91),Z1474,Z1474⟩,⟨(R u112 Z2499 112),(R Z6534 u30 30),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3441,Z7193,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3707,(R Z7464 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z964 u91 91),(R Z4957 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1787,Z5752,Z1787,Z1787⟩,⟨(R u117 Z2748 117),(R Z6760 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z277,(R Z3982 u78 78),(R Z7640 u111 111),Z277⟩,⟨Z1122,(R Z5130 u109 109),Z1122,Z1122⟩,⟨Z1982,Z6070,Z1982,Z1982⟩,⟨(R u121 Z2931 121),(R Z6913 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4541 u60 60) u124 124),(R (R (R Z7755 u30 30) u46 46) u104 104),(R Z492 u78 78)⟩,⟨Z1304,Z5312,Z1304,Z1304⟩,⟨Z2219,Z6382,Z2219,Z2219⟩,⟨(R Z3235 u64 64),Z7071,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u13 Z720 13),(R Z4814 u78 78),(R u13 Z720 13),(R u13 Z720 13)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5502 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2560,(R (R Z6565 u30 30) u64 64),Z2560,Z2560⟩,⟨Z3493,Z7239,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3756,Z7490,(R u4 Z150 4)⟩,⟨(R u68 Z999 68),Z4993,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1817,(R (R Z5815 u60 60) u124 124),Z1817,Z1817⟩,⟨(R u117 Z2785 117),(R Z6802 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z328,(R Z4092 u109 109),(R Z7670 u111 111),Z328⟩,⟨Z1150,(R (R Z5180 u60 60) u124 124),Z1150,Z1150⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6146 u104 104),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z2951 57),Z6964,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z546,(R (R Z4683 u60 60) u124 124),(R Z7779 u111 111),Z546⟩,⟨Z1330,Z5373,Z1330,Z1330⟩,⟨(R Z2266 u60 60),Z6442,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3331,(R Z7112 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R Z780 u48 48),(R (R (R Z4856 u60 60) u78 78) u124 124),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1572,(R (R Z5556 u60 60) u124 124),Z1572,Z1572⟩,⟨Z2611,Z6622,Z2611,Z2611⟩,⟨Z3547,(R Z7268 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3803,(R Z7535 u46 46),(R u68 Z167 68)⟩,⟨(R u117 Z1056 117),(R (R Z5026 u60 60) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),(R (R Z5872 u60 60) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2843 117),(R Z6836 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4177 u60 60) u124 124),(R Z7702 u111 111),(R u68 Z361 68)⟩,⟨Z1172,(R Z5221 u91 91),Z1172,Z1172⟩,⟨Z2151,Z6206,Z2151,Z2151⟩,⟨(R u57 Z3012 57),(R Z6992 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4742 u78 78),(R Z7803 u104 104),(R u68 Z586 68)⟩,⟨Z1364,(R Z5421 u91 91),Z1364,Z1364⟩,⟨Z2391,(R Z6491 u64 64),Z2391,Z2391⟩,⟨Z3384,(R Z7144 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z877,(R (R Z4882 u78 78) u109 109),Z877,Z877⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5669 u60 60) u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2669,(R Z6686 u64 64),Z2669,Z2669⟩,⟨Z3594,(R Z7401 u30 30),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,Z7412,(R u1 Z9 1)⟩,⟨Z889,(R (R (R Z4901 u60 60) u78 78) u124 124),Z889,Z889⟩,⟨(R u65 Z1689 65),(R Z5685 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2693 120),(R (R Z6706 u64 64) u111 111),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z172 68),Z3830,(R Z7568 u30 30),(R u68 Z172 68)⟩,⟨(R u117 Z1065 117),(R Z5034 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),Z5962,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2848 117),(R (R Z6845 u30 30) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4198,(R Z7711 u64 64),(R u68 Z377 68)⟩,⟨Z1177,(R (R Z5232 u60 60) u124 124),Z1177,Z1177⟩,⟨Z2164,(R Z6224 u111 111),Z2164,Z2164⟩,⟨(R u121 Z3037 121),(R Z7005 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u13 Z602 13),(R Z4756 u78 78),(R (R Z7812 u46 46) u111 111),(R u13 Z602 13)⟩,⟨(R u32 Z1399 32),(R Z5429 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2415,Z6502,Z2415,Z2415⟩,⟨Z3413,(R (R Z7160 u104 104) u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3674,(R Z7444 u30 30),(R u65 Z29 65)⟩,⟨Z917,Z4928,Z917,Z917⟩,⟨Z1749,Z5724,Z1749,Z1749⟩,⟨(R u53 Z2736 53),(R Z6742 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z244,Z3879,(R Z7609 u111 111),Z244⟩,⟨Z1108,Z5072,Z1108,Z1108⟩,⟨Z1959,(R Z6026 u64 64),Z1959,Z1959⟩,⟨(R u57 Z2917 57),(R (R Z6882 u64 64) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z461,(R (R (R Z4359 u60 60) u91 91) u124 124),(R Z7736 u30 30),Z461⟩,⟨Z1235,(R Z5287 u109 109),Z1235,Z1235⟩,⟨Z2186,(R Z6336 u46 46),Z2186,Z2186⟩,⟨Z3199,(R (R Z7033 u46 46) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u13 Z707 13),(R Z4798 u78 78),(R (R Z7838 u46 46) u104 104),(R u13 Z707 13)⟩,⟨(R Z1496 u77 77),(R (R (R Z5470 u60 60) u91 91) u124 124),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R (R Z6546 u30 30) u104 104),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3455,(R Z7212 u111 111),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3726,(R Z7471 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R Z4965 u91 91),Z970,Z970⟩,⟨Z1796,(R (R Z5786 u60 60) u124 124),Z1796,Z1796⟩,⟨(R u53 Z2758 53),Z6782,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z301,(R Z4004 u78 78),(R Z7645 u30 30),Z301⟩,⟨Z1127,(R (R Z5145 u60 60) u124 124),Z1127,Z1127⟩,⟨Z2003,(R Z6090 u111 111),Z2003,Z2003⟩,⟨(R u121 Z2936 121),(R Z6936 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z517,(R (R Z4579 u60 60) u124 124),(R (R Z7762 u30 30) u64 64),Z517⟩,⟨Z1315,Z5331,Z1315,Z1315⟩,⟨Z2235,Z6402,Z2235,Z2235⟩,⟨(R Z3260 u111 111),(R Z7078 u46 46),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z736,(R Z4824 u78 78),Z736,Z736⟩,⟨(R u32 Z1557 32),(R Z5524 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2585,(R Z6578 u104 104),Z2585,Z2585⟩,⟨Z3505,(R Z7244 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3782,(R Z7508 u46 46),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),Z5003,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),(R Z5831 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2806,(R Z6814 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z334,(R (R Z4111 u60 60) u124 124),(R Z7681 u64 64),Z334⟩,⟨Z1156,(R (R Z5191 u60 60) u124 124),Z1156,Z1156⟩,⟨(R u57 Z2089 57),Z6162,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2956 57),(R Z6976 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4721 u60 60) u124 124),(R Z7787 u46 46),(R u4 Z557 4)⟩,⟨Z1337,Z5389,Z1337,Z1337⟩,⟨(R u112 Z2273 112),(R Z6455 u30 30),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3351,Z7123,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4865 u60 60) u78 78) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1599,(R Z5565 u109 109),Z1599,Z1599⟩,⟨Z2639,(R Z6642 u111 111),Z2639,Z2639⟩,⟨Z3570,(R (R Z7280 u104 104) u111 111),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z7423,(R u1 Z14 1)⟩,⟨Z895,Z4907,Z895,Z895⟩,⟨Z1706,(R (R Z5705 u60 60) u124 124),Z1706,Z1706⟩,⟨(R u120 Z2704 120),(R Z6721 u30 30),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u1 Z176 1),Z3839,(R Z7578 u30 30),(R u1 Z176 1)⟩,⟨Z1076,Z5046,Z1076,Z1076⟩,⟨(R u117 Z1909 117),Z5986,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2896 120),(R Z6855 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u13 (R u1 Z392 1) 13),Z4274,(R Z7715 u111 111),(R u13 (R u1 Z392 1) 13)⟩,⟨Z1181,Z5256,Z1181,Z1181⟩,⟨Z2173,Z6298,Z2173,Z2173⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7010 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u13 Z620 13),(R (R Z4760 u78 78) u109 109),(R (R Z7819 u46 46) u104 104),(R u13 Z620 13)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5449 u91 91),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2419,(R Z6518 u46 46),Z2419,Z2419⟩,⟨Z3420,(R (R Z7167 u46 46) u111 111),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3684,(R (R Z7450 u30 30) u111 111),(R u65 Z33 65)⟩,⟨Z940,Z4936,Z940,Z940⟩,⟨Z1761,(R (R Z5740 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u117 Z2740 117),Z6746,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z251,Z3883,(R (R Z7629 u46 46) u64 64),Z251⟩,⟨Z1115,(R Z5101 u91 91),Z1115,Z1115⟩,⟨Z1970,Z6046,Z1970,Z1970⟩,⟨(R u57 Z2921 57),(R Z6897 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z469,(R (R Z4410 u60 60) u124 124),(R (R Z7742 u30 30) u104 104),Z469⟩,⟨(R u121 Z1268 121),(R (R Z5300 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,(R Z6346 u64 64),Z2194,Z2194⟩,⟨Z3206,Z7042,Z3206,Z3206⟩⟩,⟨⟨Z712,(R (R Z4803 u78 78) u91 91),(R (R Z7843 u46 46) u111 111),Z712⟩,⟨Z1531,(R Z5479 u91 91),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6554 u30 30) u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3470,(R Z7224 u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3733,(R Z7477 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),Z4970,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1803,(R Z5794 u109 109),Z1803,Z1803⟩,⟨(R u53 Z2762 53),Z6788,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z307,(R Z4026 u78 78),(R (R Z7649 u30 30) u111 111),Z307⟩,⟨Z1132,(R (R Z5154 u60 60) u124 124),Z1132,Z1132⟩,⟨(R Z2026 u104 104),Z6114,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2940 121),(R Z6942 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z526,(R (R Z4612 u60 60) u124 124),(R (R Z7766 u30 30) u111 111),Z526⟩,⟨Z1320,(R (R Z5360 u60 60) u124 124),Z1320,Z1320⟩,⟨Z2239,Z6414,Z2239,Z2239⟩,⟨(R u112 Z3293 112),(R Z7085 u30 30),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R Z4844 u78 78),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨(R u32 Z1561 32),Z5533,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2601,Z6594,Z2601,Z2601⟩,⟨Z3530,(R (R Z7251 u30 30) u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3789,Z7515,(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),Z5011,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),Z5856,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2820 53),(R Z6825 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4130 u91 91),(R Z7688 u30 30),(R u4 Z341 4)⟩,⟨Z1161,Z5207,Z1161,Z1161⟩,⟨(R u121 Z2119 121),Z6186,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2980 121),Z6983,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4725 u60 60) u124 124),(R Z7792 u46 46),(R u4 Z564 4)⟩,⟨Z1343,Z5407,Z1343,Z1343⟩,⟨(R Z2292 u124 124),(R Z6470 u104 104),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3357,(R Z7128 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),(R Z4871 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1603 u96 96),(R (R Z5584 u60 60) u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2649,(R (R Z6658 u46 46) u104 104),Z2649,Z2649⟩,⟨Z3579,(R Z7286 u64 64),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z7433 u64 64),(R u1 Z18 1)⟩,⟨Z903,Z4916,Z903,Z903⟩,⟨Z1729,Z5711,Z1729,Z1729⟩,⟨(R u53 Z2722 53),Z6733,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3866,Z7586,(R u65 Z207 65)⟩,⟨(R Z1098 u30 30),(R (R Z5054 u60 60) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1928,Z5998,Z1928,Z1928⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z6870 u46 46) u104 104),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4301 u60 60) u124 124),(R (R Z7722 u64 64) u104 104),(R u65 Z422 65)⟩,⟨Z1209,Z5266,Z1209,Z1209⟩,⟨Z2178,(R Z6310 u30 30),Z2178,Z2178⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7019 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u13 Z625 13),(R Z4767 u78 78),Z7825,(R u13 Z625 13)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5454 u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 Z2492 112),(R Z6529 u64 64),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3427,Z7189,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3692,(R Z7460 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z947,(R Z4952 u91 91),Z947,Z947⟩,⟨Z1765,Z5745,Z1765,Z1765⟩,⟨(R u117 Z2744 117),Z6753,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z270,(R (R Z3963 u60 60) u124 124),Z7635,Z270⟩,⟨Z1119,(R (R Z5112 u60 60) u124 124),Z1119,Z1119⟩,⟨(R Z1974 u104 104),(R Z6061 u30 30),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2928 57),Z6904,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4501 u60 60) u124 124),(R (R Z7747 u30 30) u64 64),(R Z488 u78 78)⟩,⟨(R u121 Z1280 121),Z5306,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,(R Z6361 u30 30),Z2207,Z2207⟩,⟨(R Z3232 u64 64),Z7068,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u13 Z717 13),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),(R u13 Z717 13),(R u13 Z717 13)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5487 u91 91) u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6560 u30 30) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3488,(R Z7235 u111 111),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3739,(R (R Z7483 u46 46) u111 111),(R u4 Z146 4)⟩,⟨(R u4 Z987 4),Z4977,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1814,Z5806,Z1814,Z1814⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6792 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z321,(R (R (R Z4038 u60 60) u78 78) u124 124),(R Z7659 u64 64),Z321⟩,⟨Z1137,(R (R (R Z5169 u60 60) u109 109) u124 124),Z1137,Z1137⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z6130 u30 30),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u121 Z2944 121),(R Z6955 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4647 u109 109),(R Z7773 u111 111),(R Z543 u91 91)⟩,⟨Z1327,(R (R Z5370 u60 60) u124 124),Z1327,Z1327⟩,⟨(R (R Z2263 u48 48) u60 60),(R Z6433 u46 46),(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨Z3319,(R Z7097 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R Z4849 u78 78),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1566,Z5542,Z1566,Z1566⟩,⟨Z2608,Z6610,Z2608,Z2608⟩,⟨Z3539,(R Z7261 u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3799,(R Z7521 u64 64),(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),Z5020,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R (R Z5866 u60 60) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6833 u104 104),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z351 4),Z4154,(R (R Z7694 u30 30) u111 111),(R u4 Z351 4)⟩,⟨Z1165,(R Z5217 u91 91),Z1165,Z1165⟩,⟨Z2136,(R Z6196 u30 30),Z2136,Z2136⟩,⟨Z2999,(R Z6988 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z580 68),(R Z4737 u78 78),(R Z7799 u46 46),(R u68 Z580 68)⟩,⟨Z1350,Z5417,Z1350,Z1350⟩,⟨(R u112 Z2385 112),Z6486,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3376,(R (R Z7136 u30 30) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4877 u78 78) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1614 32),Z5661,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2661,(R Z6674 u46 46),Z2661,Z2661⟩,⟨Z3589,(R (R Z7291 u64 64) u111 111),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,Z7439,(R u65 Z23 65)⟩,⟨Z913,(R Z4922 u91 91),Z913,Z913⟩,⟨Z1738,Z5719,Z1738,Z1738⟩,⟨(R u53 Z2728 53),Z6737,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z225 u77 77),Z3875,(R (R Z7596 u30 30) u64 64),(R Z225 u77 77)⟩,⟨Z1103,Z5064,Z1103,Z1103⟩,⟨(R Z1945 u46 46),(R Z6014 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R Z6875 u111 111),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z440,(R Z4314 u91 91),(R (R Z7727 u46 46) u111 111),Z440⟩,⟨(R u120 Z1218 120),Z5280,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2182,Z6322,Z2182,Z2182⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7026 u64 64) u104 104),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z663,(R Z4789 u78 78),(R (R Z7834 u104 104) u111 111),Z663⟩,⟨Z1475,(R (R (R Z5461 u60 60) u91 91) u124 124),Z1475,Z1475⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6537 u30 30),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3443,(R Z7198 u46 46),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3710,(R Z7465 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨Z966,(R (R Z4958 u91 91) u109 109),Z966,Z966⟩,⟨Z1788,(R (R Z5758 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u117 Z2749 117),(R Z6761 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z3986 u78 78),Z7641,(R Z279 u78 78)⟩,⟨Z1123,Z5132,Z1123,Z1123⟩,⟨Z1984,Z6074,Z1984,Z1984⟩,⟨(R u121 Z2932 121),(R Z6914 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z493,(R (R Z4542 u60 60) u124 124),(R (R (R Z7756 u30 30) u104 104) u111 111),Z493⟩,⟨(R Z1310 u30 30),(R Z5313 u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2223,(R Z6386 u46 46),Z2223,Z2223⟩,⟨Z3237,(R Z7072 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u13 Z721 13),(R Z4815 u78 78),(R u13 Z721 13),(R u13 Z721 13)⟩,⟨Z1553,(R (R (R Z5506 u60 60) u91 91) u124 124),Z1553,Z1553⟩,⟨Z2575,(R (R Z6566 u30 30) u64 64),Z2575,Z2575⟩,⟨Z3495,Z7240,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3763,(R Z7497 u46 46),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R Z4994 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨(R u117 Z2786 117),(R Z6803 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z329,Z4097,(R Z7672 u64 64),Z329⟩,⟨Z1151,Z5182,Z1151,Z1151⟩,⟨(R (R Z2055 u48 48) u56 56),Z6150,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2952 57),(R Z6967 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4691,(R Z7781 u64 64),(R u4 Z548 4)⟩,⟨Z1331,(R Z5374 u109 109),Z1331,Z1331⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z6446 u64 64),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3333,(R Z7114 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u112 Z791 112),(R Z4857 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1573,Z5557,Z1573,Z1573⟩,⟨Z2613,(R Z6626 u64 64),Z2613,Z2613⟩,⟨Z3550,(R Z7269 u111 111),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3805,(R Z7542 u46 46),(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),Z5027,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),Z5903,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2844 117),(R Z6838 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4178 u60 60) u124 124),(R Z7704 u64 64),(R u68 Z365 68)⟩,⟨Z1173,Z5224,Z1173,Z1173⟩,⟨Z2152,(R Z6210 u104 104),Z2152,Z2152⟩,⟨(R u57 Z3013 57),(R (R Z6997 u30 30) u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4743 u78 78) u109 109),(R (R Z7805 u104 104) u111 111),(R u68 Z587 68)⟩,⟨Z1367,(R Z5422 u91 91),Z1367,Z1367⟩,⟨(R (R Z2399 u78 78) u109 109),(R Z6492 u64 64),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3385,(R Z7148 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z882,(R (R (R Z4891 u60 60) u78 78) u124 124),Z882,Z882⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5677 u60 60) u124 124),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2670,(R (R Z6690 u46 46) u111 111),Z2670,Z2670⟩,⟨Z3595,(R Z7405 u104 104),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38307 ok38307)
