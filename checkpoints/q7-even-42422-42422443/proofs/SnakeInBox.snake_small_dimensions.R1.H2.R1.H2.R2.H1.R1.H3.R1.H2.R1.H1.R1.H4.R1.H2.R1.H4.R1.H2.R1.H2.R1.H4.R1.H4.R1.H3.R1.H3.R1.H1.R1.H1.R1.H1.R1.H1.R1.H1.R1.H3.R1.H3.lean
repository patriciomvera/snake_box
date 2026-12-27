import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s36191 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293455) (lf 8560172032700990390284) (lf 90117)) (node (lf 12013854883) (lf 17046683653) (lf 11811815472) (lf 12013854883)) (node (lf 4765294659) (lf 8265069182209072152622) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 1117024657037197396) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1384593) (lf 3547567) (lf 828743699054985236) (lf 1384593)) (node (lf 12550758539) (lf 1026916379263352860) (lf 12550758539) (lf 12550758539)) (node (lf 5167996939) (lf 9150666023434607001652) (lf 5167996939) (lf 5167996939)) (node (lf 2056395) (lf 1022424877485293588) (lf 2056395) (lf 2056395))) (node (node (lf 1543675923) (lf 3482023) (lf 104463671476246) (lf 1543675923)) (node (lf 1466419) (lf 1080981565829988380) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 963872580879171642) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 1044959919126413348) (lf 811091) (lf 811091))) (node (node (lf 50031738724379) (lf 837768490630152197) (lf 12751192096) (lf 50031738724379)) (node (lf 94300641405253634983526424) (lf 963857187447930910) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16913268957) (lf 136354743648356) (lf 16913268957) (lf 16913268957)) (node (lf 136905775456441) (lf 120960775381080) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1335429) (lf 3440925) (lf 693632410088325134) (lf 1335429)) (node (lf 15369412773) (lf 1117005965339246599) (lf 127555697705016) (lf 15369412773)) (node (lf 97926681079912863791333380) (lf 837768490630168628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227529) (lf 1135032458745249882) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476787339) (lf 3457359) (lf 96766955749396) (lf 11476787339)) (node (lf 1062952877965000844) (lf 131948911968284) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12249124497688531386380) (lf 17046683702) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676941) (lf 1022435872735952918) (lf 15906676941) (lf 15906676941))) (node (node (lf 29139004465171) (lf 3375485) (lf 990883187821690906) (lf 29139004465171)) (node (lf 33538930286643) (lf 1144039658134208540) (lf 33538930286643) (lf 33538930286643)) (node (lf 5839151127) (lf 125358016593996) (lf 5839151127) (lf 5839151127)) (node (lf 1859795) (lf 124806381568048) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025421) (lf 442373) (lf 91270471270436) (lf 33537051025421)) (node (lf 34638576115739) (lf 1116979577060278302) (lf 34638576115739) (lf 34638576115739)) (node (lf 6107619359) (lf 1117004865827668044) (lf 6107619359) (lf 6107619359)) (node (lf 1007675) (lf 78074720927756) (lf 1007675) (lf 1007675)))) (node (node (node (lf 565253) (lf 3260711) (lf 990888684574605326) (lf 565253)) (node (lf 2751782949) (lf 1117010363385823239) (lf 891820483728162884) (lf 2751782949)) (node (lf 127007486189767) (lf 138550545711156) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899561) (lf 9298276032309361573990) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81605370651179753903570950) (lf 3277145) (lf 108861583835156) (lf 81605370651179753903570950)) (node (lf 97318524510351) (lf 15301640220) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695823) (lf 1144031961552699446) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 137999044706330) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517546408279848181766) (lf 86870478536732) (lf 120956614475802) (lf 84023517546408279848181766)) (node (lf 103916265447589) (lf 963857187447685150) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 14362001492) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114405) (lf 12349038648) (lf 16712114405) (lf 16712114405))) (node (node (lf 4228128799) (lf 1080966174076698682) (lf 990888686185218086) (lf 4228128799)) (node (lf 9224227823600260169882) (lf 98967723868206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101296856) (lf 1035941170838667342) (lf 15101296856) (lf 15101296856)) (node (lf 1139548160517701820) (lf 6051225687487578062860) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 598023) (lf 3408183) (lf 14765113358) (lf 598023)) (node (lf 15637749925) (lf 86865042718748) (lf 127557845188696) (lf 15637749925)) (node (lf 5436416069) (lf 8412679166894570913844) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 1022401787338113038) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 3457381) (lf 82468741054486) (lf 1187857)) (node (lf 8781505959783715618958) (lf 1026933971449659420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434573) (lf 125356808634426) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 15234367520) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893717) (lf 131950321729564) (lf 120958090608672) (lf 5972893717)) (node (lf 34638441930775) (lf 10603937822) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043033) (lf 139652339056726) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986667575) (lf 15235268670) (lf 7986667575) (lf 7986667575))) (node (node (lf 104464276209814) (lf 15033475168) (lf 14765309990) (lf 104464276209814)) (node (lf 69823216705583) (lf 9371783754641110941742) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 9150593980134220103758) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3514795) (lf 1044912086343483404) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 118756651761676) (lf 155655)) (node (lf 55528894308389) (lf 963882479369502796) (lf 846777890384609336) (lf 55528894308389)) (node (lf 13624729795) (lf 1116988373153251374) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 1008923970718351446) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1646761) (lf 3260741) (lf 972858889278324756) (lf 1646761)) (node (lf 11476967565) (lf 98961684070428) (lf 11476967565) (lf 11476967565)) (node (lf 13893214411) (lf 1008908577555300406) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 138003474448404) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 3473779) (lf 120956346040342) (lf 1812127763)) (node (lf 3691405347) (lf 125351037190172) (lf 3691405347) (lf 3691405347)) (node (lf 46734814781461) (lf 1026922976333479994) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023669) (lf 1022418281623388198) (lf 2023669) (lf 2023669))) (node (node (lf 102815008776339) (lf 918833288956182580) (lf 13153894432) (lf 102815008776339)) (node (lf 136901614280857) (lf 1134993975838146590) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510305367) (lf 136354877866086) (lf 6510305367) (lf 6510305367)) (node (lf 136905641107641) (lf 14496325720) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1335431) (lf 3211553) (lf 792711602964267022) (lf 1335431)) (node (lf 56628540203047) (lf 125351037140999) (lf 108864268189756) (lf 56628540203047)) (node (lf 918844288368394372) (lf 1135006070465806388) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642281) (lf 1144052852273938522) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7453250302387237781643) (lf 3260753) (lf 990893083023835156) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 927843783054671900) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 113255335444534) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941709) (lf 15234940950) (lf 1941709) (lf 1941709))) (node (node (lf 83418980840614172431630340) (lf 3473789) (lf 6936804518712649908250) (lf 83418980840614172431630340)) (node (lf 33538930286613) (lf 1117024657037197340) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 138552156323916) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 15235153968) (lf 2007157) (lf 2007157))) (node (node (lf 33537050976269) (lf 117653515976709) (lf 990893084097576996) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 9371954882630858309662) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523538511) (lf 8412724216084984234060) (lf 8523538511) (lf 8523538511)) (node (lf 2072701) (lf 6493920523659648335884) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1613957) (lf 3457327) (lf 101164599672846) (lf 1613957)) (node (lf 3288670245) (lf 136348368306266) (lf 13153992772) (lf 3288670245)) (node (lf 127008023044291) (lf 7896134304032744914996) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052579048063144) (lf 2056291) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113809185431691) (lf 3391835) (lf 1044956069761974292) (lf 113809185431691)) (node (lf 131404458762415) (lf 16912449564) (lf 131404458762415) (lf 131404458762415)) (node (lf 43435743043599) (lf 1035953265466703926) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718439) (lf 138003474497562) (lf 17114718439) (lf 17114718439))) (node (node (lf 711652314142883974) (lf 98965106622492) (lf 792723697592205344) (lf 711652314142883974)) (node (lf 134702591025301) (lf 102265185058846) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603545) (lf 15435874388) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443547829) (lf 124807186874428) (lf 16443547829) (lf 16443547829))) (node (node (lf 34636696870927) (lf 13825515598) (lf 7231952430489609371686) (lf 34636696870927)) (node (lf 68723570860061) (lf 11677384750) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859683) (lf 963883575995449422) (lf 1859683) (lf 1859683)) (node (lf 140204310388927) (lf 7305604284502109274124) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 598057) (lf 3178809) (lf 7969669061156398088212) (lf 598057)) (node (lf 8560118009301034123428) (lf 86867055984668) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047094345) (lf 9371909858729212428340) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 124804099866638) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 3424615) (lf 7305658333195195957270) (lf 5435957263)) (node (lf 62125695688721) (lf 1135020364117164060) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418185) (lf 138550948364346) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124990184) (lf 811040) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10268893333) (lf 10603446277) (lf 101160438923296) (lf 10268893333)) (node (lf 30239992635415) (lf 131951999451166) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008925627905540248) (lf 16107044954) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783975) (lf 1044959921273897028) (lf 17114783975) (lf 17114783975))) (node (node (lf 10625473221738958618640) (lf 15301910628) (lf 990895283926171696) (lf 10625473221738958618640)) (node (lf 69823216672799) (lf 117659421818926) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108474179749) (lf 117653784674388) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211529) (lf 7231916387398939181068) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286731) (lf 3227927) (lf 5682272792713718054926) (lf 286731)) (node (lf 10773348927599102173188) (lf 1117004866700378188) (lf 103366441533496) (lf 10773348927599102173188)) (node (lf 1613893) (lf 9150548926545760272430) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 9150593984532266614870) (lf 1908841) (lf 1908841))) (node (node (lf 1812045835) (lf 3211591) (lf 7231862348601457147924) (lf 1812045835)) (node (lf 12685025421) (lf 102258474139676) (lf 12685025421) (lf 12685025421)) (node (lf 13893197963) (lf 14362001462) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 124804636344342) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161191059) (lf 3375481) (lf 792718200034033690) (lf 14161191059)) (node (lf 92484965266054652776169490) (lf 1026943867054456860) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12544308434414017740820) (lf 9298185936127558189114) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007219) (lf 124805710479398) (lf 2007219) (lf 2007219))) (node (node (lf 102265185853586) (lf 1026919680013271092) (lf 127550328799264) (lf 102265185853586)) (node (lf 1116994424494424216) (lf 8486466131094915432478) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510272591) (lf 138554572243056) (lf 6510272591) (lf 6510272591)) (node (lf 1121531563521802424) (lf 1859804) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1335443) (lf 3178789) (lf 120955808776206) (lf 1335443)) (node (lf 127005338443943) (lf 136347495596039) (lf 14765490236) (lf 127005338443943)) (node (lf 1026932878649892996) (lf 113261777895476) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136905372803303) (lf 9372081019704308629600) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887797105876965343236) (lf 3424597) (lf 990895282047123476) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 1116994970222805020) (lf 34637904994319) (lf 34637904994319)) (node (lf 130305886822541) (lf 1035941170838618166) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 1022407285701640218) (lf 7584211023) (lf 7584211023))) (node (node (lf 810731505810817156) (lf 3383707) (lf 990895282449776666) (lf 810731505810817156)) (node (lf 93091568025198314593337364) (lf 95668115193886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 13825163342) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131061) (lf 1022421581366280248) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022454287) (lf 139647037456438) (lf 990899681167441956) (lf 18144022454287)) (node (lf 105016045559963) (lf 9150620975343705309214) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913288357932333383710) (lf 9150611993433217990732) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 1711436586065690684) (lf 666609716033650700) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 581639) (lf 3244337) (lf 7305793436785970806798) (lf 581639)) (node (lf 7046832169) (lf 1035953267547095140) (lf 13288210502) (lf 7046832169)) (node (lf 8486466154191170060422) (lf 9298086853637220974644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052578913616040) (lf 1022418279878557708) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 96217938911371) (lf 3539291) (lf 7010456384819777716246) (lf 96217938911371)) (node (lf 105015105872015) (lf 112156226453532) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532684431) (lf 1144046255204073526) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718383) (lf 124805575901216) (lf 17114718383) (lf 17114718383))) (node (node (lf 963857191810515078) (lf 229383) (lf 11006148640) (lf 963857191810515078)) (node (lf 9002857885867424759972) (lf 837756398149779486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769417) (lf 17046683732) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147495) (lf 12617277500) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080563215) (lf 688135) (lf 7231979452087373643814) (lf 2080563215)) (node (lf 16980091067) (lf 1008901980485500974) (lf 16980091067) (lf 16980091067)) (node (lf 1876195) (lf 8855401038958056620110) (lf 1876195) (lf 1876195)) (node (lf 140204511707326) (lf 84671790792716) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1253511) (lf 3309881) (lf 6493947549655459119124) (lf 1253511)) (node (lf 3154468875) (lf 1035914782559158300) (lf 3154468875) (lf 3154468875)) (node (lf 15638012103) (lf 8486511179185817124916) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 1022401787740766228) (lf 1941707) (lf 1941707))) (node (node (lf 3288604689) (lf 3359083) (lf 990888685111476246) (lf 3288604689)) (node (lf 11879702697) (lf 125351037141020) (lf 11879702697) (lf 11879702697)) (node (lf 101553310987325458780586000) (lf 7896134307331279798330) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507124957360) (lf 1022413883442593828) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14563877013) (lf 918829990421299246) (lf 12348489760) (lf 14563877013)) (node (lf 93696104730988573316399126) (lf 9371864810638310735902) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117015867454455960) (lf 125359358771296) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 66528440164409) (lf 1022435875957178438) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10625756950164884619280) (lf 16107044869) (lf 882802289357127728) (lf 10625756950164884619280)) (node (lf 140200551866527) (lf 126455514972206) (lf 140200551866527) (lf 140200551866527)) (node (lf 8707908163813707907236) (lf 139646433181780) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326217) (lf 828739302619283468) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548899) (lf 3162395) (lf 7010438366023221690382) (lf 548899)) (node (lf 125906229436579) (lf 113258623877198) (lf 972878680488017976) (lf 125906229436579)) (node (lf 46734412161093) (lf 9371954891426951331886) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642343) (lf 9298276023513268551766) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403029131) (lf 3375437) (lf 6789149498030877360148) (lf 10403029131)) (node (lf 15906349197) (lf 117653515976732) (lf 15906349197) (lf 15906349197)) (node (lf 42336231399437) (lf 15435874358) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517101) (lf 1022420479572934678) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013756563) (lf 3473785) (lf 84667764310042) (lf 12013756563)) (node (lf 12550824099) (lf 1035953265466703900) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587159) (lf 13690896460) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023603) (lf 15235072038) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236557) (lf 1116991672560844852) (lf 15570108448) (lf 18143888236557)) (node (lf 34638710399027) (lf 9371909846634584522782) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510207007) (lf 139654889193596) (lf 6510207007) (lf 6510207007)) (node (lf 2056315) (lf 5682236762817187397644) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3309861) (lf 747675608838094862) (lf 1089541)) (node (lf 1035920284480454790) (lf 1026938371845161046) (lf 990910678028714046) (lf 1035920284480454790)) (node (lf 98531217785703672605851654) (lf 123157382692916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 9372063007504822370404) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918813498284261508) (lf 3424599) (lf 104463537258516) (lf 918813498284261508)) (node (lf 91277957943850287122169870) (lf 688156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062962225558880396) (lf 117653784674358) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449927727) (lf 1022420479841370138) (lf 7449927727) (lf 7449927727))) (node (node (lf 47832447049751) (lf 3539327) (lf 882790194729222170) (lf 47832447049751)) (node (lf 101716973740197) (lf 9297969747952281223198) (lf 101716973740197) (lf 101716973740197)) (node (lf 972895731106496662) (lf 131955220676686) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7852564565) (lf 120958628094008) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636831121431) (lf 12483354682) (lf 11006509092) (lf 34636831121431)) (node (lf 105015911211163) (lf 9298275992726942973982) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510223393) (lf 9150666036628746534988) (lf 6510223393) (lf 6510223393)) (node (lf 139104127525053) (lf 675616912067182604) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1630343) (lf 3375413) (lf 990900779202691086) (lf 1630343)) (node (lf 12416524455) (lf 1144040758250029158) (lf 1802320) (lf 12416524455)) (node (lf 4899528773) (lf 1116991671688134708) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 138003474382860) (lf 893003) (lf 893003))) (node (node (lf 7600770206283894702214) (lf 3514795) (lf 738672804677025814) (lf 7600770206283894702214)) (node (lf 7010555477762724118670) (lf 113255335444508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130855776895118) (lf 12482936890) (lf 130855776895118) (lf 130855776895118)) (node (lf 62129856913489) (lf 124807186710560) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3825410071) (lf 117656670355484) (lf 1044926379994693664) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 112160789856286) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 126458199326806) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800663) (lf 124807321092158) (lf 8523800663) (lf 8523800663))) (node (node (lf 105014032031895) (lf 737285) (lf 108862791794726) (lf 105014032031895)) (node (lf 34638576148527) (lf 102266258800686) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 1026933971449757774) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 828739301008474124) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1253509) (lf 3473723) (lf 693635711844433940) (lf 1253509)) (node (lf 1400971) (lf 1144001175226662940) (lf 1400971) (lf 1400971)) (node (lf 1663051) (lf 9371972909123995729972) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 828743701940862996) (lf 1958091) (lf 1958091))) (node (node (lf 11879456911) (lf 3285391) (lf 8560117995003019984918) (lf 11879456911)) (node (lf 132503030849681) (lf 139646433132572) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839167571) (lf 8855364999165921312826) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 1022424878559035428) (lf 958547) (lf 958547))) (node (node (lf 32437673631771) (lf 1035923580733145134) (lf 12616957984) (lf 32437673631771)) (node (lf 66524279136309) (lf 8855364983772758523934) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388194831515674) (lf 138553498501216) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 13872496543863466033208) (lf 127558583386192) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2885984291) (lf 16643981319) (lf 8560181059691454447664) (lf 2885984291)) (node (lf 139650796044446) (lf 139649654702126) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731273252903) (lf 1144037459110920276) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162383) (lf 103363488743436) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 107761535320076) (lf 155653)) (node (lf 8338730055520019054755) (lf 17046741118) (lf 118759067680816) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 8486430111093989425198) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 1144046255204073556) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646737) (lf 3178821) (lf 846758097832902676) (lf 1646737)) (node (lf 11879669925) (lf 98959670804508) (lf 11879669925) (lf 11879669925)) (node (lf 6107553867) (lf 9372026952319524274228) (lf 6107553867) (lf 6107553867)) (node (lf 2056363) (lf 124804502519828) (lf 2056363) (lf 2056363))) (node (node (lf 1812111379) (lf 3359091) (lf 990899680227917846) (lf 1812111379)) (node (lf 3691421747) (lf 1135024762163740700) (lf 3691421747) (lf 3691421747)) (node (lf 117661905731730) (lf 8855401027962940342330) (lf 117661905731730) (lf 117661905731730)) (node (lf 811059) (lf 15235055652) (lf 811059) (lf 811059))) (node (node (lf 50031738740763) (lf 12080021509) (lf 891820483057057824) (lf 50031738740763)) (node (lf 11511308765289750265880) (lf 86867459080222) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 138553499295948) (lf 138553766936676) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905775325369) (lf 124809335472216) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1597573) (lf 3490077) (lf 6789095451536813932558) (lf 1597573)) (node (lf 8412526037914533249156) (lf 1144027563976278094) (lf 104466221613116) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 12080037940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227497) (lf 1144040757645852762) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624270987) (lf 3178833) (lf 6936804515414115024916) (lf 13624270987)) (node (lf 1062952877562298508) (lf 139646432886812) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12249124496039062568972) (lf 963882476215304246) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941733) (lf 124809334931478) (lf 1941733) (lf 1941733))) (node (node (lf 46732801187861) (lf 3391869) (lf 91269800181786) (lf 46732801187861)) (node (lf 33538661834773) (lf 1080990361923141660) (lf 33538661834773) (lf 33538661834773)) (node (lf 5839052823) (lf 126457528238156) (lf 5839052823) (lf 5839052823)) (node (lf 1859763) (lf 1022435874480783408) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 1089590) (lf 990888686051000356) (lf 18143888187405)) (node (lf 32439015923739) (lf 1144001175227154462) (lf 32439015923739) (lf 32439015923739)) (node (lf 8523571279) (lf 9298122895628379537484) (lf 8523571279) (lf 8523571279)) (node (lf 2072827) (lf 5682263784414951669772) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1155205) (lf 3309863) (lf 96766553096206) (lf 1155205)) (node (lf 3288670247) (lf 1117010364392734806) (lf 990900782826569796) (lf 3288670247)) (node (lf 127008023060679) (lf 139650057355316) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 9372063008604333998182) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81605370723237347941498886) (lf 3293529) (lf 9932767252) (lf 81605370723237347941498886)) (node (lf 105015240155303) (lf 15435874332) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436465223) (lf 139646433181750) (lf 5436465223) (lf 5436465223)) (node (lf 17114734831) (lf 972862188551864346) (lf 17114734831) (lf 17114734831))) (node (node (lf 118207768879251) (lf 95666437472284) (lf 10335420442) (lf 118207768879251)) (node (lf 103916265447573) (lf 86867458834462) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 737364) (lf 1777753) (lf 1777753)) (node (lf 16712114357) (lf 16845832248) (lf 16712114357) (lf 16712114357))) (node (node (lf 17044242358287) (lf 1144016568860000314) (lf 8560081975002093977638) (lf 17044242358287)) (node (lf 1548349) (lf 8264952088618760306734) (lf 1548349) (lf 1548349)) (node (lf 1843420) (lf 1117005965339295822) (lf 1843420) (lf 1843420)) (node (lf 9335178535360133824700) (lf 6493947545257412608012) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 204817) (lf 3424567) (lf 127552879132686) (lf 204817)) (node (lf 12416589993) (lf 10603446300) (lf 15571058792) (lf 12416589993)) (node (lf 5973286981) (lf 8855401024664405458996) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 124804099473422) (lf 811083) (lf 811083))) (node (node (lf 1140973581) (lf 3506533) (lf 972859988789952534) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 1035941170838618140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434569) (lf 126456320278586) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 15235514400) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3825475609) (lf 136348368306204) (lf 11811553312) (lf 3825475609)) (node (lf 31339772698647) (lf 123155906297886) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930377) (lf 15033172058) (lf 136904298930377) (lf 136904298930377)) (node (lf 17114800375) (lf 16845881406) (lf 17114800375) (lf 17114800375))) (node (node (lf 104464276209806) (lf 15033171975) (lf 127554489745446) (lf 104464276209806)) (node (lf 69823216705567) (lf 112161863598126) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598382910851810972958756) (lf 9371954909019137376334) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3547567) (lf 9395503116) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3326229) (lf 14765096972) (lf 286727)) (node (lf 10773132748219717271556) (lf 1026932874152804428) (lf 7969840217733447778360) (lf 10773132748219717271556)) (node (lf 14161600707) (lf 963865983809404974) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 1080981565830021206) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7379454317793767374980) (lf 3293509) (lf 120956211429396) (lf 7379454317793767374980)) (node (lf 12684976269) (lf 1008905279020367900) (lf 12684976269) (lf 12684976269)) (node (lf 13758980291) (lf 13690830902) (lf 13758980291) (lf 13758980291)) (node (lf 7584194661) (lf 15234924564) (lf 7584194661) (lf 7584194661))) (node (node (lf 10134659219) (lf 3506547) (lf 10066984982) (lf 10134659219)) (node (lf 3691405331) (lf 131948912263196) (lf 3691405331) (lf 3691405331)) (node (lf 48933972254741) (lf 1080966172667232314) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 1022420480646676518) (lf 2056437) (lf 2056437))) (node (node (lf 102815008776331) (lf 98961684070407) (lf 108857020432416) (lf 102815008776331)) (node (lf 101716906541208) (lf 1144001175227105310) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510305359) (lf 138553901154406) (lf 6510305359) (lf 6510305359)) (node (lf 136904835801273) (lf 15235481688) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1204363) (lf 3244321) (lf 828740400520101902) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 126452763508820) (lf 120958896177212) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 102266661453876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 9371972933313251541088) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1155085) (lf 3342673) (lf 101165002326036) (lf 1155085)) (node (lf 26941189349391) (lf 1008908577555300380) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793849485) (lf 963883575726948406) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 16845553686) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 3506557) (lf 990893083426488346) (lf 99516071190675)) (node (lf 31339638464533) (lf 1144046255204073500) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 139651667968076) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389599349) (lf 11812167728) (lf 8389599349) (lf 8389599349))) (node (node (lf 10478020865789331144716) (lf 9060433974) (lf 101166076067876) (lf 10478020865789331144716)) (node (lf 94905178115550791936065562) (lf 8486529181489698734110) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5839118367) (lf 9371954907919625748556) (lf 5839118367) (lf 5839118367)) (node (lf 1711436586065756268) (lf 6789068428839538032652) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 122887) (lf 3522863) (lf 103363622961166) (lf 122887)) (node (lf 3825541157) (lf 139646903238746) (lf 14765555780) (lf 3825541157)) (node (lf 127008023109831) (lf 8412643138097551884340) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855486620552901755048) (lf 1022398488668962828) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96217938927759) (lf 3440987) (lf 14765162516) (lf 96217938927759)) (node (lf 131403519221903) (lf 17046683676) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302181903) (lf 1135032458745249846) (lf 5302181903) (lf 5302181903)) (node (lf 16040911055) (lf 1044959918455324698) (lf 16040911055) (lf 16040911055))) (node (node (lf 7895918115861830975622) (lf 102258473926661) (lf 828752495148040224) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 7600896314765679738910) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769431) (lf 16107044948) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135043461982748852) (lf 124809335242812) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 2080595983) (lf 13825531982) (lf 8560118003799113007142) (lf 2080595983)) (node (lf 68723570810909) (lf 927837185984872494) (lf 68723570810909) (lf 68723570810909)) (node (lf 827491) (lf 8265105228598277226574) (lf 827491) (lf 827491)) (node (lf 140204511772910) (lf 693631313797922828) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 79791760605869320014184452) (lf 3211577) (lf 990874391325884436) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 963857187447488540) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 1008905279020679220) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 120955809325070) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 3457383) (lf 990883187553255446) (lf 2214731789)) (node (lf 1369121227842846736) (lf 1144027563506122780) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 62128917192781) (lf 139650460008506) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587504) (lf 1859616) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12416393367) (lf 10603446279) (lf 972878680487821344) (lf 12416393367)) (node (lf 34638307581975) (lf 136350046027806) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570648) (lf 16643981402) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 17114783959) (lf 1044942873944719428) (lf 17114783959) (lf 17114783959))) (node (node (lf 87046200935750735069642768) (lf 15301927012) (lf 103365904662576) (lf 87046200935750735069642768)) (node (lf 69823216607263) (lf 11677679662) (lf 69823216607263) (lf 69823216607263)) (node (lf 134705543946405) (lf 1008923970718318676) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227913) (lf 792710505600253964) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548875) (lf 3277079) (lf 675618011578810382) (lf 548875)) (node (lf 11342749859) (lf 1144026464464650316) (lf 104465953177656) (lf 11342749859)) (node (lf 46734412128323) (lf 9298122879135705120814) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129454243941) (lf 9371954913417183887446) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812062219) (lf 3227975) (lf 738671708118220820) (lf 1812062219)) (node (lf 15906349233) (lf 442396) (lf 15906349233) (lf 15906349233)) (node (lf 1679437) (lf 737334) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1022408384944848918) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403111059) (lf 3408249) (lf 828746997589868570) (lf 10403111059)) (node (lf 12550840499) (lf 1035951066443415580) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486509076) (lf 9372026955618059157562) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056439) (lf 1022435873809694758) (lf 2056439) (lf 2056439))) (node (node (lf 102265185853578) (lf 1026919677798285319) (lf 655392) (lf 102265185853578)) (node (lf 136351858360472) (lf 8855401012569777553438) (lf 136351858360472) (lf 136351858360472)) (node (lf 8523620439) (lf 139654083887216) (lf 8523620439) (lf 8523620439)) (node (lf 9187586568371679461560) (lf 2056412) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597587) (lf 3195173) (lf 9529720846) (lf 1597587)) (node (lf 127005338427555) (lf 139646903238740) (lf 127555966140476) (lf 127005338427555)) (node (lf 1630279) (lf 12080283700) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 9150621013826612281444) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797112474236461060) (lf 3473749) (lf 8560136008302017871892) (lf 9887797112474236461060)) (node (lf 25841409253391) (lf 1144016568389681180) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629901) (lf 117653516222518) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584210991) (lf 1022408385213284378) (lf 7584210991) (lf 7584210991))) (node (node (lf 98966046916740) (lf 3408255) (lf 103364428267546) (lf 98966046916740)) (node (lf 93091568007182266614972436) (lf 98966650126366) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 118211661586583) (lf 123159127523406) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566565) (lf 124806918438968) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636831121435) (lf 12482723845) (lf 107763145932836) (lf 34636831121435)) (node (lf 103916399648923) (lf 9150666011339979096094) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 8855473095452583051340) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347516) (lf 990873291277369356) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1171591) (lf 3260721) (lf 882783597659455502) (lf 1171591)) (node (lf 7046897705) (lf 1035953267681312868) (lf 14765572166) (lf 7046897705)) (node (lf 8486466157489772093574) (lf 9371873829932193398836) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909421) (lf 1022420478901846028) (lf 909421) (lf 909421))) (node (node (lf 113810124955787) (lf 3162463) (lf 990876590483390486) (lf 113810124955787)) (node (lf 131404458746023) (lf 1008918473160097820) (lf 131404458746023) (lf 131404458746023)) (node (lf 130855776895174) (lf 1135043453861691446) (lf 130855776895174) (lf 130855776895174)) (node (lf 16040714415) (lf 124805710135328) (lf 16040714415) (lf 16040714415))) (node (node (lf 1253401) (lf 112159112134684) (lf 828753594659684384) (lf 1253401)) (node (lf 9002857885867424759956) (lf 8264979101420431556638) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103971162662587912732344344) (lf 14362034262) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121147479) (lf 15235252284) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228112407) (lf 1106004) (lf 990896382766727206) (lf 4228112407)) (node (lf 16980091061) (lf 1080959575597170734) (lf 16980091061) (lf 16980091061)) (node (lf 1892579) (lf 9150548944137946316878) (lf 1892579) (lf 1892579)) (node (lf 1148555360443678910) (lf 738667307118886924) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1384583) (lf 3359035) (lf 6789095454835348815892) (lf 1384583)) (node (lf 1433771) (lf 1080950779503951900) (lf 1433771) (lf 1433771)) (node (lf 14564270277) (lf 8486529193584326639668) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 124804502126612) (lf 1941675) (lf 1941675))) (node (node (lf 5436088337) (lf 3391851) (lf 96767089967126) (lf 5436088337)) (node (lf 11879702673) (lf 126450682986524) (lf 11879702673) (lf 11879702673)) (node (lf 101553901283135817486237712) (lf 927843783860142138) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506990739632) (lf 1022418281489170468) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 14564139161) (lf 95666437783598) (lf 855787287454646304) (lf 14564139161)) (node (lf 1515577) (lf 7896134291938117009438) (lf 1515577) (lf 1515577)) (node (lf 6107586587) (lf 126458870415456) (lf 6107586587) (lf 6107586587)) (node (lf 66527500640313) (lf 15235334214) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10625756950164750401552) (lf 16107217008) (lf 990899681972748336) (lf 10625756950164750401552)) (node (lf 140200551768223) (lf 131953073193006) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003056068993060733092) (lf 1026943867054456916) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178765) (lf 101164465455116) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244315) (lf 7305586271203111387150) (lf 77978150488493595035746308)) (node (lf 12148088997) (lf 1008919575154917454) (lf 12348686392) (lf 12148088997)) (node (lf 55531042054213) (lf 8855473078959908634670) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243913) (lf 9372062999808240975958) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476770955) (lf 3457357) (lf 7010510426915794632724) (lf 11476770955)) (node (lf 846773498378748044) (lf 6040240156) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 44535388872717) (lf 16107044918) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 1022425977131155478) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161240211) (lf 3506553) (lf 972862187813208090) (lf 14161240211)) (node (lf 12550824083) (lf 1080989262411497500) (lf 12550824083) (lf 12550824083)) (node (lf 5973401671) (lf 117661435084876) (lf 5973401671) (lf 5973401671)) (node (lf 2056419) (lf 16845684774) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477275) (lf 1116991671687872519) (lf 6789149506826970382372) (lf 33537319477275)) (node (lf 34638710399003) (lf 1008893184392773662) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523620383) (lf 8412643151291691417676) (lf 8523620383) (lf 8523620383)) (node (lf 1024123) (lf 639588115048153100) (lf 1024123) (lf 1024123)))) (node (node (node (lf 106501) (lf 3326245) (lf 990883187016384526) (lf 106501)) (node (lf 1035923583082487942) (lf 1035945571099918422) (lf 118760007204926) (lf 1035923583082487942)) (node (lf 98531217821732469624815622) (lf 125356405981236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 9372081021903331885156) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1171471) (lf 3178841) (lf 7969876226739257507860) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 14362001436) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062970472097464460) (lf 1035945568885194806) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523735119) (lf 1022421579353014298) (lf 8523735119) (lf 8523735119))) (node (node (lf 84022336846697872777953286) (lf 98964972404743) (lf 990899680496353306) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 9371756724247253647390) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270019068054) (lf 136353267253326) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7852564533) (lf 138003474743352) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214846487) (lf 918836583665713157) (lf 14765293604) (lf 2214846487)) (node (lf 9224227824150620029098) (lf 9372062969021915398174) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287299617) (lf 9298276018015710412876) (lf 53332287299617) (lf 53332287299617)) (node (lf 1139548161054703836) (lf 7305586270103599759372) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 139271) (lf 3424565) (lf 108861181181966) (lf 139271)) (node (lf 15637749927) (lf 1144050653720461432) (lf 15570108496) (lf 15637749927)) (node (lf 5436416071) (lf 1135006070466052148) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 1044959917515800588) (lf 892971) (lf 892971))) (node (node (lf 7600842263877932630150) (lf 3375461) (lf 747680004065984534) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 963883575726948380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130855776862350) (lf 117660227125306) (lf 130855776862350) (lf 130855776862350)) (node (lf 62129454063665) (lf 124807320944672) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893719) (lf 117656804573212) (lf 11140382752) (lf 5972893719)) (node (lf 34638441930803) (lf 113260301500446) (lf 34638441930803) (lf 34638441930803)) (node (lf 136904298930391) (lf 131955757547606) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800631) (lf 138003474792510) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014032031887) (lf 1089626) (lf 120957419782182) (lf 105014032031887)) (node (lf 34638576148511) (lf 837765193840148526) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731139018789) (lf 1080977167783510094) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326211) (lf 846753699786391564) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1384581) (lf 3506491) (lf 990876590349172756) (lf 1384581)) (node (lf 11745452195) (lf 11677319196) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 8855473082258443518004) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 1022418280415428628) (lf 1958059) (lf 1958059))) (node (node (lf 11879456909) (lf 3408241) (lf 101165136543766) (lf 11879456909)) (node (lf 16174686377) (lf 117653784674332) (lf 16174686377) (lf 16174686377)) (node (lf 6107603027) (lf 9298086856935755857978) (lf 6107603027) (lf 6107603027)) (node (lf 958515) (lf 124805576261668) (lf 958515) (lf 958515))) (node (node (lf 50029859676187) (lf 1080959577006932014) (lf 104458973855776) (lf 50029859676187)) (node (lf 66524279136297) (lf 9150512888952648220702) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218701) (lf 139653010145376) (lf 139103322218701) (lf 139103322218701)) (node (lf 113643491687329514818043960) (lf 811088) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3422855203) (lf 16912449541) (lf 108863462883376) (lf 3422855203)) (node (lf 1144019321196232862) (lf 9298077843139431333934) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563847118798918) (lf 1117018059967332436) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211535) (lf 990896381021896716) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 548869) (lf 3227925) (lf 108861046964236) (lf 548869)) (node (lf 1351717) (lf 17046757502) (lf 14765391920) (lf 1351717)) (node (lf 13624713411) (lf 9298086850338686091310) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 1135043453861691476) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1384601) (lf 3195205) (lf 855765297221861396) (lf 1384601)) (node (lf 12685025451) (lf 12080021532) (lf 12685025451) (lf 12685025451)) (node (lf 5302214667) (lf 9372062981116543303732) (lf 5302214667) (lf 5302214667)) (node (lf 1663147) (lf 120956211978260) (lf 1663147) (lf 1663147))) (node (node (lf 3422724115) (lf 3391859) (lf 990900779739562006) (lf 3422724115)) (node (lf 3959857203) (lf 1144031961552699420) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369477) (lf 9298122885732774887482) (lf 48933972369477) (lf 48933972369477)) (node (lf 679987) (lf 16845668388) (lf 679987) (lf 679987))) (node (node (lf 85231410240267290920763402) (lf 12080685108) (lf 107757508788256) (lf 85231410240267290920763402)) (node (lf 11511308765289616048152) (lf 1008893184392724510) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16913244364) (lf 139653278580836) (lf 16913244364) (lf 16913244364)) (node (lf 136905641238745) (lf 138003475005528) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1138823) (lf 3522845) (lf 7010456380421731205134) (lf 1138823)) (node (lf 1368103) (lf 1144027564110495822) (lf 990899682778054716) (lf 1368103)) (node (lf 125907840311491) (lf 963869282075590708) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738601) (lf 1144046255204073562) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476885643) (lf 3211601) (lf 828743700665794580) (lf 11476885643)) (node (lf 1062952877964951692) (lf 12482723868) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 12249124497688531337228) (lf 112156226453558) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16980484301) (lf 138003474464790) (lf 16980484301) (lf 16980484301))) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 990888685379911706) (lf 83417800140907063963435012)) (node (lf 29140480991253) (lf 1117019159478976540) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986667543) (lf 131955086458956) (lf 7986667543) (lf 7986667543)) (node (lf 1728691) (lf 138003474677808) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477269) (lf 442375) (lf 96768029491236) (lf 33537319477269)) (node (lf 94905178124558541550665770) (lf 8855446048566051340318) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6107553823) (lf 1035940071327088716) (lf 6107553823) (lf 6107553823)) (node (lf 2089211) (lf 666609712812425228) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1220741) (lf 3408175) (lf 7305739393590442262542) (lf 1220741)) (node (lf 3825541159) (lf 1144031962157006934) (lf 8560181070686570725444) (lf 3825541159)) (node (lf 118211393151171) (lf 7600977391653600460852) (lf 118211393151171) (lf 118211393151171)) (node (lf 136905372803241) (lf 9298276037806919712880) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81605370723245044590043142) (lf 3342681) (lf 8560262109091584475156) (lf 81605370723245044590043142)) (node (lf 97318524477583) (lf 16107044892) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523106831) (lf 1117015860944044086) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194319) (lf 1130522264061280282) (lf 16175194319) (lf 16175194319))) (node (node (lf 118208171548823) (lf 95666571690012) (lf 14765211674) (lf 118208171548823)) (node (lf 101716973625493) (lf 1116979577059983390) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 15033172052) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549861) (lf 1022421581634715708) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636696870935) (lf 13690830853) (lf 96768163708966) (lf 34636696870935)) (node (lf 33539064504349) (lf 8412526041208705155118) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843416) (lf 1135020364117213262) (lf 1843416) (lf 1843416)) (node (lf 2089087) (lf 6789095450437302304780) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335889) (lf 3473719) (lf 675621310113693716) (lf 335889)) (node (lf 15637815465) (lf 918821190502694940) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 9150548929844295155764) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 1022420479036063758) (lf 811051) (lf 811051))) (node (node (lf 2214731791) (lf 3359079) (lf 120956345647126) (lf 2214731791)) (node (lf 1450033) (lf 1080977167783411740) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 131953878499386) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 16846127136) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972959257) (lf 139646903238684) (lf 846777889042399264) (lf 5972959257)) (node (lf 34638307680295) (lf 125354929586206) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930329) (lf 15301640282) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130791) (lf 124807723745348) (lf 16712130791) (lf 16712130791))) (node (node (lf 104464276177038) (lf 15033491552) (lf 8560118009296671146032) (lf 104464276177038)) (node (lf 34638307647519) (lf 113261375242286) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076771388835266596) (lf 9298194954321929224270) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3383707) (lf 738667310071709708) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548871) (lf 3162391) (lf 127552744914956) (lf 548871)) (node (lf 10773348921001831055364) (lf 1035940073407561804) (lf 990895284463042616) (lf 10773348921001831055364)) (node (lf 14161633475) (lf 8486466139891008454702) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 1117010363385856086) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1138699) (lf 3342661) (lf 1044916484389994516) (lf 1138699)) (node (lf 12685025445) (lf 1026919677798285340) (lf 12685025445) (lf 12685025445)) (node (lf 13758980235) (lf 13825065014) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 16845537300) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403094675) (lf 3539315) (lf 14765178902) (lf 10403094675)) (node (lf 3959840803) (lf 136347495645212) (lf 3959840803) (lf 3959840803)) (node (lf 12544308436063486623812) (lf 1144016568389943354) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007267) (lf 1022421580158320678) (lf 2007267) (lf 2007267))) (node (node (lf 837756402512576650) (lf 963869285229969460) (lf 13288128544) (lf 837756402512576650)) (node (lf 136351858458792) (lf 963857187716382750) (lf 136351858458792) (lf 136351858458792)) (node (lf 8523620443) (lf 139653412798566) (lf 8523620443) (lf 8523620443)) (node (lf 1121531563521933528) (lf 16846094424) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1335435) (lf 3277089) (lf 855761998686978062) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 131950321729620) (lf 12617121852) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 7896044232040197341236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404901) (lf 9150621011627589025888) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9887580933094851559428) (lf 3375445) (lf 7010609506107596963860) (lf 9887580933094851559428)) (node (lf 34637904994343) (lf 1026922976333217820) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629957) (lf 113255738097718) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211047) (lf 124804904779802) (lf 7584211047) (lf 7584211047))) (node (node (lf 810731505810817156) (lf 3539325) (lf 101165404979226) (lf 810731505810817156)) (node (lf 33538661720085) (lf 1144050653250650140) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 13825114190) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131109) (lf 16845766704) (lf 8121131109) (lf 8121131109))) (node (node (lf 1302559) (lf 131950321729590) (lf 846766895268331556) (lf 1302559)) (node (lf 94905178124557991190806554) (lf 9150611968144450551838) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523538463) (lf 8486529206778466173004) (lf 8523538463) (lf 8523538463)) (node (lf 14020088513050675347516) (lf 6936642381429482881036) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 188423) (lf 3178801) (lf 990896381156114446) (lf 188423)) (node (lf 7046766629) (lf 1026943867054456839) (lf 127556503011396) (lf 7046766629)) (node (lf 7896134315035445444742) (lf 8855364995867386429492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150634525732254580904) (lf 124803965255692) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113810124972175) (lf 3473755) (lf 127553281785876) (lf 113810124972175)) (node (lf 105015105904807) (lf 927853678659469340) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364581849158054887438) (lf 1144039658134208566) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040911023) (lf 15234973722) (lf 16040911023) (lf 16040911023))) (node (node (lf 963853893275631750) (lf 229381) (lf 90165322481696) (lf 963853893275631750)) (node (lf 134702322458773) (lf 837756397747126302) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769429) (lf 16643981396) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023543) (lf 138003474776124) (lf 2023543) (lf 2023543))) (node (node (lf 4228112411) (lf 688133) (lf 101166210285606) (lf 4228112411)) (node (lf 12685107381) (lf 963865983540707374) (lf 12685107381) (lf 12685107381)) (node (lf 843875) (lf 8412679181188222074958) (lf 843875) (lf 843875)) (node (lf 1148555360443678910) (lf 990876589812301836) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1106053) (lf 3227961) (lf 82473304375316) (lf 1106053)) (node (lf 3154468899) (lf 86867458637852) (lf 3154468899) (lf 3154468899)) (node (lf 13490512069) (lf 1080962874132348980) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 15234875406) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 3539303) (lf 91269531746326) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 6040485916) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843418129) (lf 8412634134196832010298) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919587504) (lf 2056224) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14563877015) (lf 11678031918) (lf 120958627545120) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 138549069316126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117012018962432152) (lf 16912449626) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16577781975) (lf 15235317828) (lf 16577781975) (lf 16577781975))) (node (node (lf 10625756950164884652056) (lf 15435874309) (lf 990896383437815856) (lf 10625756950164884652056)) (node (lf 105015911243935) (lf 123156980039726) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074085041039229124) (lf 1117010363385823316) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260681) (lf 96766418878476) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3293463) (lf 6124994650483552600078) (lf 286739)) (node (lf 12148056227) (lf 113258623828046) (lf 107764488110136) (lf 12148056227)) (node (lf 55530505150531) (lf 1080959575597465646) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500755045) (lf 9298185951520720978006) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5033287691) (lf 3260743) (lf 990882087907393556) (lf 5033287691)) (node (lf 15906250893) (lf 112155286749212) (lf 15906250893) (lf 15906250893)) (node (lf 44535388921925) (lf 15033172022) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501005) (lf 1022413882503069718) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 3424633) (lf 846761396367786010) (lf 12013723795)) (node (lf 12148170915) (lf 1080987063388209180) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 9372062984415078187066) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 138003474595878) (lf 2023651) (lf 2023651))) (node (node (lf 102264984453258) (lf 1035926879268028468) (lf 14496235552) (lf 102264984453258)) (node (lf 1116994424494424216) (lf 9150548917749667250206) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510272543) (lf 138555109113976) (lf 6510272543) (lf 6510272543)) (node (lf 1121531562716496056) (lf 15571116136) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1597603) (lf 3227941) (lf 90169483231246) (lf 1597603)) (node (lf 783718705347707014) (lf 1008923973335646294) (lf 972881979022901310) (lf 783718705347707014)) (node (lf 56630687948871) (lf 117659824472116) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915977) (lf 9371981942711529554020) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13758472331) (lf 3490133) (lf 103364025614356) (lf 13758472331)) (node (lf 34637770711055) (lf 13690830876) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097464516) (lf 123151745450038) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523735143) (lf 1022413882771505178) (lf 8523735143) (lf 8523735143))) (node (node (lf 98966248267908) (lf 3441023) (lf 990896381961420826) (lf 98966248267908)) (node (lf 93091568025196665124454420) (lf 7600869293167915466782) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 125358150811726) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566549) (lf 972878681226281016) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214846491) (lf 12483338298) (lf 108862657576996) (lf 2214846491)) (node (lf 103916399583387) (lf 9298239963929923944478) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288977) (lf 9150621000632472748108) (lf 6510288977) (lf 6510288977)) (node (lf 1711436585663037500) (lf 8559955859918876213260) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1237127) (lf 3309873) (lf 8560172033800502018062) (lf 1237127)) (node (lf 11342766245) (lf 1117018059967332359) (lf 127556637229126) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 963869282075836468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893027) (lf 124803965648908) (lf 893027) (lf 893027))) (node (node (lf 113811198828687) (lf 3318163) (lf 8559982887014198624278) (lf 113811198828687)) (node (lf 131403384938639) (lf 1080976068271767580) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813011087502) (lf 112162668904506) (lf 113813011087502) (lf 113813011087502)) (node (lf 9372026984762097385646) (lf 124806381305888) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1677910037) (lf 113258757996572) (lf 891803990382395424) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 8412553054010376405022) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297584074776) (lf 123159664394326) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147447) (lf 12617474108) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228112399) (lf 14362001413) (lf 990899681301659686) (lf 4228112399)) (node (lf 138551150198964) (lf 1116988373153005614) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859779) (lf 9371909873022863589454) (lf 1859779) (lf 1859779)) (node (lf 3162371) (lf 747674506507845644) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646727) (lf 3391803) (lf 6936669407425293664276) (lf 1646727)) (node (lf 1400995) (lf 1116979577059786780) (lf 1400995) (lf 1400995)) (node (lf 15638012101) (lf 8855464075059188760628) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 1022407285298987028) (lf 1958115) (lf 1958115))) (node (node (lf 5436219409) (lf 3457387) (lf 828744800177422358) (lf 5436219409)) (node (lf 16174686383) (lf 131948912214044) (lf 16174686383) (lf 16174686383)) (node (lf 101553901350691461298454544) (lf 8265069188806141919290) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974965) (lf 1022420480512458788) (lf 974965) (lf 974965))) (node (node (lf 972878684850667668) (lf 963865986695086126) (lf 120958896013344) (lf 972878684850667668)) (node (lf 31339772813353) (lf 8265069173412979130398) (lf 31339772813353) (lf 31339772813353)) (node (lf 6107521051) (lf 131956428636256) (lf 6107521051) (lf 6107521051)) (node (lf 13872496543863466164312) (lf 16845946950) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1335331) (lf 16643981317) (lf 8560172052492199690288) (lf 1335331)) (node (lf 105015844126878) (lf 136351119769646) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003074083391570215076) (lf 1035951066443415636) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195149) (lf 990895281510252556) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3277083) (lf 990874390923231246) (lf 1138821)) (node (lf 15369314469) (lf 1026933973798649934) (lf 118759604551736) (lf 15369314469)) (node (lf 55531042086981) (lf 9298194936729743179822) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243881) (lf 1144037459110920282) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624254603) (lf 3490125) (lf 91269397528596) (lf 13624254603)) (node (lf 1062952877965000868) (lf 125351036895260) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 12249124497688531386436) (lf 16643981366) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1974509) (lf 124804636737558) (lf 1974509) (lf 1974509))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 120956614082586) (lf 7748434236364146507923)) (node (lf 837768498751226002) (lf 1117018059967332380) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5973401623) (lf 13690945612) (lf 5973401623) (lf 5973401623)) (node (lf 2056403) (lf 1022420481317765168) (lf 2056403) (lf 2056403))) (node (node (lf 15944730714125) (lf 1144013269854748677) (lf 7010510435711887654948) (lf 15944730714125)) (node (lf 33539064487963) (lf 1035914782559649822) (lf 33539064487963) (lf 33539064487963)) (node (lf 6107619407) (lf 9298086866831360507980) (lf 6107619407) (lf 6107619407)) (node (lf 1040507) (lf 6493893502061884063756) (lf 1040507) (lf 1040507)))) (node (node (node (lf 172037) (lf 3162407) (lf 91268994875406) (lf 172037)) (node (lf 1035923583015338118) (lf 1080981567239487574) (lf 14765506622) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 131953475846196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789388457) (lf 9150666050922397696102) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 43433863667727) (lf 3211609) (lf 8560172037099036901396) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 737308) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 1080981565829988406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 1130507970409906202) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517438318590189256710) (lf 1105925) (lf 8560172040397571784730) (lf 84023517438318590189256710)) (node (lf 103915996995749) (lf 10603642910) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076770979996205891734) (lf 138552290541646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852433461) (lf 12348842040) (lf 7852433461) (lf 7852433461))) (node (node (lf 34636831121423) (lf 1026922976333217797) (lf 127554355527716) (lf 34636831121423)) (node (lf 9224227824150619963546) (lf 9372080983420424912926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401054597152) (lf 963883575726997582) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1139548161054703804) (lf 82472767504396) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 204807) (lf 3506485) (lf 9530114062) (lf 204807)) (node (lf 11879653541) (lf 1144050653250650119) (lf 1044956074325377112) (lf 11879653541)) (node (lf 5973286983) (lf 1144013269855010868) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 15234859020) (lf 909411) (lf 909411))) (node (node (lf 7600842271574581174406) (lf 3391845) (lf 828744798566613014) (lf 7600842271574581174406)) (node (lf 8781442908838841073806) (lf 113255738097692) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071970524325265550) (lf 12482986042) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992464) (lf 138001460477984) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214797333) (lf 123151744991239) (lf 828759092217905184) (lf 2214797333)) (node (lf 31339772796967) (lf 10603888670) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509721) (lf 136353804124246) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986798679) (lf 1044959920871243838) (lf 7986798679) (lf 7986798679))) (node (node (lf 105014031999119) (lf 1106010) (lf 11140726822) (lf 105014031999119)) (node (lf 69823216705591) (lf 8264979110216524578862) (lf 69823216705591) (lf 69823216705591)) (node (lf 59930162274341) (lf 1144027563506221134) (lf 59930162274341) (lf 59930162274341)) (node (lf 3416479) (lf 76971182915596) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646725) (lf 3522875) (lf 84672327663636) (lf 1646725)) (node (lf 12550791339) (lf 927837185984806940) (lf 12550791339) (lf 12550791339)) (node (lf 5167996995) (lf 9150620987438333214772) (lf 5167996995) (lf 5167996995)) (node (lf 1859787) (lf 1022420479438716948) (lf 1859787) (lf 1859787))) (node (node (lf 96766755192972) (lf 3441009) (lf 990895282181341206) (lf 96766755192972)) (node (lf 16174686353) (lf 1008923970718318620) (lf 16174686353) (lf 16174686353)) (node (lf 6107619411) (lf 1008908577555513402) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 1022435873675477028) (lf 974947) (lf 974947))) (node (node (lf 50029725442067) (lf 1116988374025961518) (lf 972881979022753824) (lf 50029725442067)) (node (lf 66524279136281) (lf 9298086841542593069086) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553499295948) (lf 126459138850916) (lf 138553499295948) (lf 138553499295948)) (node (lf 13872496542763149099064) (lf 1859664) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11208532131) (lf 16912523388) (lf 120958090870832) (lf 11208532131)) (node (lf 139650795946142) (lf 927837186387722286) (lf 139650795946142) (lf 139650795946142)) (node (lf 108203214782563847118798886) (lf 1080990361923141716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244303) (lf 104463000387596) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 9395896332) (lf 90119)) (node (lf 55528894275619) (lf 112159112200268) (lf 127555160834096) (lf 55528894275619)) (node (lf 14161584323) (lf 1008901980485746734) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 1144050653250650196) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646745) (lf 3227973) (lf 81369229426708) (lf 1646745)) (node (lf 11879669901) (lf 927840484519739420) (lf 11879669901) (lf 11879669901)) (node (lf 6107521091) (lf 12482723894) (lf 6107521091) (lf 6107521091)) (node (lf 9224444023323630321834) (lf 124809334915092) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5570207763) (lf 3424627) (lf 108861718052886) (lf 5570207763)) (node (lf 3959873587) (lf 123151745499164) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369429) (lf 1008908577555562554) (lf 48933972369429) (lf 48933972369429)) (node (lf 111830139851395718072385586) (lf 1022413883576811558) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590831888008332066826) (lf 12080021511) (lf 120959432949792) (lf 85232590831888008332066826)) (node (lf 136901614280873) (lf 1080950779504394270) (lf 136901614280873) (lf 136901614280873)) (node (lf 138553499295948) (lf 131956831289446) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641238713) (lf 1044959922616074328) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1204359) (lf 3178785) (lf 84671925010446) (lf 1204359)) (node (lf 56628003282983) (lf 117656670355540) (lf 107764756545596) (lf 56628003282983)) (node (lf 125907840344261) (lf 98962086740020) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642313) (lf 1144050653250650202) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624369291) (lf 3244369) (lf 7969822183543728963604) (lf 13624369291)) (node (lf 1433647) (lf 918836583665713180) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 1117004865827602486) (lf 121509793849541) (lf 121509793849541)) (node (lf 2072813) (lf 1044959918186889238) (lf 2072813) (lf 2072813))) (node (node (lf 83418980732527781374738436) (lf 3441021) (lf 96767358402586) (lf 83418980732527781374738436)) (node (lf 33538930286629) (lf 1144040757645852700) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511405016791359471638) (lf 136353133035596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9224480056518695862450) (lf 11811971120) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477261) (lf 113258757996598) (lf 828752496758816804) (lf 33537319477261)) (node (lf 94905178124558541550665754) (lf 9150593953745941037086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523571231) (lf 1080976068271882316) (lf 8523571231) (lf 8523571231)) (node (lf 2056379) (lf 6051198665889813790732) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1351813) (lf 3440943) (lf 828740402130911246) (lf 1351813)) (node (lf 7046766631) (lf 123154228576346) (lf 1044942872669454404) (lf 7046766631)) (node (lf 127007486173379) (lf 927840484922605620) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150666052579048063176) (lf 124807187226684) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81605370723245044522893318) (lf 3359067) (lf 118757188632596) (lf 81605370723245044522893318)) (node (lf 105015240155279) (lf 16643981340) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465167) (lf 1144037459110920246) (lf 5436465167) (lf 5436465167)) (node (lf 16175194287) (lf 124809334964250) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171532435) (lf 98959536390149) (lf 127553684439066) (lf 118208171532435)) (node (lf 134702591025317) (lf 1144001175226859550) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882133) (lf 15301640276) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549813) (lf 1022425979681292348) (lf 16980549813) (lf 16980549813))) (node (node (lf 2080595991) (lf 13691297868) (lf 7010591501604692099110) (lf 2080595991)) (node (lf 68723570860085) (lf 837765192095285294) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101296856) (lf 1144027563506171982) (lf 15101296856) (lf 15101296856)) (node (lf 14093884496544902529086) (lf 6936669403027247153164) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598041) (lf 3522871) (lf 6789077440436839301140) (lf 598041)) (node (lf 15637881001) (lf 927828389891653660) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 9298122882434240004148) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 78071970005006) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 3408231) (lf 10066591766) (lf 3288473615)) (node (lf 62125695688745) (lf 1117005965339246620) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434513) (lf 136351925076026) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192074417) (lf 127558583386144) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5973155865) (lf 139647037456412) (lf 855785088431357984) (lf 5973155865)) (node (lf 34638307680279) (lf 126454441230366) (lf 34638307680279) (lf 34638307680279)) (node (lf 1117015867454570696) (lf 15435874394) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130775) (lf 1022435875822960708) (lf 16712130775) (lf 16712130775))) (node (node (lf 53328528793629) (lf 15301640197) (lf 101166881374256) (lf 53328528793629)) (node (lf 69823216672815) (lf 11677630510) (lf 69823216672815) (lf 69823216672815)) (node (lf 134705812644037) (lf 9372062995410194464846) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178761) (lf 91268860657676) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3211543) (lf 81373390077966) (lf 155659)) (node (lf 88255274414891845003001860) (lf 1080976069681348684) (lf 8560136028093227171896) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 8855401021365870575662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 1144031961552732246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1006739467) (lf 3162439) (lf 9932374036) (lf 1006739467)) (node (lf 11879620749) (lf 1035926877187244060) (lf 11879620749) (lf 11879620749)) (node (lf 13893198019) (lf 688182) (lf 13893198019) (lf 13893198019)) (node (lf 7584194637) (lf 1022401787874983958) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 3252619) (lf 127553416003606) (lf 12013707411)) (node (lf 3959840787) (lf 139646433181724) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486623764) (lf 9371954898024021098554) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007251) (lf 91266109538342) (lf 2007251) (lf 2007251))) (node (node (lf 86871821664394) (lf 98964972716084) (lf 14764605472) (lf 86871821664394)) (node (lf 136351858458776) (lf 8265105202209998159902) (lf 136351858458776) (lf 136351858458776)) (node (lf 6510305311) (lf 136355548954736) (lf 6510305311) (lf 6510305311)) (node (lf 1121531563521933496) (lf 1802339) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1597579) (lf 3326241) (lf 78070694543374) (lf 1597579)) (node (lf 127004935774371) (lf 136348368306260) (lf 118759872987196) (lf 127004935774371)) (node (lf 1026932878448541828) (lf 112162266251316) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835916005) (lf 9150666047623862812768) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000833945388945089052676) (lf 3391829) (lf 846758099175309332) (lf 81000833945388945089052676)) (node (lf 26941189316623) (lf 1080966172666970140) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 1008919572671742006) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523751535) (lf 137999044313114) (lf 8523751535) (lf 8523751535))) (node (node (lf 83572884127876) (lf 3359103) (lf 7010609509406131847194) (lf 83572884127876)) (node (lf 93091568025198314593337380) (lf 1144052852273938460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 117661569302606) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131093) (lf 1022420481854636088) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022454295) (lf 139646903238710) (lf 103365099356196) (lf 18144022454295)) (node (lf 105016045559987) (lf 9371972897029367824414) (lf 105016045559987) (lf 105016045559987)) (node (lf 8523472927) (lf 8855464088253328293964) (lf 8523472927) (lf 8523472927)) (node (lf 1711436586065756220) (lf 7231790286609372577804) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 319495) (lf 3211569) (lf 104463134605326) (lf 319495)) (node (lf 3825606697) (lf 1117015860944044039) (lf 1044943972181082182) (lf 3825606697)) (node (lf 8486430125394151096454) (lf 9150512901047276126260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579047833768) (lf 1022407284762116108) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113811198713999) (lf 3490139) (lf 693636808134836246) (lf 113811198713999)) (node (lf 105015105904783) (lf 112155823800348) (lf 105015105904783) (lf 105015105904783)) (node (lf 113813078204559) (lf 1117024657037197366) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718415) (lf 16845586458) (lf 17114718415) (lf 17114718415))) (node (node (lf 963857191877664902) (lf 1089564) (lf 120957285204000) (lf 963857191877664902)) (node (lf 6936804533563976614036) (lf 7896044219945569435678) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426865689) (lf 16912449620) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523817079) (lf 1044959920737026108) (lf 8523817079) (lf 8523817079))) (node (node (lf 34636696838159) (lf 1089620) (lf 103365233573926) (lf 34636696838159)) (node (lf 139100906021045) (lf 95663551856686) (lf 139100906021045) (lf 139100906021045)) (node (lf 811043) (lf 8486466157483194499150) (lf 811043) (lf 811043)) (node (lf 140204511772862) (lf 8559982881516640485388) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 1187975) (lf 3277113) (lf 693635708623208468) (lf 1187975)) (node (lf 3959808043) (lf 1008893184392282140) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 1135006070466101300) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 16845488142) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 3228009) (lf 6789194535126662774806) (lf 5435957261)) (node (lf 1369155862660448272) (lf 123151745450012) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 62128917192777) (lf 9298077849736501100602) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124990128) (lf 1022408385884373028) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12416393365) (lf 11678048302) (lf 1044936275599491104) (lf 12416393365)) (node (lf 93696104730989123407855638) (lf 139648580960286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9150593986187843141784) (lf 17046683738) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2039929) (lf 16845930564) (lf 2039929) (lf 2039929))) (node (node (lf 10625756950164884652048) (lf 15436128358) (lf 104465416306736) (lf 10625756950164884652048)) (node (lf 140200551866543) (lf 125356003328046) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229092) (lf 1144031961552699476) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293449) (lf 6936804511016068513804) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548883) (lf 3326231) (lf 6789077437138304417806) (lf 548883)) (node (lf 15369281699) (lf 963883579015348302) (lf 891813886658396216) (lf 15369281699)) (node (lf 55531042021443) (lf 1144009971320176686) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273498697) (lf 9372026971011221946454) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9597722763) (lf 3342663) (lf 90169885884436) (lf 9597722763)) (node (lf 12684927117) (lf 113254932594716) (lf 12684927117) (lf 12684927117)) (node (lf 44535388921869) (lf 15301640246) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177957) (lf 1022418280549646358) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161207443) (lf 3449251) (lf 855768595756744730) (lf 14161207443)) (node (lf 12148170899) (lf 1144037459110920220) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 113263388508236) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023635) (lf 1044959919260631078) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236565) (lf 1080962875541815348) (lf 1802272) (lf 18143888236565)) (node (lf 1531963) (lf 9298122870339612098590) (lf 1531963) (lf 1531963)) (node (lf 8523620431) (lf 139654620758136) (lf 8523620431) (lf 8523620431)) (node (lf 1121530463204868280) (lf 5534662810227242549260) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 7305658328797149446158) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1026938369496236039) (lf 12751339582) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 12080332852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915945) (lf 9372026978707803340900) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13758505101) (lf 3408215) (lf 990896381558767636) (lf 13758505101)) (node (lf 91277957943850287122169894) (lf 13825064988) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 990904631520952460) (lf 136347495596086) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449927759) (lf 1022418280818081818) (lf 7449927759) (lf 7449927759))) (node (node (lf 1237015) (lf 3473791) (lf 104463939911706) (lf 1237015)) (node (lf 103916265447603) (lf 8855247890182446678046) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108004270019068102) (lf 126457662455886) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8389566517) (lf 120958627897400) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022421519) (lf 12482723847) (lf 120957285564452) (lf 18144022421519)) (node (lf 105015911276699) (lf 9372026940224896368670) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288929) (lf 9298194953222417596492) (lf 6510288929) (lf 6510288929)) (node (lf 139104664395965) (lf 81373255860236) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1368199) (lf 3195187) (lf 107761669537806) (lf 1368199)) (node (lf 11879653543) (lf 1080990363332509798) (lf 14496235600) (lf 11879653543)) (node (lf 1646665) (lf 1026919677798547508) (lf 1646665) (lf 1646665)) (node (lf 1007725) (lf 124809334849548) (lf 1007725) (lf 1007725))) (node (node (lf 6420178585566483398790) (lf 3490145) (lf 84672461881366) (lf 6420178585566483398790)) (node (lf 131404458745999) (lf 1117004865827602460) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071970524325265550) (lf 113262180548666) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 124806918242336) (lf 1974385) (lf 1974385))) (node (node (lf 2214797335) (lf 5637373959) (lf 120957419438112) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 8855274911780210950174) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048137830297449857048) (lf 125358687682646) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523800679) (lf 16845865020) (lf 8523800679) (lf 8523800679))) (node (node (lf 87421577519247) (lf 14362001415) (lf 8560172046994641551398) (lf 87421577519247)) (node (lf 1564735) (lf 1135002771930923054) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 1008919572671840334) (lf 1859747) (lf 1859747)) (node (lf 3227907) (lf 792710503452639244) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1187973) (lf 3440955) (lf 7010456383720266088468) (lf 1187973)) (node (lf 1532075) (lf 1134993975837704220) (lf 1532075) (lf 1532075)) (node (lf 15638143177) (lf 9150611980239078457396) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 1022408384810631188) (lf 2056431) (lf 2056431))) (node (node (lf 9731956877) (lf 3506539) (lf 990893083158052886) (lf 9731956877)) (node (lf 132503030849705) (lf 136347495596060) (lf 132503030849705) (lf 132503030849705)) (node (lf 101553901350691461164236816) (lf 8412643141396086767674) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958563) (lf 1022421580024102948) (lf 958563) (lf 958563))) (node (node (lf 1269787) (lf 95666437832750) (lf 1044938474622779424) (lf 1269787)) (node (lf 31339772813337) (lf 8486430102297896402974) (lf 31339772813337) (lf 31339772813337)) (node (lf 50033349713947) (lf 136354475212896) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872496543863466164280) (lf 124809065988176) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2617548835) (lf 16644087928) (lf 107763951239216) (lf 2617548835)) (node (lf 139650796044462) (lf 138550143057966) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 1117015860944044116) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 8560136003903971360780) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 82472901722126) (lf 1204357)) (node (lf 125906229469349) (lf 1117005966212005966) (lf 14765457464) (lf 125906229469349)) (node (lf 97926090784102505085681668) (lf 9298276001523035996206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642341) (lf 1035953265466703962) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403045515) (lf 3539277) (lf 6789194534027151147028) (lf 10403045515)) (node (lf 1062946280492531852) (lf 126450682740764) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12248998395249496195084) (lf 16912449590) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16980484325) (lf 972859989528608790) (lf 16980484325) (lf 16980484325))) (node (node (lf 1220629) (lf 3219847) (lf 10335027226) (lf 1220629)) (node (lf 1482805) (lf 1135032458745249820) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 123158993305676) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 1022421580829409328) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025429) (lf 1144013270325116980) (lf 990883188492779556) (lf 33537051025429)) (node (lf 33539064422427) (lf 1080950779504443422) (lf 33539064422427) (lf 33539064422427)) (node (lf 8523571287) (lf 9371873843126332932172) (lf 8523571287) (lf 8523571287)) (node (lf 1007707) (lf 639588118269378572) (lf 1007707) (lf 1007707)))) (node (node (node (lf 303109) (lf 3227943) (lf 792711605111881742) (lf 303109)) (node (lf 1384489) (lf 1117010364258517078) (lf 127556100358206) (lf 1384489)) (node (lf 118211393167559) (lf 136351522422836) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835899593) (lf 9372026979807314968678) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81604190059559036492267526) (lf 3227993) (lf 107762072190996) (lf 81604190059559036492267526)) (node (lf 105015240155307) (lf 15033171996) (lf 105015240155307) (lf 105015240155307)) (node (lf 1062970472097415308) (lf 1117010363385823286) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449731119) (lf 124804905173018) (lf 7449731119) (lf 7449731119))) (node (node (lf 84023517546404981246148614) (lf 86863432089607) (lf 108861986488346) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 927828389891850270) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270018969750) (lf 139651802185806) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16980582645) (lf 15235219512) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214846479) (lf 1080966172666970117) (lf 6789194543922755797030) (lf 2214846479)) (node (lf 9224218816401005428890) (lf 810743594062610478) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101296856) (lf 1026933971449708622) (lf 15101296856) (lf 15101296856)) (node (lf 1139548161054572732) (lf 693631310576697356) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 335879) (lf 3359031) (lf 118756785979406) (lf 335879)) (node (lf 12416524453) (lf 783713199668314140) (lf 14765719640) (lf 12416524453)) (node (lf 7047028807) (lf 963869282344288308) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 16845471756) (lf 909387) (lf 909387))) (node (node (lf 7600842271574514024582) (lf 3424613) (lf 855766396733489174) (lf 7600842271574514024582)) (node (lf 8781505959783715651726) (lf 1008919572671741980) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412365) (lf 123157785346106) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992432) (lf 124807857881120) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410069) (lf 126452763508764) (lf 96762392346656) (lf 3825410069)) (node (lf 34638441930791) (lf 117658348077086) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043081) (lf 138552827412566) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798647) (lf 12751495230) (lf 7986798647) (lf 7986798647))) (node (node (lf 87421510402190) (lf 15033171973) (lf 118758396592166) (lf 87421510402190)) (node (lf 34638576082975) (lf 9297996778346138517550) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280644) (lf 8412724217184495861838) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3482023) (lf 120955674558476) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253521) (lf 3350935) (lf 792714901499150356) (lf 1253521)) (node (lf 12550758563) (lf 963865983540641820) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 9371981916323250487348) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 1022421578950361108) (lf 1859755) (lf 1859755))) (node (node (lf 1204243) (lf 3457393) (lf 103364159832086) (lf 1204243)) (node (lf 1080961229026295952) (lf 1035945568885194780) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134467) (lf 1116994970223018042) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 138003474579492) (lf 974899) (lf 974899))) (node (node (lf 50029725442059) (lf 1144009971790233646) (lf 120959030247456) (lf 50029725442059)) (node (lf 11511025036863824265240) (lf 9371873817837565493278) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15034196172) (lf 131956697071716) (lf 15034196172) (lf 15034196172)) (node (lf 136905775456473) (lf 2056272) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013838499) (lf 16912539772) (lf 1044931877553176624) (lf 12013838499)) (node (lf 1597507) (lf 7896134300734210031662) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 1117019159478976596) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260687) (lf 882782498147827724) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p36191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbb29c8c1eb1bb33764408538fa716049c9c6c8bd1007247c401538b88c6155a9c4cccb0fd107ce41581f29003215446a8800a70f040409e5385a70a16242c5858d1ba94e169c28de30b3a384a9c2c59f0b46372a9c1cdd70b5238229c0ce0f0b2237729bfcd7b1ac6167c6aa4a538cee294c37752b18f4a4ac296bc16d02911fd696b87f4a6fb245c431537b8e76241e48b89070e0d4de63fe9377921e22fa9bac82726e724743fc537183d64dae45f8dd9921e20aa529c7a50f4e376452982f507ee3d8a529ca5319d14d9e9ab88789bb31e946cc4dcd914a332e48f87f494a70f7464f41938cee064c31c86e8943b19dc505c6430dd1064e0c98f5714161e9c6704a0b9b060f2456041938e161c4c0c9878f0c62190c3228791199619dc9b3936b0dde282c2ad93689417282c34086771b9a022c95b805314a628e47ba84d7086a28726e6cf7f0d0219dc07c8e6f09b2131c6e68dd8a6df16e47bf536d8fea247c407536b8e161c4c0c987910aca4da62c08f92a6cf332c3d28d849b9b167c2d18dcc9c9322b42874e3b90661fa20c9c1930cee1bba3f6c06b0fda23020c9cccb1c42282c7248193078638ea952d2a50fd54d9645f92a5921e229a71dc78b0c62190c13386110f3227ac6be8e3b126224843d78737254a4d8e17e808a9c771e946c287570d6a359438e871311ca17ec219859f0a6e355a505cf7f0d02012402184b91ede397c24d8a0a9c4319dc3744e1580a60b8a688c7fd106b243c41a4ccb8e3619dc38586390dd60a342f74b1f82e6022a0c9ce210f4e344458f81811d9e3e4c71087a70f4a38ec0c88ccb03b2167c70a85810e3a1c4c9b14191832600ac0c84ccb99963d8a9b1c55b0a75332e3d38d110f4a38ec1ee8ccaa6c315742e2535f85ea1b1c16f53178f4a1b4498b535d90fa220446847cd8f4a1da436487cc9173245c45c535b910221f29acc86526af240447552ed8f420f7497653558f420c1c1ed83a4a6a7112c304492f925e21cc3e3c79d0f8e1bfc1d25351a51624829a7c4351ee54d363d387bd0e220eea978c5cd25e14d2e21a85faa693122425a534788ea022a9a2c8271033247440c5343905a4d063f6806aa67f20ac436c90f10d94cf6130864e90e32354438533b8f4e0fbc3e853398c06193299bc69b0dd14cd647a8668a6671b0c3e549238ed61f2a3eec7dd12454cc613e8686a65f1e9c13e83ef0da21f4c38c83c0a65b035426c532b8f4e09f41f786d126530eec38c87d2918f24c446348d78d861f423f0c7e111ad15ae08981508acf159c043856a8a7f1e9c1f887d28a7314fc38b8538a64f1af43ce875b07ce1f1a992c6c50d0d4c8e248848f006d4c863ce87ab0fbe4c7298fc44b09a54c763ce87570d6a1f1a2ffc5cd0bfd4c6e2e986cb08961db4307531989124bf23dac6950e6a1ed298bc3ef0f994c5612d82550bdd23c62e985d7046d1f963f288f10cd14c4e3d98669124224c447848cf8fc2233a464c92511914c46246848b006d4c3e019818e881b029c206811b006d4c361e886a705394c2e16182fea613184c2fe530791d224d2982c5d50bae00da981c9291137240444d53018af61a943e052ff8dbe248c49288faa5fb1aa496352fb8d5e4be63ce87c6a5ef17443a2869f0bdd4bd68c090b903463ff2425c0d504fa0fb416f48458ba21a8c96347dfa5d224ba264c5cd10ea21e43ee87df108a239c47a82bd0bfe132433447e38fc6212a423c5fd108e23a648b88e8a5e709bc15b438f871e19a2978c4350bfd4bbe07d82fea5db0c1c1d2489984de0c1c1d644a18942231c4988898a5d7231c974c93112414b9e4808848a5cb08d43668238a5c7015c11a86cd25454b861c1806b10de1fb647c87eca5bf100c2274359808e09540fe8222869f0d3c3888358a5bb015c12b82c304694b6e0ae8103024a07b496cc80325af247c41452d581d607a2088c111021e1c9a969c31307754b46022874302694b3e022816f01154b36301847125714b2e12b82550539460e8c1845b08b246128c1d18b08c2460a964c6a10d36192a963c7a704ee1a1a962c6cb2587122434352b980ae4ae2960c05704b2022a096c10d02594afe1fa86d107f14af6127837ea57704340b7812ca54f4a9c17552b9847200d422852b780b211c404552b5a3321b6c8c952b380864aaa958c7a707f14abe2e987a50ed21c9a956c34107154aae086834502594aa605c86a905394a9e4278833923e20ca951c25525454a961c4863918754a8e02b81fd04714a86161800780ae095c11d40018026001c000806b086e1f9c447c91d111d4a7e3f289210f654a7613b82a3053a0efc04c929b81f602e294cc7a30d3e1d143de5297a52a1ecc49087e510e6240c1d286650e0d4a5632a865b0e0e0e94949c907122e21da948c10b02654a3e03f856891ef227433487e111ed4a3636984dca51724c443952898f3a0c1c3ad83ad24ee1f1a943c4df08f61282942c445006d4a0e352857ea5030c4c1ab527f83c20b1c0ef527d8ba217b293dc811121e1ff293cc4730f1949de4999275924a21d2939c305074949c623a864ea4df18443bb48a38ff22474451526d8a9a1de2479c66912660e3e49288f2871b0e3c042838ca4d71cac34a87aca4d30c1c1d55267863208e2932c40308da1d042164649926224ba22ac40908a9191e32380890c91) (ReplayFast.packedGroup 6 0x14c06f460f8ba6183a948c0452521052e02a814a829b01540a6415180aa05420a7c055029d037602980dc81af014c06b40d980a60362098c0450261052602a8148826b011409a45ef8ba217ba2f9c5d10be518362e9860c8c17174c30546098ba61822111c047044510ae024842a88530124214442f809210ba216c049085910c6024843087771e9c1dd43bd8f4e0ef21dfc7a7077d17c62e885f08beb17442fa47c38f461f0a3e0c7a30f811ef63d187bc8f771e8c3dd4e298f3638a2014c047005126c634b89b09edf1a747b748f180ae23c2932c04924c91f563ea801a8aaf03d42ab53b781ea4b829dac0f101ea45a22abc45b0aad4ece06b80a12763028c34342818cfe0a0413f8727275f13fc2808036815319fc054466982c2010433440a98cfa02a498253ad8d6a17f29d5c409089d4ea638687150f194e9e05180d8a74b014c02b82dca7471d042e885ef0f1e097c8e84e298f3e1e7471453538ece1b142e9863126a51e5e3cb80590a714e8604592b700a6136a9cfc5d70cfe088c14f527985fa4a4a2f6c74124f217b29ced12703323fb29cdd0ab032e44b29ccc7670a761c3c3c847978ece14e429d840b089d1e563ca87090f2d3fee7fd90b7034645fa9cbc46f08e6103a4d5c56313554e3e0cb81a31f994e260b6816b0f214ba638c871123a31e343c781730715471e2b285c4a33b1b14888c48909b1426e2b08538805301cc01482229eeb2db46bc81e71591282e3628a0a90fb21f44408f7490e71e6c4394fdb8b9a1ae43af8fda9e131a44399826f07c23c227edc2290bf93c2635e8eef8f363f6a73bc70f0a561e42475c7330d221eb63cd87ac90eb174c974486584ee0a7a036cf6f00d91ece8d790b50656484215dc043009212fa036c9fd0f3601244d88045008e0aec38685d30e46219403689e912da26d44f789850d221ccc1ab835513460f0c1b983d9060e08a43af87b306da4df44934865a13601b615d85d313de25b4036807b11e201e40228047063e268c1c582291e1239dc1958eee857701244d8804500da0084023807b03260aec9c487c5213627a44b689b5130a172c35e826f07c208d44d183f725d21d6c18389ef045247448ce85db0bfa239c4758925120221d443292ed06da0f0c1b9834ea137261483fc3cd008a011c3a192809093444483f819d1fad0aee4fe8049136201b4010807b046a4ba49c782bb1091218e36284da90931f1403c831f00f60e2c0368021046a011402383f712da26d44d189ef07c208a442442bb80f20c7c03d838b00da008411a8045008e27a44b689a313de0f9c11482bb1093471c84d832b23390aee4d1896d13de08a418186910f8a1cdc1fe83e70eb61af43cd8043008e09dc14f82a305ca0f0c1d887b31252249c48089171092218c15d8371017604dc0ef47af8f361eba939c26f24e54e3e0c9938994061d8c999536fa11e06747f152e98c621d9450e52a5850a1a1a88ad115044a0b9415b529fa11e4a6e7f1819d223d4a4e36286eea22b18c436086ea9fb71eb4497d2e9125d228648088a09f8f23d47ed819d222923d60cb81a31f8d21ce94f88728cd3142c9c744998a521c9a24ac6930e76172c3d0826f060a0e9443988791262240446d88f50bbe19a424c84951ca9466e3d0826f07b20e927bac93926393dbe021804705ea09cc14f4f438cf61bba78dd2e710f13c169498706908f1ae43af8229108e0aea755d38900d53a36024924c9c431b143744a53808e01248cd91cb0bb6472250ec6c10c1526c62e887410c7217b2470c90111c1064e0c9804300921a0425c80430092271c7bf8f6f0936397a45fc7a50f4e0b1c1fd482f96921fe61f48c868fd71ad42fd4799921e1fac0354713915607ac43f882e8aaf13d428fd2a500d5064e4d8870b143a388432286770dde064c529851f0c6218442ec87990e3e1b5c3b78f7f1dda155c3c58713011615840b681711d1a22fc7ba845b253600f4755804d1e86058c7bf80f30cee1bbc17a87f9006a07d42168f1b1e0a092c1958e3b80d638ec1054f1b9ede3aac7a18f7f0d020d641478f1b1cbe12e41b1849b19154a6e39986910b960d541a98205078617843d68f8d91be245c49348bf9d1a00f40798451006a100c7b7846105ea1fe6755804d1e86058c11b8f1b06c6091497047139e86058c7bf80f301f603e417c8e5f1cde023c025871301821fe448e882726de07c2389c7a50f4e06b40de83fb1ec5155e7bf870b0e263bb4079876f0f223e3423381650b7613d4453890f117e155c2aa85152536114401984031ede142c746816f025d4a6e28d8f7493631c2c3898a1d1c42191433b86ef0a3e18c436b876f09823dfc77680f327321e447c681650b764e5c7bf8f8d08ce130438e87130a2a155445f890f114e13dc94d89b10a7a03e40b5808aa537124c22792df005e3dbc24d929b1cbd4e667bf93990ac2022c07c84c71cdd4e667bf84c1272f114c2618f74a72b14bc0f2536b83e24dac2aa4a179176203648e880c9357159404549a7a6ae233228fc6770d02014c02c84d7134e1e2c4d589b10a3d241649289050e0d26c67bf8f75098a39ba28fc71d00aa0164389853d142e3e3428f8f749357015475549a78d02014c33b805909ae01543d289a71d5626ac1b18f429357015c78d49a79356269c2d189b0a72701ac3f5890f10a2)) (q (ReplayFast.packedGroup 6 0x1db42258608a92f11dc32854958606241aa49c5cb120d52461e38908a91f1cd43d7548d8e8e1ef2a45c73f0f2152263a88906a90f09cc150548584e60b7aa41c2730d0d52060c183aaa8ff10742f2547d84420d5aa3dc3b30e4d51e69918686a8ef21444368384a7b31d249ec428185020efaa27c7cf0fa21c64a275273891249ca306c7410c1951d63088fdaa8e71d8c3e75471812e00da60dc6bd1835501e39b9406a8df151c286546d82d20522a35c2210bdd51a63af946784523f6c9acd35906d951962e6875f120d344e1ed8d12a8c7184430544ad895a1a1aa30c3cb0e6e1ebaa2fc7ef12414d0e9a181e8a8bb02240428570a8b71cac9de54598d0a0a82a2bc307074d51560b6814ea8a7096411d54518c2217baa27c67b077551360bc83a6a8970c4c1a9544987620642a23c221288b1a8c2fa54438cb21eaaa20c6d30d0d50fe27c850ca87b0ec41fc543b84ee0eea28fc3130e4d13ce28f84f2a87324cca1bc7dd0f5550d634894338e661eaaa18c0a101bd50be13b92d28c1b1d94306542d8c5e1e32a15c407085150a63b494278d921f2aa12c881114d508e308878ca83300b418e460d8c5e1824306866b0d9a4c54a0c8234a84318442a18774a83f1f7c3d6541d8f5a506e45a892aa83307f42f75415860a0f1ca0a541788061132a0ac7ad26a20e9aa09c41d0a1a1274a08c89b1165503e2bd93cea81b096c11a540b82de0e2aa04c43309a5501e1e587ac90ff107c43f806aa80b1a7c3a287baa80711bc238878ca803245c9ffc77527fb236448845ed8c7e17b2213c6a1084e49f29fdc27d05c54fe61b98350a7a31a7c9e853f7813e035a9fac73f269611dc3c853f38fba244a9f8c47b26254fbe08993ed82d605229f5c1730ae14fa6133864aa7cf1cb430a8776a7cb098c1c5427b85be0b8413d823890ab21543f453e382de04c29f0c27d07754f7e04f80dea7bb1854956c69325594f6e2bd85c2a7b308841a853d7a5d61eb29eac41d0a8a13e439c850ca7a71a7c93e53d18e8a49f29e7c6a50f754f3604f80d8a797122426953c98da24f1e3b187caa78b1b4449153c38da21f429e0c5df0a1a22d447153bf8afe1eea9dec6950f554ece13783c90f5a4d441d453ad8d4a1ef29cfc6cf12454c4e3cd826f07924c4a9c3d0330372407a9a5c73f0f1d4cd6132864aa653044c0a4531f8e5e15343ba52db8fd2215417752ad883a177a955c2650c9d4aa63b1929d8d9e1f2a94bc0f901b9135633c84d4a52b100c22852898a8e1dd2264c6bf099149ce365931e8aaf01442ab52698f4e4a7273bc79b252d24c602993b2924b17449cf491f832e4b6a48ec0432551195e32b92948bdb17442f648478b9a211a48bc75d269524563d29328921f0f74944490d8b9a4eb2485c7171ced23d60d288f492131e849394903809a4e1a3f5c5cd0fd524060b5838a91330f6444c48f982de4aaa477c25f25590ea63d083a88bbf172c2ef4125807a04922fdc5cd0bf5083601f820c841f00fc107420b807e082a210c0410841107e020841e8847010421140b1807602c2056c03b015902be01d80ae816700ec059413f809a04fa09ec04d0279050602681408277013409d4129807a04a205fc04b017d030e02580c28183012c06040c78096031a062c04b018908b6027822c8457013c1154211807e0842093c03d024d23963d092688873014421c443b80a210ea21bc051086d10f6028843c8bfb17342fe48af924a22ba46ec92511b91fbe49887ee91b324c4472485f9262217a3ecc8f90fb1222647c8888908323e4420483791f220da429c8f910a51ffe47c87fe915323e4454489591f222523ebc90f0fad224e48788ee910f243c443483f921e20fa408c90f1021201648788049103243c44948679102219a412c881104922d646c88b4913b236444e482391b2208a47fc9012669237e48088fe91ab245c48a485b922e216a458c9171161223648b88de90ff21fc44648c590fe2312455c87f1155225e43f889690ab235442a484391aa210a41cc8d510710c4648f8310910b247c44247d5923a1f52469c91d11a520f648e883c8e0f2434383485792161c1a3f8c9090e0d1fbe48187068623215c188406b8fe201aa3f4c7ef00d51f9e3f4806a8fb71f9c035401b8fb6006a3ecc7d900351f5e3eb801aa77710743498739094602ac15182050bc94c2635685cd26110e963d083a4875b1e841d643a78f420e9a1d5c7a107551eae3cd87aa8f631e6c3d8526b8f3649aa2bcc79f0af117862e585e08bc7172c2f145e58b9617929d5c05927554e9e02993a6a4f31a7493c53978baa4e5a96bc05525ad28762e98a1ca7731a6c94942bb8d360aea0c9c7a303254d7e139935e91af1e9446b53338f4a4cca99dc6d12675248e3d28922a5c7095497152e580ae4b9298ac5d126294b7e02c92dea61b09dc986484b8da6212a2b5c0550ad54c063d19300a5a71e9c96952bb808a4aea966c25b259904b6022812ca56705bc959423580ae08d211bc057046d08e602b8238847b015c11e445180b21142227c059089d113602c844c88a70164229445580b211523e7c7a50f9d1f463d287d08f971e943e547d38f4a1f4a11dc0570475499e02b926687831e9c1e047bf8f461efa05cc0430171080e2eb8202881f17542074133808a04ca097c045025d036e02980da81bf) (q (ReplayFast.packedGroup 6 0x8e412d825920c61e34824877313f1016e028905b1cda39bc29a95750a661c9c28a905f0b6e013c81e800900b6017422586032bc250a4831862b0ee641240b5956102920c7c19b833b035a412c80781f1034a224e4148803024918ae02d805d00c229742aa8a2126ee16bc0a8405fa0be013c81e805120b628dc2fb86030c0e578402f906282a320ac0f8405f9cda39bcaba85b7009e40f4028905b00b60174030805f2bce41243b98a31029a05440438169035a403c0f8850b1056415c44984030c56176421655e782d655840a68317022e1c9a51bd05f009e40f4028905b252a415caf392a3259a40d42f990630bb628a451b854714a9579e96695e702d61e52af3c14d259a00c43ca95e584b208e2af1c10b02d20532af0c6030c0e1e32aefc22306b2098430555dd863209fc1dd540d8c1e503430455db8bea098493e55d98d520a8aaebc1710259564e3969592abab03ec25c55d38eb64be2ae8c73f2949573e36086310dd1573634c86f3879e5232378c6f30cd61bc248bc5cd122d572e9758578ab931b3c29f55c78f5657169f98774ab870c0c3b087eeab83112ca4c95bd0a82183c96b825b006208d2ad6d5ad0db9500635885cd0c325002adfc8d9124156f6225876d0a6d07ce3cc81f2ab771a8c15055b98c3e1dd2962c5d3258956de20885deab6b4d6c49c92f8909f03b417580ad1996213aad9c77527fa17eaad8d2f90cc20e92283c85b11aa241c19885070ef156be3bb95ad91aa23f2ad5c62d2b531b0437455a78d86248aad2c7730a19568e47f87f0ab43536497c559fa85610a42018536919b2384466489d913a238aacec4750861565e18187eea8670dcc2a1879097b71a34a198bdaa7f324dc49a88e111aa17843bb820527f12f6e34695970f621eac1e4873517b5566e38c8350ab17562c49b55978d1a565c1e187b0ab330c4c940835102de04baacbc68d0f56518439486f517821a34357827725a60f5c97c893711be565c30886df05ca2fbc11086a30539565eacb822117dd565eab18beeab2b237447d5503aa0624d2ac8c61f0bc256443bb55938c3e177aac8c8dd1225526e470949aab1f192497c558d87921ec2ac5c8df0dbd56261e48a7aab0f1cdc1e387aca8d71a8ca3555858e6a1eaa476cfdb045223b44338370ab074b5cac0c115022e55fe3c2877f0e4d050e018802b02865382abec0e5036207a2abdc32b041555e60b587890f0655de0a69575822e04543935573812e03dc05c951501ae55c624486d32a8955be119956d8d9a0b6a25fc66b0cf212e225bc4bf0ce212daab5c4b309561a1a389c0f30e2613c2ab4c31904fe0efa26dc4630656136c10588391115559e16a9544aacb17e411655638d4617baab0c16b04b20e42961c42d08521a84961483d901a20f409d822b035a0a9c06b555f8c021344227555981d600ec02681010fce200caac555d8ce61a1425d555b806200b40ca55598346049aaabc103032e049aaa0c78b08ee19342fa878b2a82555634b864ca59311c430192c92586113aaa9c897102d136e2858401083d135626a84daaaa3193c042856eaa43023ca9080beaa9f47ec2659042a9630214a58554d82760054115554b88e2114aaa4c6d107e61f42aa3c66b0cf212eaaa2c6a9290523be477829eaa87184c21055418f16193aa9fc11325ad54f6a68812f0ae21d0c088550b8d1a542aa9dc08905fd54e635387470f8554de125803f009a05649a05535823202641d98194aa674d5c3f8553182321c9aa97c255046954b62f48650aa57003c05655298a5e0532a93c5150ad15496086812eaa4717a421655218ff602c2a8fc0990171547641c8808aa37100c94a862f0859546604780c1015e1fee66587fa85131a8c34382890bdd203e092880f0279545e41c88148187023c061481b8212061c09e88111035545604b80f701b11f1e324928b0f8d544e3d0951111fe21e449b87c6aa231bf4381950fa5f249de93b83a4a50b4ebca708537028e4a12a86c25d0445542e97f87aaa98b4c8ca625509836e055ca7981090ffa204409e534780924d1a00bd34100d6204c44b813f002e10daa83c5e9086154161fb80d507f1540e46a8776aa031ce439d872d18b153fe32992f8a9fb3c1448454fb8fde2442a7cc3071ced53de7c685dea9eb039c072915ea9e7024c06054f181e603a481454ef807a010401f9090a9db1b1426c54eb82de0d5aa74c2c707f93c4e7b88f130bf23e1a45fc0f9058e22fc49854e7810e02241c954dd81025372a72c4fd09f237c2642c16b0725317662e8c850e7a381a62ec72f0e623172a71d3f30f5d53869d7853aa60f1d5c98e93070fd5537e08e8036a9bb01fc1c942b984de0ae2a6dc08707254a562369294a9b3235449a54d783ee082aa6ad27d084e4a52a66c277299a5292a69c13304ee5322a68c1710269533e13b83bca99b1c441df54cb8fbe1ec2a64c31b077d531e2a2812309f2143a407c803101d53163658686a98702640c754c1838640b2a5fc85b066152f63a383cf06261ef433983bea977048c19854b986065192a5bc24d268152d639587aea9671a4ca3f54b180fe0bfa188c3110fcd52be23f84a2a95b048c28854ab918e207aa54c177077d529e39f878ca94b1a9c1e887bca9471a543d854a18226052aa4fc67b0781527635387bca93708142f054998d96) (ReplayFast.packedGroup 6 0x2440d780ad0feb1fd40f54a8b904e203409d4a3786f22a4a26dc4db07a6110c33a85d10ba61c34353940f162628dc323864d04ca1bba51bce810e2a19d433e85d10ba6175438687910ab6534422884d31eda3c0c7b98f7d1d160cac2618c451896107462344db8e2a4fd423a847108ee022404383d31d0219d42e885d30bae1a9c32386ef05220bd409a82371eda3c0c72e8f8b1ee63df47458f190496126c0fb84da931717442e982670c9a021c1ca44958ba2175c4c54443892a40d422185d10ba635c46b986151f29125681a84430ede0f441e983c30e2a19d433e85d10ba61a9c3088647146e193423a86ef05220bd425c84950fa60f5c6b88c391ae6337c68f8a8b17d912562e885d31ae230e46b98cdf1af6347c5f686b507c2125251bc6a704ca110c3b785d30ba228dc323552986f23252a35c02b0171500e75b8eb1065639c299cc5d32672186456153c182ae04f29d4c17307294b6e07892daa707065c766503588861dbc3538a5d27061dbc2e985d10c8e40d47ca53838cea17442e986e90dde0bec23b864ca06b40d42e885d31b0e18546bf53398ba2174c82fcb230c2a2c6a81ac5d10ba6186430f8d7c9ec3033426c4f2387563c7e33385789de32aec2c48abc9d0317442eb8261044539be349841d2781395e2c48c369beb142c7b64dcb9eda142c7c54c7182461074740444388863baa635c2fd0ddd110e22185b91ef92c4e2e885d50859251666580ac9287250c4a2808a95171ae424a4a5d9f163df42dd8eea94ab0bec13386ea949f0d8c7484607808a181a526c5d10ba6290658e8b290c262c92518c16f0269264e4998925a4ea0e9a43ec5d10ba601d4039864a90170f8443e8908888735dc40584429113395c0d18e8690172494148880b11121a9c1e987150cea19fc2e885d313264d2c9fa8a370c96096c16d8a30946f19d4377499398720a4414b86750cfe174c2eb89930dd619143c58a4104720b6a4c9c5d31ae617446b889e313be35d430985d10ba63e543c593e908ae264c78f8ed51de23c8479183e301e608240b28a298f3205424c9ca291dc23bec7ac8f7701e2264a514c0f51dd63d847818f8b13270f84104816510ab2154175492587a61c544c9880b11120f4c3538a29124a279451b492593c217442e98081124a0bf499a8d711ae635d45f6861307c23d7251bca291112202c4f0867f0ba6175c3538a41144228dc518c7152696202c444825b146128860b9808b04c62882520c7150ba6175c38693a90f22099c51bc2371463174c6b98bed192a0f841148f0c9453202c1e987150ba2174c38686a714620bc45144a318cea19fc2e8829f06b20b6a514c2f5266a4742510c25f053d264e043808907164fd2405c3d30e2a19d433e880b01124fd44808a211452134c4c94a298e2a1c34a014a218e2a1c842af853a93f316a45ba499b8b5e372a4c5c25f0445202e4c5880b07ae1c3435383d30e2a19d42e885d30dde4fa43c68173133604d4745499b9dd622241e983c30ba6266c6388a8b032e4c7449988c924ea0e9c1d487050cce15e4635499b91120f0c2e883051442266c588819713f1266e4cd8935263928862e98b13024637d24cdc73b060a1e741e185c90eae241c4cd89f990fa0e9a4cdc1970ae62c1a4c5c80b0e1a0f441e9871504c6262c8e849938f8a4e149c1498b8f8a17442e987ed27d1202e35387c507a21c549a5880b07a6021455f8c39026a3a2c0918d4491130f4466f480b8cea17442e9864b0dde1fb617a83f68f0f076c26e462b84ce0e2a303c10d01324c122f5c5d10ba6179e04380850c95110e6bd87150cea1f2a211c6af0e9e4be220fc74928d500260268009203d0d363f68552868f19ac33982de82531a8c93e406182da54a202ec0330299016e0b6852f001b11bc2b6400980b6014482d83470a5e417c221834d201e002482b9265080618143a485e70bd6418a004c34d201e014482d83470a5e417c28a805b009e40f428580091316003421185d906b240d42ed832b20c641243c39560801b16d482e40098a161454006800900ba018418f87470252201c4058889118a107c2a984930b66161c830434d8886014482d83470a5e417c02d804f207a4a441a683490e861d2481a90490c0a415c303906304b64ce2303c7730bb62952302c4030859110e028905b068e14bc82f851500b6013c81e844308e211b4951906320ba415c81a85b50bb6108c285900f25221d242e28a4c8847003402e80610aa6108c44488c0868f016c027903d00a2416c96690630c0e417c1a38087011211b40a690570062042c11c900f0c0a142c5188773072641221a3c60720be014482d804f207a4b348318347029a05ac82487950ee628c452085450b8a293a1a3c05b00a2416c01980310216114480786050bd61d2421690570a1628c451487730bb641241a390348bd7016c027903d2ac241243b98a311336142c1959057206a17ac216460580a2416c027903d0c0a1c243a192650e82577c82b90350a16176c514460780a2416c027903d259a418c02d816d08de05342b6810b0e8649943c48741201e415c8248359206a0cac2ed899280b7013c81e805120b639bc736805b02da14bc237814d006655d4303845080b7016c819405f8a6614d4393405ba0be013c81e805120b639bc736805f0a6614d4393820100b6)))) (q (q (ReplayFast.packedGroup 6 0x1004b12565389865892b28c04108c24d023fac7f5015d593e237808aabdb024caf655fd833200ec07981572bf9593624984f0ac974d04b24c82d03d5591e0cb81af03d53aae0ce809101de3aacb13564586560e12b21c76f07190a9628a93c085370a6c33982a4ac83554c21d563f8bd21932b1ec6030471224e44981eaac7758dc9e0563982e60e4ab1bcdd903e158d60ce960eac6711d4216563188e21142b17c4af017158b60b9878b08ee15b2545ca8b03d14b6609292d903d158ae201846d085158a62398568ac4f03bc24d80aeac1f024405755598ed65562452c8a7114a2204665960f2c4b116c21b539182ae06bc9c8813c87070e0cb11c8711029588604780e301814cfe0f4933f0705587e089814cac3b025c07b80b8ac37075ca5056198a4610dab0bd51507da110ab0ac10b00c1584e36787d0ac231184278560f802602bab06c0991239582e0868f68ac13007c013808aac0f07fc18e5605803a00940455603822204bab00c45b098613c2affc07f010615c2afec04d035e4d0aafdc00f015d57e62578428abef1d9c3b2845090ff0144200887e86730ce411155f582620cec1a48726abe71b2c30553e386864f8aaabc15d2aad57c61a192ba8137026c04e8686abdf131c0df80c0aa4711d4a9155ed898a0302af5c4010bf210e2af3c1db27ed31ae34e8c6aa94305b4a5055598d9e1f4aa96c4d50912134caa386d31ca554ae0b5839304b2098c170550987e608d2a75c72b0f59536e1e99538a7d31a5c71047878d9e1e1c3e844cf899e134434342c185820b2c34353ab82060cac092538d810a021c301864e9bff09146ff538b88e2180c9d5538388ea54b23f4c7e910e20dfa947c083010210b481ac03504453e8e0ab8109035e4e4409d4127824e4e342a94f8784960d841bf4f6982e204ba7b3c083251d083e12081f7041d001644a9341000a10da514c0f114513d9605082c101b53c5e0f592d9024d3c4e020846326813c0604980be91eb23d47d1819b1f593bf63a387450445041e353870d020e1ef277cc29d054603ec05c48dd8bc223744734ef58b6e3e1a779c0e52a113ac673e8a8480df014c03782e305fd20be4178ceb19420f6c5b7482f905e0f741f18b3c9d4f337c1ee8c949cfb2b3c7798f2f065a39ea734c0e51cd102ce24d80ef016539d60aa8101027537fe1af837e9bfb17442e98d811afe36e630c8d7c9b67174c6d98dff083a36e46dac6131b6936ce30f86151b6610746fe4e718ba2174c6398c770c3231d2510ca211ed211847bc4015802a082a72dc32d29ad395607b8e53812e035a728cf2f034e3942727c04700860a8a725c0eb1c7702440564df583362afa6dfc5d10bae5432640c1710ae131f6239842c95e305a4085812e95db0fcc3e94ae1990231f2567cacf1cfa0c9c73a4acf86520cac77a4a898ba6174413394db0c9929361c694eb0725288623484651ec927460fb8e3a9317262c0d2819b1ce1262e73e81971d71255e0b79524917b03ac0798e548fb303e416382fe882b105472981a31cf910560d284148cd3009403780b88bbb0d1424a44db84c60e4a250d46b025d110e04b80da882b069c72542098f32124c45384f0840f16e42db8f768243204c09e410789b6041c0b983d3092a110c33a867d0cfe17442e985d50e1a1a9ca0794d1085e081c4c58c4b1b7e0e54039807b144202e404b84d9089e0482103c4950ba2175421785d30ac6156c3c5845102433a2c33a867d09a617447818f6d1f2a3dcc7be85db09862b82083c3d309b6110c2d983d10e2a1c34353940f146229343b7878d1dd63a2c7c5815d0ba217542178495020e048477c8e4f0a164e2c07588bd0346332ca95866882431284083c121092a28c42e885d5085e53bca8f8f6d0ba2142c0838d4319b22ae40c08eb0824319d42e885d3010631ac9f4410782ba118c285938b206a041c68c89d11a8e23041048207024210549a087d901c2023405c41078a162bc44ab8a89159e2bb42ee8209020d12862e885d5085e37d42504b1991fe21e41d544a1892a28c42e885d5085e53bcaf38af112ae2a245678aed04121a4c7b6810788fe0574231938b0cd223040818107268215e407580f30941293677583d309b6312c4c586a7088628c42e885d50e1a503c21784950cea174c2eb8a4d1c422954375844f072a0a4417a815302d608dc7458e5b2bce17442e98ea71bea3bf47b38f130bb62c62753c5d10ba62bcc578861515ed396e7c38f011d4e3da472d8f1708c6142c1209558949b0f4c26d8dbf1316110c518870d281e3a2c9c18a4d1f294e0e0d193832a3e39726dfc08100fe0e52625c08701120e52570cc4b1b7e048c57055e98c26363a6ffc5d10ba638046fd86131bfd577e09e8a170aa5136e26d8f3eaac3043409953398c263622638c6190c3e2c6226dc3d318e25584353844309b657a499c8eeb2bbe17442ea870d281e3a2c21781a31eda397481a829706563c0aaf4c6750dd131c6aef84db08860f4c63855e783463972638c7150e1a503c3c78c709903184c64055df9dd6058caef4a4da6722932aefc3d32522110c2d9870d281e3aa409a813300fe00ac08680b91d9a3974622c199188931c62e885d5085e2b1c6c08c3f1a4e31c46a6556189b63e529facab5157210745605035986630ec20e8c2e988f4dcc05f4c4581d6) (ReplayFast.packedGroup 6 0x151c287573384d623fa888c6cf22215cc63d088cb11a2241c9ad86650759141e3978506ae5f11cc214572d89f6120c2bc56c184ea5b02b95c4072e4510162e886a3288e1014b915729808e010c14d5727844a182ab92c4072e415c8ea23841f2e4311d4214571f891212eaa3ec74928f952563aa9494ae3b1db450e482390ba208c0d5571ba1623fd40d19174ae3306a48ba5017a02e43740e8902aa02f06ec0df9016ae2f067c889571584ee0c4c1e683bea85f0f34a1756e584525b92b89c6190dbd12c625484b10d0d5c462e6875f04522182466c739083a2334b87c4fb2e115c363b3853aab231a2cac8570b834a069c7da570988fe15e2b83c09b01715c160d281a71f555c0e77c809905455c063f788da919b23342f256ff89124cb2202c4050d0d5bf635293488bbf1ce4345861f09f6107423f85df119a15e2b33d667077d5bee31796f98eca182a987c02f261d5b4e1f696d2915701ac45584f08bdf17bc2f9846d08061a8421456f78ea6151c3bc56f58c2208142f7525d82e204c2224c059089200da79cc54724b93cde79c8f370fdd38d630c8e34ade754c40c756f189f615e2b77c05500a60792b76d62b24fa11c4b7356eb80fe036a668c30319a15ba696b8540adcf576c327927cadcb1d4435686190bfa4ff43bb56e3896e12ec0249310adc300bc28156df8f3e13ec48256dd8d460a342f785f508ea4aaab6dc08504b204bc1aa565d8e5e5972b6cc2f510954cb6369932cab1709f41f683c08f8715ec3e1549b8c3e1cb4345958b08460b9449b949b05395b5e2388650adab1a74377559b8e12566ab69c27d25a55b4606684d481434f7c06f80a1077d052e085814aad9f0c1c0c184fd1e0a515ab66c6c705ea1a74375829d0c220814b6356cb8cc24be2b64c74f0eb632dab63c6910e661782b5fc2f52d7d5b1610a9310ad8729341a856c1842a080ab5fd6bf040a1784308968c9e27562c21182e705d224dc78992e7009e012c15e53558f5a4d449aa4f13884624dc470955f126a2354ac5861f0e9e540c3ba81671e2621bc95e56bf8d3a09dc14e56bdad6e55a2a81c61f2a06108a58cc26f0d721e8458c56bb84ce1942ac5c6af0d16108c30f958aad7318547ed5115a22a21d2a86c6a92bb2543415056b7805a00c40c755afab5e1b7aac3c02d04ea3be29a6c6a704ee4d3246ec68b0c262374b5a54d9a9b2108aa0fd41f25f14d663af822926b25ad2a48d58726a25242b5ac6131fb5513618283c528995ace1bc87550eed4b2612d92c8a98b174ca624017809a005a140c7a7050123ce3ce88f2a8731a34a1c566b837a59aa78bc15d1e2d229607788a490ff116443f55f582de57d2037c07300dd00160288004a8031d74a0055798ba655e2144c5d1051156d63ad95b4ad571d24b5556b180fe5492a1fc735287d4e4608493909f0f055c7c3564782ae591a0a1c079028555f60b1957ca8db042ca36554184ce5502aa8c4772aa123b63af88eca9ab1a84a6a55118cba544248fc03d123d574e35795d2a757057c9d555ed81d257b2af7c0e92bdd57ae23295ea9cb7090472d4c4582ae311252ac69d14a954660719518aacb091cab2557b849655eaa8dc4752a354f9e3a893e6ad3311cc2b6563f82da5a62b1ec2612c7d585e07b96168673097c19c538384c24e0aafcc25b2c7956ae23995f8ab271dac98b54d78482535aaafc68b2b25392e0cc8e4aa9eb11c4aaf49178d6e245aa78c6972b5553361e894cc8187038c0614c4781d253d2486c0f529e1240e3ab890c91f3055448147eb8eae1faa44cc7a11131213602288f885db039c1768c47109904fe07b813e8013012c004460588da1812221c0f708855abe2398b12a88f1d24a23541788da505a0c9c66f03254b8e0fe92e2a5bf11b496f42e38da6035417155b587ba56d497648f38b9a23cc98e5439a872574ab40c3172d015ab60d190a2ad570884a2384af2bb1049e0b08126a90f0bd4a4356a9a6b624b43d756a78ec64ccab52c63b084d5a8e1e9948cad434d741d5569f8ca6196ca87569d88ee15c258fc263163d5a6e1328650ad3314c40a64861920a21841b6434982de04d41a49602acaf10a4b2b842cad2f119c07a87da8f871a943e1563f88ea58fa09fc0972a2a1b4c06b4017802e00140018813027d5a5612385db03ee08329d8c7410bdd3d9607c80db1eca4ec2b49c6c50dda5a4633884d8aa0f11d4a83568f84c652c41c9568d8d3a1bb2b45c0f927ed228e071808f098e16e4af788a309e15a2633d868509b95a1e335867b05395a16202842890a7214c41640a5814e029434356838656083a98ad31504715a0618a8036aa5f07f4a97567f8d8a122434d8686acfb1a5423f849c8a3f1e9c28f4aed8da22bb2b3dc315062e4c8ab3cc69b09124674b3bc2c101f224c2b3ac47b093959ce39f940eace3501c181945eacdf59bc5cc8b7f0b3a2e8ab37d66f1baa1694707566f8b5616846ee566d8f4a1b443e587150d0d59ae072815085c34dcc40680c1001e04ea16cc2e10cf60b62601c6cf0da21b2460156698b9a1ab43f256678ce61f0ab32c6a90969598e10b8202acc324a447085e4acbf0f141d3565d8eba151ca00490f84de243ab0cc4610802130cb0c48a5ac02130c452565b885258ac20284d2acb303cc0f95531823654c2b2bc6a10bdd006600c820cacab)) (q (ReplayFast.packedGroup 6 0x3254397876f1ac613ec7af8c39071a0de41818abf02465e5442c833107864d32bcac3790f3e3cf4acb4f5f879e4b4c33986f293c3216419848619ac6337c64a89e11af60f7418387550e5e21846ba8f5f084521864f08d7b0b3e35542d18d3306ce337cbca84fb192a0c1c3d087550e5e1a644308d7324e6526468f86110c5a35c42e59701255921861ee88612d4630e2430c7a1060e17343aa837910c208941148bed04e60b8a7afcf5f2fb15e564f08d7b2a572d8c2d38d62a7bb1cbc9ee5443a8ae51341e1948d1871278666f944313c25f246aa49e18f9a35cc2e68c95060e1e843aa872f09f21fc49ab89e0a8872d8c6b185a10b4a3554aac8d32a473096c11d49e191ae55246ba8bed077b08a4bb84367af2e35e491c8d7b0ede1e6c64a875513ca27843978d6309f6168c2d38d3316c65f7c1f38bed0da603542c08f8f077a05dc1b389071196249ca2143678b020d9c1ad910d2a565f9a1dec27d05c6212c12b87a72b160ef418d83192f2a499abcbcd79247235ec64a87550e5e337c18383dd1ebe358c27d94fe873f0e7c47f54ff8f3624144838933124e53fa91ccd79192a1cbc3b797c90ace35542a3981f19be358c2ce87cf0f9a34cc38a8d730d9e48e4bcb8927277a4c6468f579791aa5e5c1ad96f6b03f325418397c91aaa13e46bc879b0e5e1f346b99465124e5fec55f581d87b60c1c0c19730b03702940ca5819a73e34cabd9c72f09f25ecac0bc5d30c8e3e52bcec4f92f395e2e3f788ad12225e2ac0ac3eb25f1604e3a98e48aa1f0f8435e826f2a1d60460bc83e31327264c97c4e498e5e13e42a387ef1c91603e454886e8a0b187c2e5874f0f3a1cbc49b893511c223542828906b01b03c4b1b47e58d7e11ec3f2577d89065df23b8c4fb02461cbc1828181078a1dc42bc86670cc63c141d5580b81aa0792c04cdd9028148e62c09238b00f19ec15058058d2e49f2c01c69d053d53fea7f87aab003110c0f144498892109420757ff8c2a240aa10d499284256f2bfec69d054117fe35a85fe971f167c5c748c991921f74a21d4432de11dc6182872f1196234446788b110b64d6c287833107561dc43328856aff70f243d756a9878e5aa2a40d28b29012c662e68b18aff31dac57697f4afef02e414d57f5af924afc491433d867a1c9abf9c31f0719052e0b4814aafe3112c3b686cb281923ce35a88f2afdf1f749de57338eda0a02a54c4fb0f3e249c4908907118e0c04a54970ea777226c47085cb0d265ccc9dd57ed861e0c343ea8831041538262d68e08afd71074b9e57e989f61c1abf3c581243d1c1e3ce870693f31af497c499b933616b44fc499b93362e3abf2c6af0d1a507aac7d58f12415f8e3ee87aeafc321dcbf04707aa221c1c483935b2fc324d4ad85739a63a5ce449955118cca5442becd6df1265375ebec97e10b5e169c6eb57e19c3a16946f157df8b0248f2beec1e503c2027c06d56a9ad522422bedd04b037e45e2beccba91736168c5ba53318d8e4cc2bebd22f244e142c85a57d5811e038c05857d388e615c2be8c4710a715f3e29d853909fe113abe6c44303bd59e6b3c93b8af974ee4163919caf931dac3e7553b810654eabe3c50b24295f168cb90cb0346402abe1c27707815f063b5853eaf7f122425c5451840a1d14a2857bd894e1a1abddc0a52e9d3efe0d48fbeaf730f44a1d574bad3a11dcba557b787de4f82acbc7552b2d5ed63648608af671d4ca7d9288a9071a9c0839482af6311cc21848f791ee59d2bd7c76b15d95eb63a297ab8d3e17d2bd4c049008e17d2bd3c76b0a6d5e963089498a7d7312c9f557a3aa7e405abd0c20506693cde1818f36ae6b13e4b9a4893832e224abcfc5cd0d6e120c47f55a5a55a1074ad254898b9a5222bcec5472f174a24bc5850caf371b1c1fe5799851e0d3ab9ec921118e5c3c27d8927116224a444d973d295d5dee18387352ef55e5e39a879b09f25ceabbdc4f92ef55e5614994c4af27176c210579188d21e62bc7c123133d5e3636984d8af171844208927caf130ff4a17578784fa0fb41de57858eca1822bc1c15f0a1d5e0638887190f255dfe23d88fea7e31a5435f93f0aefb1afc47f577b8ec239dabbcc1812e5914163ba85052abd5d5e94588c709f60604bab5777832e143abbac05700b2183a420c685053d08ae115884110255c4e3569712a9f31d54a7c5773886617fa283c7550606141a6e6cdcd09e15dc635686190ea217f2bb7c6a30be11fd604880eb03321fd2449c10302ba224abb6c03d00821442bb5c6190ea21ddabb4c4110d4217c2b9dc5cd2e755d9e0888132aecb22d442e576389c259d236cc41d0e72172c23f868f11c2226c47f92ad0db21272bb0c0cb01f95d7e44e94aeaebb1434badc8b510ad5d669ae83a8a5131cbc94457578af2199c1d456f78e5e5bdaa37c4f928dd5ce63979738aeab1074aaf575381320652ba8c1812e1d3c8e463928b1e45229e4539600a5131d4c944574faa620652ba6c0872e97021432854abae1e52ac0d555958d62187c345841d09c2557caca86dcad435a84b87574990ee5d1e2bc8663120d44ae895956121515d161109723005e3be2ba1c4fb03025cc4b875741aac25cfe57881e0ae7b0674288573b8eba241aa31d2e711be0adc36f822528c55ce62e687512dbd5b0618a96c0ae6f1b243b4860aae6b) (q (ReplayFast.packedGroup 6 0x1a6441c859f1c420be417b8d410c664d849d0559b9aea16346b45587ae923512a99c3dd0eaa08b497c86bb1a59524e11683dd0eaa4be435d94519a621634699540d8d321f02116d5b7024e1a9c11687290f7908b6adb86a72d4608b2938c76f0442107ca23974524e2561c308962b0cf609cc3bb940d06e6566a116c22d126a514442d8755060e1e84a4995332e62172c5605451845a577c28295b70d4e24d446a885b1162049c1ee8755060e1d143e183a528a25d0cb658f1f2e72168cb598ac32f4a2adaaefc22d0eaa24d446a854d0ef20de42c68c36845b56dc3538ab9045a5a8c619422d926a23549be83dd0eaa0c1c1bc822ca8a32af4a288c36ab6f56dcbe583c90e560f743aa830715724bb455e55b787ba1d541838ac91a9e3c7c6b654ff84ea08d2116d6b306de0db4123822c8857100c215547f819a03f2a3cc6af0db91bb637684b50c2256daa26c85303d1205636294788a33056caef422d926a23543bc893324ea216c1e2944d2a1e0cbc3838331045a146440a88f88b9f0604b2f4573860e1e84bc585cf126e15cc49a45778d2a5dfa2b9c9070aee144a1d6d3bd29fe15cc490864925160eb2289c7a10d7a09bc47f4507883a1a4c396875506f2141c3bc891912262384457947f065a144ac22c7312d6520ee462883a9e3f060478f57e182f22e7aadcc72d2b71514634f83dd0eaa0c1c1bc8731078a5f8442d88d5065e5144b594d9b89ca13ac6cd58418f46610278fc7a10e5e13ec78f5839ac3a077ac0cc3f703c5604635396a2ae872a146179743186d5e563699794afeb3dd48c057e98da65212116c1f7045956ee21987ea824f049cadd83c31a9e5f2e3aa872b0cc15e7630c8916824f0f4c093579581aa0b72461c2f51071049eadd81270e6230ca41cc699252508b64218839045a4f9c10641279186049cadd97498b1a350a461c3d32b7630ca093c3c30eaa0f7418387072fc223549be885b2a1e56ec1bc96b306620cbc3bc836f06da091c080815508d614640fb8553024e230c45d8843101a08b409e86b530215c260c09708ab775d241e1872f2b761d5418383dd0e0e13ec6b6575d901a4f02ba4c3d32e915d1e0c09746ae931cbc1e183dd0eaa0c1c383850709f630dab98c72f0eaa0c1c3d0885b120e54cc27d8abcad972aeca998c34ad3f112c2a05493986e30ec27d9492ad2f16a46a955bb8eaa1982a99c72f060e60e2330c30707ba5a7c3d686612e6152a685a908f0336069c83e951f1f6d525613982dca88719c433c86eaa5071db4366860a9d8706847f143adad960eb274fc6df0dba5a5c3ba49e18b9a54cc7ed490f8a861712423c5cb083a5d722e7c6bd121d0c262e783090fdd11269d79311089200da32ec2772b7514161b38c94874b1cbcbce439d8fba23241ce87ae86cf358c1b383a50a0a0fc45b1865d0b42355232ecd630a0a4e7c6998367074a14141f885a516c514166b184fb1af61e7428283a50eaa1cbc3b7865d07860f3c55f8c39071a0de418181231e7a278232ecd6309f635ec3ce8505074a1d541b3872f2532169c6b88b630b960fb45f6978b126a525461c87470de64a0c3df45058cba14141e18d79074a1d541b3872f1ac61ebc2d3892116c619241f6978b17d91416282865d9af6358c1b383a507e22d8c2d085a530323552282cd79074a1d541b383d70e5e141468f93bd12421924bc592f917da197413e94a91ac514161b3872f1ac60f5c2d197970b3e34cc6ba8d550d8a4ee48ce92732f961a6c17286e9017635cc5f68611108d0e9655f8ec30786141466f83070f420d9c1eb8e9f07e62fb4a14826f1ae60e942e68879306a4d5c6aa83bd2b4e35d2761d74919be0c1c3d0875506ce0f5c39792991ae2172c55f8d6309f65e5274fd7490a0a337c1b383d716c65fd40bc8e9f10ee1a9ca214e9f96c60c1c3d087550e5e1dbc2b38d5509f2151c09c89071d3e15ac76157499af2337c1b383d70e5e2afc1e494f909f6358a282ccdf060e1d541b383d70e5e35ec28283c32fd2358a282d7491af60c1c3d0875506ce0f5c94c8d71157e14146ba86990f7a1d1c6b1877118715d266bd83070eaa0d9c1eb872f1af24bb46b15731ad3e507a976c4fb29fd1986490866125164bb278fd7312e923c7ac13c72f304d610e1378872b0831b4ca41583f8e5e0de409196b32dea0ccac1ec181173560ee3ef9434b0730de4c1bc123078a0cc2c1ac26f060e1d5439784f9120e21dc44c83a5033e3922c19c6c52cf160763d383bf0e4659faac7c3070f3e060cc0e974910c121ce43983a4a9ff53fc32a865d2b1e1eaab93c6c90ed25c9ac18c7492a215cd63979734b05f1a343d5582d8cc6231cb78582b84c64b3aaccc31306ae0434acc58298b96517ca1a582786f20c0c1e594bab04b111420757f78092010c25e54bfa97e249abc5c3e713f154462a3872f2f15141e1bc83dd060e1d3c3d097e12a22141a938d4472e46107c1109271005e020413297f68a0b14142115823845221dc9be836c93c31fbc4f057df911e58920f7c16d2d39032e04080cb04f507b60f6806303dd5dde2e697de91cb5ddc472581f9252249c9ab88d5303d60861ad8776b03f5dac1af9770afcf0514b4e57df8c325ecabecc3c92ef550dea1b8912af2f1abca1c57958302241cb98887710c13c7e0c088619e3e0eb21b3c86106ce) (ReplayFast.packedGroup 6 0x17342e48e791ac21edc6c6876d2ecd49c61148d8c9e6f1d543b7838d151e3cdc62146558caa2b2a422c6c5266d1956395957d19d61e9c3b786551b261a3442282770d521eac93889291a7e4d5c9628d8d0c320ef4a59957117f149c639586551b261a343d58d511242231c493885b2afa33acc138c432e2a05dcb968d6e934f09f4a2048458caa364c3958d2b277a249c46a885b12522384abe8ceb0eaa3544c139755188636141e686a324e11956abe8ceb0caa21146958695079a5c5434e827702ee5c0c10282211b0a35bc4668d50908b1a6ca6286552afa33ac3d38a0514060f34a17971504ee35bc4228d3f0906269c37782f507fa062c0c485c3260a55ac34396c50545269eabe8ceb2e2a35bc0bb8277079a1b1c3608bf91b1a170cb558d851aa25ae44d396f0acb35b1c7c69434908b55f467582770d361cac3d386c509124b144228d8d1b0a1a44a1a95ad12522fe447096bea98b1954abe8ceb298a34acb5086c50912596442296caad9b162c69f56cba86a3612b50cd3f2ce335ec2c58d6eacb3249c46a869b1af61d5436286e90c224c7c6a854c5a8b624a447084930f4e281450183cd285e5c5434e82772e06081411082151b0a5b34b6383fd2a5e184430a81891b1a35bca62971d270919566218a8f0e561d546b783031aa20f2c3cd94bb09f6216442d87ef124e1954a0355df85ea0a7aabec12704323542a88c69b0ddd5426a7187aca9f311fc47f54b38ba2605a998c7a72661520e39a97faa8cb1194bc953f983465c620a1c07102854f4e0cd957ca7431ce4a5945ff8eae17fa9aac73527794d3634d97bea55b1e8ca41519b8e724ab219cc3d1269907fe0ff83389f1f4adc045805309a93e2639693f89ef71cdcb384f1f8102194271bc6151c6d3ba64079367077934961839823101d348e38486790f9530be1e28c4330223662606c66b12452e463849332951f0de462148e589f6466a332c7692f6917ce25d84b72a8e122cb1993368bdf232c468890726b619941d5437d845213221bdc7cb257e1f3a1b3d52f0bdd086678f821909f213ec6a9421986ce0864aef872f0eaa0c1c3d0837b124e2484458890728ca4a2c33286551722151c9d094291dd22394547437baff61ebc1e38a8486cf1d5418382191e3e1dbc1bd83670ace15347c485f286f7086478f872f0eaa0c1c2d985f30cca173432a87ab124e248445888b911aa4a2cbb68b910a8e5dfcb7b92890a1a0df41bd84651dd23dec472965897231cbc10c87ab12424a2caef8f1f185e0f24a7c9355101e0f5c3e68b912a923032617d42915fd17ce39787a13052241c49397fb0f561a2455d98311581086610c95df1e3e1dbc18385f306ce159c2a68f888be7173433285cb1f1e50a45618d8b1afa15ec94c8d671a460f0c0c096a084331cbc3aa83070f4224143f7891310b254243bc83792d9630bc10c8c412f1630ea10ccc2f2d960c1c3d0875504323494c0885f2843330bcb6583070e5e1e843aa87ef115a577c42c95090a1a104448289130eea1844bbb93d30432360a9e9c74727a650a46be4d259b2235fc3a39510843308646c54c2fabbe1e84183872f0eaa1fbc42c9509120a244c3ba877906f2141c61786112d9618541b397cb2f525eca617c72f108e18446928c3d185e60b636193369a4b185439788470c22349436193372852348a692cd912b6e3492be5c7a10eaa0c1c3978905116e16545648d8b16da1da4bda84330a4e1f341b083f3306a2fdabd9c5891ad15b2e183872f0f421d543f788ad2bbe2164a84850d0822241448987750c223c7c6af96cb0e8e4f4c6ab85071ab65ea636197a58d321ba2a84cf1f0a8e357cc0896ca98eb55245f445f39b061a5cc18421f8c32185463a42198e92577c3b486c90e5e1d5418387a1120a1fbcbd988b7115a184428697b50c16104421985f30a4e086410f81390f9a54245b6578b8e8a544634f951091cb0f24472577f80a20134293574989f613e470757458d3e5ea2ba1c07b008e011403c8393069d5cc631685f0aceb24a444d9674ad67035494648f788f623dab3ac4df2ce95a8e0f39180aa671ab430c95329e3f577cad38f1ea9c74d444074f1f9e3e35a478f95df29c64f145f554e3957a1cbc18383d904de538c6b683c90d1a21caa71c72f2852359cb728379302230da78fd5df2b4e577c27d876b0e5e1d5418387a1278a50a43e783d71e3e2b1453d94e315855a7e35884e50db9597e35686dcabbf049c6b7872f024e1d541838acb2cbe577c6cc565f830213ec3d097fb124e2484c168906abbf049c3d08acb0eaa1dc4c088c42ab6f15eca6d55ada86a56fcb5c558f82da55d40a45533ab5a4c7a692c72f108e187c69254fb86f22f02a71c61913c14e863aa8379078e538c3bc519b87b6563a407c3072335141e2e594fb2b7108b6080880e824f54cc28393a10e5e56dc09383dd0f8a1d543b78307072e08b434c883926021ef43a3838d2e860de43f69212845b4e8411683dd0eaa108c1838d691e3e2b12a99d3a107ba1d5411692f90d760c1c6988f1f156d524e3b6969e8a0f56dca998699292608b49d083670b2615342c683dd263a049c6b38d5325321ef49398d650e8e34742838c36aa674e841b3858d07ba08b42118d68a74356dc1ee8755045a4be4355978b263a108ca999587139e35246a58be71a86))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec3ad83dd060e39dc1e48b288ae715cc2d38bb2873f172c5dc8691073e0eb42b9c5a725b22d121cfc79d1c02333c71e84fb0eb60f7418386b5120e1fc473b8877119621842ba839e875b1a442e586d9196e5b241ee83070ae60eb460496ff1b411b6635786910b66172c27d94351252248446386492516167c37f86d925b2329cb7f8bd497731e742e58e051c8a334c72084fb0eb60c1c30985a70fde27845dc88db183e466cb7f8dba8dff0f8428992f90dfe15d443052d987ba5e5a556c38f0e86168c69d438f871e1d0c69d8aad24db1c2494e438f871e1d0c5b5874319ef16946b54ccd8e861d1c6ca483ba6065d8a36cc927116224a447084fb0f36107436c93a12336144428681f90c4618840b0820b10761552556c7431b2d0e3e3a1838f1b2d206e2a2920289931e6c2e5977d090b24a4a1a438f835a0e742e587430e8e1ca43848aed253a49a43e794290f960f5c3558d4d1b1e36545fa8d3b19ce362464e868b0f3609bc30983070ebe5ad4114946713c223b447384c909f613e40ac838f1132203c24283c910351f4e081874982ba4b621cec7430e920e746c046618eb619821cec39d0e92351a1cec39d124e2354666874f0fa61d246b285a30b3e34d46ab8a818e521c3ca10439daa7233343a7926d0e921ca4aa68cf7155a2a0458486bd07c20e74976554da4da1d24394942f2e2a0f5c0bb87ab0ca64be449988c91ac954e63a4926d199a5b2ca9c8d650b4e55340bb8ced2d895536388958b16c954e63a48ccd2a9a168c69a54d382ee33b2998c47104c21942975c68d2b0949bea4c95bd2fce524a666cccd28521f4a666c7491999348636595c099db5c3c97593548fa75c743e98ced24da1d24394870d0e1624bc670926f26aa1eac690868d1afe09dcb3f97191a6949be4908649264e325a497c6bd04de0f841e4892f290533b667687491b09121e35c87510b9a13ec3cd868d0c325104a6287ab2a1620fc02782270a9e24a449382a926ae237cbbe88ff116223542fd86dd090e5db4bef8e9e9c3f11142a0439d873a4be2684c75125da4c741cec39d126533b63e9926d0e921ca43878d7d0ea21ae467686c30d9e35fc69a86192cba355c68497a70a865312684c68d086649bc2fd4ced8e121f2a664d3f326a91f4e3a487d317dd2d5634d93308fa733245aa8749199a1c2436887d299931d245aa96bf07de36125aad6a116aa0f5c936874919da534c6848ce329060f2449086492eae3322684d31d12661f7467bd48319c133b63a483ed16ca169c6b24b55ad4249b43a487290e225aac5aa8ced1a124f841e187af1242192498e8d7c99db49b43a48b55199224cc3ee94831611332698e8e1e96ab1d3c93687490e524bb45aa8219073a24cc98e8cc896ab169c3a48ced285e2d52676d26d0b461d2439487112a724c7499089330d2a23240bb958b19da5bfc67b56ab8e925aac6be571d8e922b02a69d4d315595aae3a496ab2e33168c6b256cb8e925afea698ce0ad575aac3a48d34ad575a843a48d6524da1d2439487110b4e5afc13e93e107820f0c0bb87af1242231cb5556c596ca5bfc69056bf8e9233843a7926d0b4e17343a487292d7e13ec3cd87ab0f5e19641cc839b10ae233cb7856bf89f61e6c49389212912231c1d096abade211e49968b64ad431d245f753ff8ea24ffc4814ccd821e3332aa6c7491ac954e63a48d7ca9a7086464b54c58ea21a3430c95c6a8831a34bb8926fab7e1eaa936c7490e8e360a934c3f10f9d44ae31c86f09e6f1b3c2694f3589a639e623784509c9306448a24a8f883a42fa4e8c3030e7a241248dc611233523363ee87b09167048cbd048af89b2123cb18483f8e5e1a34a1b9288848309044e84811902220fcaa6485d811e02fa3e1c14f02921d9caba46558e7e1eea199c7890a561c9a08fd19b083a5d7a087c85d0caa36640879539021e2b2c6a8885d2afa33ac3b7838d151e310c091912b215205dca69410f959635446b7879f0eaa1dbc0878d610a8e047c1c68a8f18860c0c0918e491cf2534479a411f9ade35440878d6110ba19546cc957d19d61d54189874706661f0c1b988af023e0d5c10294bd25321bcc0bb8d850d122332457c5470e5e5cd445a891b0ef11f0e3a3831306a20d4c102811f2e6a22cc4708f36866719546cc957d2d4233aa087c85d1aa22b2c32a8d992afa33ac3aa810f023e048c62183130e8e0d5c1a9820506e64a646c2833327425a82199c8db11c22464936410f9aa235bc27d885d0e5e19546cc957d19d61d540878333298a5102199cd511ade13ec397833324da244c457944086671cbc45689110a221f0c2088d2b083a361493793d0821f354427d8acb0f3e217439786551b32280cabe8ceb0eaa1dbc1c68a8f18860c0c353810f2dbe565c4898859115a0ccc2878511040a15346bd857b1a5649a420e8711307e3612087ca051406172c2e68e791b0a36340999561021e1d14b99526d918e35bc6a887c31a565c3c0bb94bc8f871d1c39787c324da35eaa62c85d0caa3664abe8ceb06e62a3c189874706a20814a6296a19a561a9437954c5916623846a88f37a7423cdaa20c50f0a2215346bd857b1a56107479bd2991b0921766a8872f159619546cc957d19d61e9c3aa876f07860f3c1c68a8f18860c0c09194bb10b2217445a8d6f0f3e13ec3f797351e6e) (ReplayFast.packedGroup 6 0x249c46a830d0e521e7427d9829024e2a04b7f830f074233b4645430f824e342464c430d873a172c348838f196613eca1a89291242231c324928b0732049c5e442b9871e0d9409382b9061a0c3c2d18caa87331af437f430f871e0d9409382b919720c361c78365024e167c2d48cac85730e3c48c8365024e32cc1ce82b901aa0c348ce830f0a8e167c652835b883a4d54a0d943e861f0ae4260838f12320e743488365024e32cc3948ca319724d54bf58a98861b0e3c1b2812719660c34282858d0b2632e2186c2b9071e2464659839d2dfe0c3468d8de11ab50c36b7f85b309820e3c48c836519661d3c1ce831f0e52151c2cf830d1ad25364adc430d8f3a1d3c18684f9073223ac49489271242238446f88b111aa19241ad96f72b4a369a186c4f930510ae61c7891906ca32cc3a7879d073a0c7c394865f0a8e167c27c82b9061a305435795b90a0e244c48887dd0c9223ac1cc92f8861b049c35e892f04de0f847898b0a85730e3c65984f90a8e24641ce869106ca049c3a7879d0b960c7c39486c514fe1af413783e125f224dc49a92e70a2622e446a890708f24a24b7b830f061a134c26c8625086602ec06980cd0a4e0af415c8159107a21a495e4a7f871e167c1b28127179d197e1c7891906ca32cc1ce865f07c22fa232fc65f181624bc57d465f999e50d432f86bd1242231cb78818114fd2e9e30a95b292331d1c1c78c1f06c9106e2c285c286cb1d1c20d8d6d0836334c3a385a30b3e0d9448c8ba7180a2fea5d3c59f0b461d1c5d396ff1a792e9e6ce8da31b6e035422584d49233106c2d187471a7a24646598365083613ec1ce8747174e362a48cc41b0b3e23663a38d5e86cb334c20d8bc70b3e1d1c1b28cb718250d962d18cb309f61d1c69e88d9073a0e3c30a872912320d9413e83ed05c608949ff436592320e741c7861519661d3c2e587470e521dd49ff891312225b7c324931d06ca2f5a48cc6b5073a0e3c30a8cb30e9e172c3a387290e1e1c242a18537086617ec47388e926ae5b7c49a89191a525bfc5eb8bdf8e9e608498e48d9873a0e3c30a8cb30e521c3c38488d8978f0e3c659859f0b4613ec1ce87470e521c3c3848bdf19f63414b7f8cef174e338c30a88d9a7ba39bc46d854311b256ec29b4ba78e521c3ca4c95bd0c22150c737441b99a632cc1c7874f0f3a0e74394841b174e13ec2d1859f305250d449388d5178e338c66b8a8119b52f1e1c7839d286a249c46a892926ae23843488cb30e9e1ca438787090c2a4c849ee87eb2ffe1dd421983650a8614dc6518bc6974f337420dccb719a62fac2d18df717ca32cc2d1838f0b1a0e74a1a89211bee1ca418f874f0f3a13ecc14892911c2237c49388d50c920d6c5f9839d196650d449088c70e1a1b145d3435b8d221d3c357861f1bc2557c36f86dd2b72108cb6387770836092407a854f06b613c4c07837e9bef0e3c1ce8cb3286a248432488c7124e235449488df0e9e1ca43ce84fb3052168c34887110e1a562c0bb96f119da11e432f92f91bee187c36f877705ca0d6c4258c8c9bef37dcb7f8b551a7137de9968d16994732acb7f8ca29bc35d546ddcf8d26a9334e669838f1b761af41ce8ccf07ae50ba6ddc74717aa168c2cf8d3d1abe327c1c7874f073a1d1c9938937126a4d5c46a96b91502362a6d0d3271925334e3a38ce9071e0e746698cfd87ce321a669c6bd199f1d3cc1d92f8999b19249934cb3991e32cc251839d30764c9a659ccb317cd331635e981499670e3c6598d4319b2169c5ae8cb7879a5b4a65accfd024e32d2659c127191d1b66369870f0e1256f422594990ab2157430786d904b6582406784d4970732cc5c1859f170132ce2d385ad1bd1329e36284d28e171c343859570983f049c64f4c1d824e32ca604c54d0a0930166028c1324e630725eac7471ad92ee63ee943497670fa46494aad85ca5442251c7471a9d12161ef83a8871f1d0c5568d97090a1d0c1c78d3b0b4635aa1c7c743073a3334348838f0e521c3438586c52ae24c645638bf519ce0f849d981811ad512163a18d4d073a333425184848aef0644a8f82770541128e3a18d27199a0e3c1ce8743177223849d08205083a226c348879b0b9634ec35d847b0d3a15dc2518bb304d602acaef8bf4977323841ce919b0c22333497386910f360e3c3a1870d0d8a1a74b4682e505ea2fd45d9847917712ece35e85cb17664eea5dcc6bd258e136467380bb07c20ae25d9c3cd0a26339a5d8c0fb2a3d2e9e34e9715258e2d160bb84792de12ca6a1a8927116224a444d84fb083a59f42da850c955b2e441c7491b8c9a1bc2437c4fb083a1442430c70f0e12150241dc41d2ebe4e823f8c83710dd1b6638787092dd214da1c7c38f0e8635aa2bad655284a58022b9c613176113b627684a501da1b821cfc68b083a20ec9aa438f871e1d0c1cf85730b1a38ba2b9c38f0e860e7c666839d0d221e74394870f0b4e16342d1859f174e37846fb8e1109f649bca1a8e2d12521d5c990935730524c241b28cc4875b1d6c64e439f8e8635343a18c9d199a1ca418f87470e860e741c78aad073e1c441d683e907ce2dac2b996ff17e915ce6738bf51a4e534cac543ad871e333439487432f2e363a1cfc79d0b960e7c1d68e0519a613ec3ad83070fde236c2cf8e1924e6526448d8dba875b15cc1d68e01199e)) (q (ReplayFast.packedGroup 6 0x34a62ad94a69a4b19cc33d86ea965b603447c4b27964e2cb430c8b2a9a1303ac0ae81a303d134162828df899fb42e485082b1201d33ee2c08cee99e714146bb4cefa32e16e492c4ceda32e497c2dd925899a719acb484ccf8d4618bc9d8447588ea596a666d4bf0f5933163218645011532f68cb81a30332432ca929144996741742659250994b1caca624ca3ad4e15c260fc6c500b2014c24484d6982b1cfc9e74c1388de134a605c3cb1695301623780610a5e00cc2264c0380aa01642a04bfbadf61a8c317952f2761274e2da917a939f273c4e9808a813702e434e809a97bf0164b274bd78d0a19ccbfb48478e72211a2e7c3050b9d0ade35c82b68deb1af437a4bd5871a484a5e5c4892f1923663ae88d8978f1d7c69244dd8922034c26e44a58e021bdc37e87031ced12161378484893f129432c849e9773174c2e8864c973b33344904b51a6aa3e349d046f59dde1bd437d92768deb4be437a8eee969f0f74ae94b4b8d1a1eb25a2c75b2b6122ce39e88b2856f0f6440782291e360ada59fc1f92a5e08d412c8350949b0c6413f83c0936f0d4412c8a4c91b31adc97847d58e7a048c19a474782665584a6447438c924bea394c3cd2e2a0c4ca3e895727b11bfe04c80368a9f078404f81e48a7f07e4023804506a913269c2938089472d2410c8b3c890f2cfc10c8b4a882f2d3c10c8b40873b07e41a8834906ad0e3e30793310c150d9e12a96da861716e491a42b98ed21b2433283670c1507e6384839d05720e3c0fc84a3082e1d4c2a3830b090e50d449388d52b7216849998b68890f0c2c0fc84170e8e16845b6430b899217dc1ce838f094607e42a38bd506b60c2c2438d310d221d4c39494370e521dd4adc8611108a35a2264c7471ace35b41ce86910e520e3c0fc87530946151c30a95c6890f07e42d5839d071e128c0fc85470e522d1420b82b90e12509c5ce4417873a0e3c25181f9082e0ae43849333090e0fc4540861f107d121e1c781f90ea6128c2a382b9073a1ca43e68bb32b8a50d220bc7090e8e0e3c15c84a3090e07e42a3839d0e52105c10586c90a7d121eae4820a882f362c5a28d3c8733338c10c8c9886170e646d24271a53a2d6a136d2cb047507e646c84a3071e1d1c105826d11b21bfc15c95a703f2128c1c78729150209c410c8ce3090e3372138c38f0946236437f82b92b4e2a0413681f90e5232642438c9284db236415c86ff2b4e07e4251838f073a1d1c3948a810d161acc1058de116a20e64173927304da321c6498743191909b63cd86b30c3e1a2c3aa8219136e26cc66e8cd709f650d42648935305224a4493826d04e2105c18588df116223543ea854f1d3d2d46345861f0dbe2ee447d48d991b21ca41ce838f286a24a447082b90dfe569c0fc87090f9650a43558bb32d8e08145e3950b05ca2d425e3cc9b2b5a361a5d9c61f0c2a361a46cc2b90e1249a43a382b90dfe4e7c6b68d3d0b4a2db237fc70905724ccc37f84a310a20e3a37fc8d903f2128c15c838f073a1ca43868d5b1bc2346c6a99435090e24846ac88c70d921bfa540ca8119352d461e6968690a3214466d41f985721c2499981f909460ae41c7870916a2303c65e93170432340a5a8cbf305721c2498b97f895030864672485184323242273cb5104322d0a0fcc4a305720e3c3a381f917ee082cac98d5e841733a410c8c9e83f307e41c784a305721c246498beb04324c5c66e400b84920bac42888350f32002c10541f98e520e74345838f0c3e50d449488e10bc2237c3cd85cb063e2a0435884832a161b7447f824909ce4a9c0fc4a8185721c241c784a3253a0e74a1a892709f61ca43e588d50f361b446018bcb291251041ae93e68483013c120474384de1322251cbb3073a128c34887430b961ca466c8d43178e2f9c5408ab8978f350c38482b915da2d742d28bb39a5a49b415c4ba7a6a223aa5a2c753086a1adc5d347438e860ae438493331a951d0e3a38d4f168a0e3c359839d0c3e1d0c39494352a1624a417288e12d8e09dcb8a83cd040a0a6cb0694dd2d620d3a5a2cbe705721c2498b4a818d7e120c9894a7f8d3a521a3bec66b09a507e612481f90415153e2a797830ef924d634894f7286924666dd919a91730f24565470ba3ee176c8d246ffae2a2d1497e46d98e1e1c242ae81450a750ae615c838f0cbf043c6504625a79a41822d7d3f329d5144e10c8c8a873334641cc838f1916086466a43998e8e34a415c8d2b1a320e3c1ce87cd07e2144c68d8b59191604e427c87530a8e50d4494892711c222e446a83990a4e184421986648a271b24491450787d2327a1d0c6150fd50e668cd92891a350c3e1f08cfc861b24a4493935711aa5ffc1af93e685730e3c1ce8747061e169c15c8399061a35b215cc30f0b4e1d1c15c8d6c87330c3c2d38bea85730e3c18785a7176632cc2cd85050b5e16b415c874f07320e8435a8d531a621b646b343a1a5f224cc3ee93551a390e6618785af0b4e1c2c6984365995a049c679430f85722d8415c838f073a1d1c18786bd167a0f9c6678b6c861f0ae459e838f19661634282859f0b4613ec15c874f0f3a0e743a3872916da2cc45ad8b5f286a1b64c14892712422d9c46a86490c2a2f7a186c74f3076331215cc2b9071e0d940938c9285730ae41c7891906ca049c2d18c8d071e1d3c659839d286a) (q (ReplayFast.packedGroup 6 0x39cc748836b052220f476c88311cb531e67b696af0e2a19d433e87210ba2181429b84d31ee63df47c584c318f12b862e98ae11ce1213e12182af109d08b60aa822c929339f44a44da58982165c6eb4d158cea19f426c451189f2144263fcf951b763df263cc51b1a5d24d6399893497c32f8428d851d1d352f867b885231d411bfe02a81130dfd1fee3fd80ac959f014ca384a9182164c121cdc39b06d62a42544c0852a4929fe0298c78949f154c60485548dff175c2ea80430dfd23c612b82c511e128164898774933f20a4419880302be092c19580150249267616395e68c2f1c8c386828d06a636fa29fc3dd17b10a8e078944d05d5034630a95e88153034405483d70a7e2fe433a867f054514fe65080a907ae19fc39183d907ca2dbc6758a05140621f41e042a385460b6a29ec7150e1a1e3c3c88171198902a6650853d17f202a4151c2f505450dde33e866d052212e2151c2a30ba2174c16e86471b8d0b7638a85d10ba61c346d2878e825b185c02b812c8447293c76b412d8cea19fc1f68e150c2d02a64ce86750cfe02a416e80d1844629fa054c0a9133a267c39182a3025a14fc62180d119d60ddc5f083f90cfe19d49d281dd18fe35bc0c08aca933f04b405483cd188517262e48f068c2f1c8c54443778c220dda29fc53f133d034615187230e1a0d5433f8675274a1c8439185d30bae1754951834b05ba0b6c1fc80d103ba076ca6f437785461c5433a866d0e1a1e3c3758dc6825b0c7c08380a9133a04b430b837716de2b2c0bd8d6e8c2f04b40bb831f020e02a433f872307820f521bbc3ed07a904b618f867f0cea26749d282a30ba2174c2eb8acf252231fc16e82390446021411f812d1d6e398475a8ecb06ee012c6fb8d8d1b0a3ab430b8a0125b531fe63c8ebb05a23a2a63cc0450bae175404f810d006d2b3e18f899d020e02a433a867f0ba631e49518e8105b60f541d88acf1d9531e618f810701520a8c70c9403182f0ec41ea4be18cea19fc16d82231eb92b3e3088a7f85461c54386878f0bd5267629e8bf88b930d8c74a42ed8cda1c343dd42238ba6175c12d8238815314f473b8a7f1e8a041c723875f0b92174405482231b3236146b78acb0d223dec27d8d5084470a8c62187230cfe0efc7978e390ba61c3429f835106a621f49518e7a81530a8c7978e390cea19fc39185d30e1a0bb474c82230a7e0d441a992a328da042c0d681d903ba4c1475c8ed91cca02a4046816301ca0b7405f8be1182e4dcc0c0882703d1088e1118c4281531c8c386853f06a20d4c14780a885db088c1518f2f0e4617442e985d70e1a01341b181591e1608e411e82d125424a8c11f825b1cca3c741a88f4f01ce267463c8c7f0c2e4e4a111c2a31e5e174c2eb831f06ea0ddc1118f0b047208f416892a12546021412d8e651e3a39f47a78acf1d320bb40968eb885db024c0e18df705d92b3e0858e7e84470a8c797837906ee0c7c2e885d706c63a6468a8e7f010a05a41118ace9a2b0c7c1518f2f0e2a17442e985d70baa1c340858113159e3ae474082231e9e02242fc8f4708a238140a387931776389c0c18d149cff05240d681d903ba3ae476c8e6501ca3c049b9882703d204c44c54e3980aa015c73f4a7f94fe041c6218d9907962b2a53fce770a7a0a8c33f87230ba219b4386835106a608145fc8d851d1e18440838d990d2238e4b6382a114fe22341728d9311fa1ab436f4e8f85461c8c38683530e2a17ac151870d0f2605c433f87231d1e33aca9283be9d1f0e5c08388b89d173acc74783631d6d293e5278ed29cf751b473f453d8ba6175c153823d1cf60fdc29e8f0c9cf70a9c2e9853d0ba6175c153823d1e1a0ff473d83b10bd6174c6c682a30e2a1c343c786111fb6239c3ee85d11b0a041cb8a8d991596310c34894069cf719fc39185d70baa0efc0c58189140a280c01b4e519e5e3b5c0d28e510c0e39ea73fce9906c63c2a6e3cdc71f2939160438089071538de7228ede9b8f371c2e885d31b1e38dc71f4e778ba63632722ced30bf23b9a6e5cdcb1f29296634887332cc250d2151ca59054619d433686e89b973c642fc8f72951321f4ac54a5994b237dc6c94a5985463e52522c343146128967ca8f6d0bb63c0a43ec18903164c122f5c65f1b2d14f67228bf88547099c29e85eb071621f47458345054522e667588b91b310a8e386866d0f7a3d4c33f866d1b3238e4151487d8a7a21f46fc82670bd64d1c544838b06861e2c6e5453d95121e2c73b87150cea19f439085d300aa014c02c8a5909ae14f4512934f148939de2e985d704ce08e478c8e771cfe3a2e2e88a890f161754b198dcb9b96354273fce351512190c13392cf05f22fe273bc5d31c8b49c46504e43a772585a720cceb07b2328271ec47704ca2ee271cca050cfe1c8c30383bf117233aa71ac6750cda1bba6e5cdcb1d1516be2d787769c5f096c11b4e2d9da23b5c1938ed89c333bdc798832b1cfd3846023825d26c538162e985d50a5e114263fc5d10ba631e43098c7e9c033c0c79f832b1d1537e62e885d30fe3020c040864a87030e043f894d69b8f174c6e34df78ba2174c6c286131b1937c62c48d6e9b8f371c30f86131c85371e2e885d31c6a38e26ddc6db1e5136de6e3859d1be102a608580a89b4b1e4423b93349b4711dc3254d059a0a35da6ced78f12c9) (ReplayFast.packedGroup 6 0xf0c4da8985169e0c14a87874f13ed11f619590a080730f444da86992b9e0f4c4ce83c3169e1af41f0826f007259cc74795131d2a543c182898908fe263a01cc6992b9e0f4c4ce83c30086011c0248e99053e34943088039269a286201ccb4f07c21af413787c711b6008403d810f046e3a3c01c875714a228348cd8a2a80732d3c1f086bd04de544c3e388db007227e4a8789370df60c149ab8989127626444ca848108fa17842fe82272fd93a665a7826f07c21e8c34c95cf020e26741e186bd008601241428a190d8a4d343438e8f08f2544a74ac75713dd3a3e010807b021e08dc5a78e8f060a543c3ab8a510d262832747c9890d262642745c69929193a0e087807700f60f4c17f97289cff1cd4bcb4e7d821e01dc021804700f61aa413b8e7b85fe0a7a37ac3e10de9393e27592589bff393c13b89b48deb09bc37a49db93b6286a614c6971851276e4ed89a29853011c0249730969f043c4b649db969e276a528c049136221d452849db8eb61cd4087896d13b626141f3830325d92d3e5a781f90eb61cd40878045008e25b44da83e713f24a0449983c32fc52d3e18383dd0eb61cd497689da92bf0c0c6ff47df8fbe60ba4a9c6af07d250e248fc95f0246265236fc95302462622087c91f0dbe30a483f8f6f04e6286c08789a313e626d44fe8b4f0fbe39ea48fcc2907a6247a73dce7b0086011c5a59355078657644e34e7b8e721cd44f4899d13f9265e34887352fd525864cb812312c139de34c86549853261436f810f185227a473b89c70d52010c02484b9091227242d189da9853011c0248c289cef286c0228049083a253c09190be9ce301e403d8392935f1a5c2f846df9ede27cc139810f135e27dc3958043008e0124357868d1ce20a7c72782e507862d2c49488df0dbe184430f85f113d139c650d89af13ee1aa435189e91bc2271a4d7c9f7021e1d3c4fe879d00f201dc03d807d1ce226144e789af13b6253c3b889b49ce327f41e997429cd326744f44e6385be4b9416c4e619322187c4cb4e5b86f20c0c19745af8e560cb419585ae9c5b1a5c2fa4dff8b964dea466c695119936ee34687b099e7071c8094cc9a22e530486f410f821e4f245014c7ba29a46442ed918493871d8c576496593862594022801f003a06040ca907c98531d04a224c219f5a420c0cc9074978b058c8534ae181aa5a24171410f93ee043c50d89b50432268a523c7510c324c7a50dc07900ee01ec03e89ce821f4cec08749af87a2247a087c9af021e296a3fdc08f01c61fec42e4a199436291c2cb8a18959f1ce47374a91889e150250dc58d0b46286a545ccc925112a0e60494c494ff1a34990499d8e8a5d1248fc2730d4e393a429c40100d6225ca9384368033176c00c946488db214c0f8442b88da10aa478c1890636562a45ed57b2a3a4eaa438cbf9107b0f8c5ec483781d25942418d4d103f2580a404c1af02ae2a2a403cdd903d1136e3d187a707a90e6e6798aee84471d7c4f042078996131c920406380c63aa2032c1070b01018e1cd82070e4219fc391880700c63ab40848ee101d203d47318ed5012e23c4303828f052204741df84db14623b64716822318420f245414063840e3b841cd820700c601940708808900f0e6c103806300ca03844038ee1101303a407a8e631daa181c53f828f133a36ea403c2071d5a04241cd87210cfe1c8c77080e901ea398c76a809711e2181c1478291023a041c1df880709b7081c76888f11da607dc07087230e1a0c7c1a8812b29ae098c418883d1db60b1c17f83f72d4e136a403ca31044638b461446078086175c2ea8ace873739740778f7c840f081c45e420dac8223e2103ce6101e6018c0708c790822174c3868043051e31ec1488efb00a6025c4788f49260a3c4407f820d0bb63de440386071d7e0e6c5488e69178a3a0c7ac8809065a06cc438891f1bfe3cccaa082068c0f0a3c77d86071cb63a0a1cdc0f31d3a398463c828f1df608342ed8f7918f623c478880530086025c98282911e920384390867f0e463afc1df811d033620dc1cd8f58906f099402187150e42174c2ea82c715c258c495b81710a75201e0798e61051e3bec63d88f11e2207dc0298043012e4c1407f829100c6038438a867f0e4620c441b8807178a3a7441e8f59058e579c06d929d077e54125e2cf49008639c2106c0f31cc20a3c77d8c7b11e23c440fb80530086025c98280ff05223d240318bc51eb208344188837100e20f474e8e718dfe2a444c58e83065a049241ec06300ca03841b5883c841b07dc032820c978b39845e2826301e60a3c77d8c7b11e23c440fb80530086025c98280ff00c6019407087210e460b1c73495e701ae2b8474e811d035a4b3c106846f10623ddc406851d02792f160798e6118f623c478882911e9217441478efb00c6019439185d30e1a3ccc1a8832718e6083c419886b06fe37fc1148f59058e2f12734c1dd058e035a732c401086d08ae115813a9cc303c40798f2083db555c401882903d9391e22d93409c73117c9a04e2781f2267270cc199272138560cc960e9c0b3b1c0cb8e869bef3b1c0cd8f4a95230154548455388ce13c49b285529b8f06c4af6485390a60baa63dc0f31cd12b8633a867d09a6110a068c5d31ce22b84068861f18f5146608485189b773b6c76888f11da607dc07f809701ee)))) (q (q (ReplayFast.packedGroup 6 0x3ac0799006923f020c040864e91b7035436983ed27f5137600e86d30eda112c30796b309ba08cc99193af028e1502450c0eb1c2921962308469248920c601e803b1f491f960b888308dd72cf45a4821916b91b7e46a937d0eaa0de4c22836d0c225c9a35fc2b1055e474a332d04120760ab48264651a16a068c7fc44cd805e00cc0ca44bd83f20f341a840b58d5209e405a829e892f240464281f90f8511ee0ec93ee855700fca5b4237929a4d0a087c1f9062e0d5a03ec15b027901ee43d935b119e24b42bc86590f6101de00e808b163e09943c7406d8d2e18e49d8404982c214740e88a4f142e23e2023c4092c61011629780610066114201cc19d2755008e1b08e74803f1cd49eb96f0803b007c00e810f12da26d40228e71004600e4087804900da280c4b689a3060e0f64023837326b250a44f740478092043c4b6801d008b268c24b8023008a011c1a783c3174e203a036c03914065a9c4f94049803e26d2021c72b2a15008e00e8049288e27a2010c80f26a249aa00fc01d03f2011402383cd2501007600e89c7021e01dc03d806d05fe007c73e807c803b010c4e48b4f097a125c34789850f361cdc3d584e10d1e1afc23d80770086008c00e810f01b6008403d89291242228446f86e10dba184415584cd1cce10cc3f28665055208dc81c42ab89c21a3c087802100f60aac15787e5046a3c3a21ac68509710e4639b982e808700e45018043255227da021c497097a19441c882e50d1a26143988043008e0a6c21a83c30d461eb44f489270c3e2354c2289a28ca312f44c2801f021e27f44b689b513461a34284c3d9292112f603689f2872301b44f992a9092e261408789f712da1a3439b810f004201ec359823513460de43aa96e52b5e27bc308973685771cc4b72407d87aa5ca2036c985007201b4501407989fa15e2036c07b00f201b41ca810f00ee008403e84970f361cdc4b689f70722184415d89e91852273c11b89ef13461d44022804906060de44f082292392142484c42bb857627da21ac043008e219215dc3910c220aec4d188eb27e661121c8c4bd13d21944087802100f60e4421a89ee8723043c4b6802100f617dc11b83908ca3043c4b6802100f61da411b89ef0723268c1bc8390897b011c02489ae892f007c4fe4435846a2872036c01f0d3a01b21c8c22914a5007e00f84350722007c0228047092e0d3c4c24497803e01e403d974307290e4600f8079008e01ec18f8497097a19448d7832b07224842328c497063e01e403d898e897b125c18f801f00f2011403d898f2169125e00f84358e7e527215dc94f1275007e1e9801e856f068c0cb8fc2840f1a9c3dd401f803e008c4ce810f004201ec03e8235040e1da4b9b93330ca1081e1e8807b003e0f0c011899d00fa193410386990d861bac172810f12da27bc4da89a3056709bc15b420787a2007c1e1810f040e27dc4b689ef136a3ba44d142079382363c4d682191459007e01187630e7e01ec03c838b0f22474400f899d00fa081c651864a840f50a4011c0391405007e15996731cd2007c34c84350dbe081c71095cf0045081e73482b32ce600e421a8a1314960aec39c86112336238c45a98111b3a21ba011c039021e01dc00e8023009201f406d8a23089e081a240c22911b1081e10390530986414221ac2b32d4e007a15dc2b3003e00e4b538a32803f39a41599673133a00e4011807b00fa007c5198a07145a1d8c94e9429142a28ac227864b09c2184c694924f086a289a00fc039003e292c1598e832ba236744b2401f8566267400f802300f601f43b194290c9634a4281876326961cfc3d187cb0cd619d43de8727066e4ba2159ce69133a043c03c807700f601f4159897d12860aec3288497090225c224bc10f057625ec4bb89730c3e1a2c02280490bbe047c20e819d21790aee087803912fe25dc39682bb2b4e25c44b98975266613ec2a387691cde18544bc42b3933a00e403d807d0566296c52484970d32569c51f93330ed21934710859d143d125e1598963008a01245178e831332048c2408a8f14211206353810f00ee010c023807b0af62f5c73d42b3943600e45019811133a01ec03e848105661a6436193330ed2193437442b3883a1a4c0878077008a010c00e8021009201ec03e8651097a4e7c06d9429046e25648cd90bd1ed6400482a924723ae236c4b0891f092e0accb3449598c3e185452b44bd80f601f4328841d00f20114024856d097a187c4b08995147912f620e8e8c8903267403c807b00fa276c32884bd0ada12047308989131a15ec79c44bd8ed61f2c4e386790cd6010c024857b0979120603d807d133a276c3288045090228f44ac8a090c3e048c2bd90c8890301f403c856d00f626744ed8651008601242a384810d4a503c2bd8d23097912060228a0f0902187c86249db8576271a4cac54721751b7e01c8a13083a28ca15dc57b0575120636f8a0680732d3c01c8481021e01dc03d82ff0d7a010c02386a72e524c3414f83c3136a09acada89a2932307e4940498f929e0e4449d494f808a011c1938329212d24ee022804723560cb485547c7860a543a01cc9db007227f434c8dff169e00e44ed87c713fa3a2c4c289f7060a1d3ca8783c5129d1f1e01c89db13fa17f634c85e18e7e1ef201cc9db007227f2240c9db13f900e61e9803907a2) (q (ReplayFast.packedGroup 6 0x2966be8878c9427284c6878cc707b23062509ca1317ba0f9c6444a1387c20f745e84a0f89f63c124cdc99b0b36165c2c98b7294035814b04819493f70224042856892fb07e418983cf2ccd25e64bc897d306527d639b83c70cc11f1e1e287c693e3432ca68925e82930a9c2fb822928a640f49ef80df01ba448c015807f0292456c0d790ec93df01fc1c545178ea623a446a94890bf6145c3ba49ed834a3f8a4f3c3790eaa1de24efc1a91fb1276e11a825904b61e3a4ecc26104ce0d524e6c68f09d6597a4e2d50118ee1cf46fd49bf8d6a1abc60d49bd84ea598a4ddc4070859238e13994fe916b098c12f829a902300ec07693408bbf0d840f88dd9145d14fe0ad8555142e01f2187c0ef2c69047e08f8bea845716345f5411f97ce047c5f6858d04562fe208fc5d9023e2f8c5f384fb0c3e172c3cf95b71782276c5e4411f97de2f9c30f85df2336047c47188b510de067453d422b8b12163c2c58be916622f94aac83f1179208645ec40bf861e14fc5e440118ba21d04393400f848620443fe80bf001e004411549b382e258a24c1c1090a3a258a4bfc4c7018925361f8944e92970784a8281de927b09741a8489f915a216439e812313de50cc28745e58b960cb419197010bc92276509860512fd2096bac972c90431acc494892711be518c46a86dd05ce0ba43bb877508ce1fa60b387e8901311fcae593bc8df349ecb1046398f3e53e22f1c3631011127e01d803f008200f484a8fa7095e424219ac03b00823fe491884af244d08760d589ed13ea0cd44fd89d9043a27c424f85fc843b276419a89fb13be087424fc3c3129a273437c95d11365087639f92990f7a279c352821d13890cd64ec849f066a27c224fc9d913be5a9c2c68a00866b252c4e6421d8bc6227401d8041093d06ae19a89f513b200ec01e894d14b2279c4dd821d138a1a54410889f1136209449481ab280e05dc0c089832e2a26ca10eca5913ce26ec10e89cd0e6a5074617421d8e8224f401d803d0d1a27c403686392d4a08743788d25051e0a340458a0f1f59208634a8820937725341e583c913061ca44d945f9a37a46d42fc91a093031d8c3c8494b8e6a30bca0d982e928f18e420f483b84be0e2a40fc3f111ad0cd64fd89f50e7e59cc4e686a7302257443de89d9078600fc01e881f12960cd44a3481f878600ec01f86f91376260441d873d137a348434789bf00da18e414686f08df300ec01e81810df2207c0d54d9d807600fc02091b3051e400a692c2fd0de1348e34e9279185238822f1c68b0bc5348601d8041295e504461748e58ebe2392662c11124b932d62f49150994718e49f44a59807e010452c482180760104a5744858792121219ac3050669178e01f80410c26178a24fc4eb093d0cd627d873d2eda5d9419a481f904213ec458976c8df31bec37c803b007a06040d58f23103d30be27d976c8a7b08ec11e8089006a113a00ec01d0a7904b600e812c90fb007443e4c29803a33125efc01d17bd302e00e8f8e902b007440a4449803a11225ebc01d2cf52f1e00e9680963f007458f4ba7803a4a12140c01d05012d3e00e94e0965300749d7440d803a10324d5c01d13552a3e00e932294b700749884a57803a4c12529c01d258100de00e8036811700740454a518f4e0642177c15928ee0bba525c45910a52926150827904ee063251fc6c32f35276ec2289db12210c36348872d286a0c349904a3d9dfa1ef2519d387039e06f48734a2f82b204ea39cc73916510cce3b38332933b01444ce404988ce0122404c109101100661268018848300fc12044c98b661322516c505196928ae1e48c2e91cb1cd447249fd8e6627f21b3c1f906cd269e38e87e4907b1e9c4d34837809620da1f5c3eb107928a639b8c0a944f1cbca374a2389123d82437c73910dd047e349811e90771a4c41d4a1f8e56510250ec3d9178d27be39e89ee91931cd446449c98e5a2722092c1550249286e22c8e64897b0c4c25e404588de011250cc76324d1285627f9824942715ecb7e485d81c62172508c1f92895147e0fc851e86a307e41a8435783f20d5a1a9c1f906a51d2e0fc874a941f05bc0b887948ddb1a6c3764a0d8f425b3a504c1f91f11281e3cd8f7a94071d44a9945f38d3617ca4fec79b305127e658992c293ef1db469049f383f256624f7c305306d27a639e94ba93c31cdcb5447718f3e1dc24edc7312b2d273e396959093931d3ca81487f808221fa037c05700dd271e6d98c7893831a3cbb149b5abde16e49ba8958935f093c5144125820204924d6c5e91347101cb19499d81e6391a4ccc49b114104860e881550202148c0098120809316d402441d5933246040ea9032933307040df904e932b166469f498f8b36165c5ad498d973a4ef24c4c73d298d12160bc8484930b05940b1877892ff4f2c26a813f2a8d25f642293b90d36122436285d50ba631e4b18841109ae4d34aea82f51ca525eeabe8b6a92f3007442293b904ca1b14244919d09a659e407c8471256e1c343908715177215849c4853a92ef05c464089770ece15a24bbc1712a7925d60fb88bc86ab07e41aa4973a6e2293a4b8c4c11b4a375c2c58ba292db0bfc153952092cb148c9c84963835e04f24b0c15f0346267c96a40138ffe22540608013086d25660df81ea929f00ec07187da9287124c1ff84289277) (ReplayFast.packedGroup 6 0xf8c3fc5011991613ac64a48418ce22102345c68d0d16360a639cce30c26338210fc6d7043e187c639500199ce362464e8bf507b223b27f4c46508be49027eacfe91faa42bc19591ac9fff05b4b0f4c6f98de421a7f5d02f0996462a7f4cfd506520c9c8494c6fa2d20cac8a64c6798a231bc2ce8c669faf058c99f4fd5a34e429419692089fa70144027804b206d3f0e23b933c9f734f4423b8fac9f5f00f4020803b1f5d21967eb8fd48c37186c4328f37a49e11649234f1da2d2092c8a64e3380a23c726e1cdc320ca05648404db99f8636e46c0445181f2341c17880d701ba00bc05184511e6d253e7f48fd280cf253c30d846109c613a47198f7300ce3ee27f4c15702c643bc36d90f89ee73dcc7f44fd781e23d727eacf5d01ea03b47ee4ecb807a00fc01d8fa69c6706d40dd90d4975b13542378fa4975713942758d168ae715cc5d686191755219622d88648c371884313861b1c65071676581c48ae7187c2b94fd382ae058c87a4fc7849e090c8a94a57823a295a7e1c61f26713eee079804d02ae5944b244f1981ee025c78c95149f1701347c54fb9a27a1b6c89c4fad8c9e191c13097aa9f4b1b3c7cfc4d91f3b135424784509f1b03cc0f5882b105a1e644ce8864999301347c6490d8996485a0e7c0f11219071666481c52042073c8674f079e0e24327a5c15d1e953e6e0ab980903d13e5e22d82409f1f0924127914a928b023c0db92d5128a20a27b9d0010db63ffa4a7cf7308c211a48fa40c3929e4dcc0614f8d80a2013c8744f8b809e012c80a4f8980ae095c0454f87a2c6410c0db90f29ef7458c0d790f2946728cc8279181036e44025e2ce53178924ee49d80ef1fc5311e0798c469b87057c0ae815521b937066e18dc09ef303cc9004d0780a6341a4ccd1271fda26648fb4f7780ae022a7b9d1ff08ca47c2765c1c51d9606f40dc90109ee345c48c48ed5223e464c0af8eaa9edf3db492d845f24a13db6234845b24a93dae82195191fd93d767ae80eb01e63faa7aecfd701de457a506ca8f2519038e506902901c63f5a7accf591eba03bc0748f9a9ebb3f74071902e9eb303ac07980e51f3d3d3e82e81b722153d2e0b1815720cd3d2602980f70115311e072905c921b311c486903e9e8f2d241ee8b6e9e8b09741318354941b03ac0728f9c8dcb2dac30f8b648dc71d8450646538dca194c3714f3f9a7a16946b64f39819e03f2799d143232606bc8854f0d82ba3c32798c4e11a653cbe1278f29a8ee0baa791c4e909de347a790c15d03d13c76025901a9e37039c0768f9a9e332bb406d4f1381e23c1a788c2e726853c3e88781b720c53c360b0815521c53c2e0ab816520d13c1e07390329c73014471c4f0583b215aa781c0bf17f13c0634d93489dfb1a8c77dc74124f93bde2c98589161d3bbe237852f02da15ba774c7a30b664da2773c58b0b2e35ba755c4611d553b86336867d09713b7e07787db0f324dcc3fb962109be02ba76dc1d928d90cfe0fc833f0e4d3b56028804f22a9091e76a824704a2090c8e542479daa46fc12391e49dab0914129824f23853b4e8e6824323cd370e123825322a537068ac824522dd32a60fe92dc90d7094cbc8413b8496591200ac24b06c23e1c434886b101a20cc00a813a804705541b080232c460dfa47acc21034e23d25fecdc11952370c1de8bfc85530aa4b894ed1833e06847d24c219f8e3082765d0d1222e06dc81241c59d9607240d981c520253b2e66481b1035e4062007c2af001d3b1e0cc81971f6d3afe5528a6303062af2679cebf039633ca75fd02103a2433a75dcb331872079c54243819faa3e947dc8fd91fa605541b1824506560e0275cd06521b24374b4190da9d6f3eec2628f968243116c26181209d6b19ac9e34eb3ae4a1c9a754d2592016126c9254ea1a08613148fd4e9f898e130c82d4e9d8bd20a7a74dc12716552b6610c8ad894fb2b8c7ed8a7c9d33163c55e4e958b1a2bea747c6990f793a361148a1e9d172a4c1ec8a7a9d072b1c73ec219157139ee3ac8a989ce30f6c5514e6f86262a92734c55b0b89399e39e94ac913333a444c8c9e9ccb296c97e4e6187a24c025a2c5d10d461a1a4ddd28b0c920c1c1ee8b44867b07e419e48878d9a4ab2440c4730f061e240ff89bb0e4d14fe2008881110e550c21c45198212119c28c8c090a7d394e0b0816502ce4202723cb5f1c3b2dbc70ac59f16c1384e1428293099d3826257951e9b9b17a40ff89a30e4d019e07587f51142019c6e64a87950e2b8c53e8a970e7a088a6ffd17f216e065c89a4239840208e26fdc3d9154537668a185b9223d36ce0c08b5695fb2bf42cf8b0699771d6c3ab8759197536965718a7d143a2a5a692d6d11815341e07c808a98ef42ac847907d1f6e427483681990bc52e3ea988c7696a72aac537983d16a52aae5c78aab02f6341a5c7c17903062c1a5c6cb8d171e2ea470985a11c39348602b825b0115343e2dc90c284470c0c1114cc7860a13ec0c08f23113d26be0b189ae991354c43938c77a8320652617c7bf17374eb42bf4b8f971e38245cd4b8f8b4e2e3a60dc59f0b462b6a60cc4eb09be2b9256fcb1515a6138456f4be387ce29ea5eed12722861b6c8a34bc1995e0f746f14b8d971a166c2ca858f1c1d2e365c68ba30b122e625c6c5930b1a2e3252cc76714b12dce2dc85b724ad))) (q (ReplayFast.packedGroup 6 0xebc87a8665053e26b4abf45e794c615a43328e9d0bcd1fc623f801e863b1b5c8e88fcb063a4f24a9d94b10ad250a4a3986d7279252c49f293c70cea19ac3b187a50b0a1cfc3de934b0fe20edc75951ed834e06947db51d1863a4f2436b88efaa7652c42e18568863b51cc7e593c70cea19ec33594290ec61e9436b88ef08ee1e14a9891d10f7a0ec414f82610c96085c18e91e5aa620044b70974ea1df43bc88648efa78e19ec335876323a21cfc3de934b02e623ba8e8d4731f964f1c33d866b182e0a827e5cfcb0e7e106c8e851d782ba474e0b190aaa3a347449e486d713f63d9c17f51d19f961cfc3c2841b227944d66648f36a23315949e48763223203e47d844e189c22ada80dc1bb21ad3f2e7e592a921253f2e7e58b8f0aca4f24a3987630dae406c7d894cd01f244641fa4fc59f8a06640cb8faaa2334f1c33a87630f4a421eabb81dea0372e3c2b293c70cea1d8c3d2957720353f2e2c28fca8fe315949f2828d1f621e3c2fa87f0a03719ec335866510ca0a7c3c592e318ed3f2e95486bf21253ec62b2856322693e367c690791f9644627c6cf8d1f9606647d84f8da036421a5c7d2a9278e19ac2bf86551f190ede1db87a5171d3e362c18f8ca397098c9d451c9a21647741b1921aa38743e40d2919123421b6c8f54f0f9b723c3c8cc51bf9f9e068c87c4f87a14a3c3c7c386db1e9d46d60088c7ca367547c07d90e2a35b068c7f6400fa2c640cc8ac90e7001e456a18cc18b063200da8d3c1072a613d3e7a79192a34348b40d290c2a32348cc0d290cca0df464c7f4d0070346430a7c6d1972016496483790ca9e6f3e34b258fe91e6d45668b890e706c6456a352c6db249112ee8ac90ca885b12dc35294050976122c216518b99e643d28c2c82710524dcc66594f311423e828bfcb3316ba2d846638b48a2f7267c8dd5177832e0694899516fa2f2447c0cf908e90931aa41458686856f0adc42450b78b02438a332d0a517ba19940cb90b68a07140c0085015896e55743549015053e122ca9190e29f83068c1958fc09e3703c478d5159a32e065c8a24c7798ee456494d515f8d520a828accc77032e45560d18fd0a2a70f54146963906a9453688790f30db6442a82ec6db247d3c1e3548275053d073e0e78f06988f48048ee921b2216311c82e514b8656008a623c0e702b2003a0c3d1930386450c885905d188e055c0848093030e07a2798cf311a3d44f62be90e2a2735464805513580ee01cc17f47bf8e7e1efa0e1d05d2286070c8854f7b858e4a5a6d6d1972462066c8a241a19b5a06848ba4e4f81f601da532ca651c9e29ba799d0a517ba06bc7998f7b0db6443a7e7cfed201a1b6c8034c6fa53e36e46378fcf20f9448e03a80710add441638c811ca1f3428486686db218543d65338a6d0b3a29aa877c1572016251483050e983f20d0c3c750e3a4b2438690286db24c543767c887e4a1b7481436d8f912b06498a679ccf3036a409c0db90d6a1b31c2c9034187a68a061a86ac7270f1e0cdc8e850c58dae174c2e88da318fd42f68138fd1128a435a85dc0f900ed42de85086db219942ce885914323ba178c90d4f7b9ef6449a857d1932186065c8a14c2196b213ac5b146bf9842465a332cbdd214a065c86142b58d7e199415a91eca14f42840cb9126a14b4ad48b140c38562030a84cd3512b193fde25b955d091211cc4fc840309a529d66158c331846086461f4a7194e229ac5348a672cba29d24f0c15913c13fd60ec94a0886b19cc21a44adad5e12b225ad6af09693f364f181f29b5b36b47fa8199226136b60cd8fcc84734a8c11c835498f731ec6d64fa9809a441215bcff7056e06647d44fcf83463f3a83fcac9158e2adc55d907f15853f2e0cb81a31f9512d6336867d0969424e55e8ab70b3a2aea848cabf09ca2ada15ac2b52381082e1058d4e89531e94a9897bb07e2063a144c12909520a2252bc7230e42295a846c19f2239420e5e3835287330e646a44b45a0d22d1283fc72b280141d65638ac9194a2b0a4f0c363001d25465528a7b150a2784564423792a208da838c6d105fe3f82837c1a3159938ce0268e329fd33e347f4964aa0d311ccb4250538112414a833c31506a9416e041807f0ad93dce020803b1ee5415623b864f20a702142b65051aa7652c42b6440788e6101cb2b4ff1a14a068c7f84fbf88b611a48fc4fb385264a92768c4e309de2dd2610d38f20f606647d948f591ea30847688fbf20dd3fde15b90709f8b3f140d190729f6b298c5a483c916d931eeb858ff7034642ca637c19703323ed2630cc7b231631bc870852318c1413635196e69fbf1a2c7ef503f84ca341a51bcac7146e2a127efcac9154a2a14a488a7a9f9b069c7e641a19fbe068488e46bf8d7e199281dcb670c262d92633cc6720730f141e58ce898cf319c1e48c2a9fcb54c41d8981a9bbf424c8a681a31fc936a614382950d0d366e6cd8ddf1b3613846d45037acca02e2814c67128b13f8633598069e973f847a5908a940b1cc44828a049fc35c6c0d381a51f653d2e9fc8fde9b870fc40f24dada2ee42340d48fe098e3187c30c8dac94831b5c5204c199e96370a56fc7a502da55da566c6d715be30642728acc948331c4520502188de114a80dc19d1fb9405635484baa02703f4b024c4f843e313a5f7d61f03c9047e08f8bee8ff3) (q (ReplayFast.packedGroup 6 0x2cd60e18b5a93e34aa400b87631e3233cc0338a632552005c3b18f19285240840338cf30f0f1e1c5ad49ada14e458a3c3ce9f215d0d3e00b834f25524f1c33a876328e6019c04c8543031e0644a24811b0a3e26b21a7d2a90976424a0e1ce9f196506ae3b193c9278e3ec433d8711077e0dea06bc1c303e5019e36b95490356035c82880668513319c84940d782e606ac829839280cf0d3c14480d70356295c00b80670f0e27c252bd3010acd1e1ea1484890f0e133473c49f18dae50a40d590550a8641fc8e190a48513005c03386d701ae50a40d590552a921e940ef81e108860f5c94e86cf0e121c641a993ad051236e47ef919123310d3e00b80d703560d3ca9a806708a24f6c2b3445187aa0a5c1aa4067aa920fc40338dc2869f035caa480170f4a077c0298443012e295c3678489109106ae06b9549002e50a436b876f28e64aa49e383f12042110c33581df08a20a4407d828f05fe098c13293b1047e27ec2d981ab099a31f42218493069d26b6849919713e20694918434f98320d3c7198f6f12da3f5463091a1150925b674f88ab01e603a48194653a126319c9184217842e17d2228d3c70cea1d8caa480172552110c0ef87a508a21e14a98947307e25d4a228c0172a924aa422181df01324f1c33a947307e21d8c3d28451278e19ac06b80170ca612bc77d95492552110c0ef80990cea51cc1f883d70ec61e940ca953103f2305c85291c31fbd194e9e3866b0caa170c85b40d7802e587406b80170f4a370c0ef80992a3e020482d80fb0ec643142c284518e7e5d3a0f9d1c9188d035e00b961d002e035c2e18f6681af547c0ef4067ac26110a00bc01703e6515200bc1f30dae005ca1480d70a86019c329856720a641442bd933b278611440c8837b0e32454c5a248818dae15cc8cc9063201a03944b6406783e61b5c00b942901ae41542b3905320b616cc2f38865214a3f3c44089ad253a1b3c24493cb0e12304c73c92b9252a5354b1c930f048e29048598bdd221e019cafe49ad94e24f347994881802e07cc36b942901ae415488888808ca7170c59a41f3aa921b5c00b905103e62cd400b942901ae150c2e1857b20e907ce36b8017285241542f341afa28a44340d7919683a3439c0e8903281af194ca2a86d72852194c06b81f32c2611465d682c72a7652c422841f38f4a1b5ca14801720aa035c82886d127860afc99d865306f61c244d6861b032207ca5a2c8f520fd26b65a281288c373dec9e1929683e731bc8c540d9994a0e6206bc65328aa005ca1486d720aa194c4d68b3501b2005ca14905320b607cc73c802f0066035c99d85e7031a3ccc53141f3ac72429487c815d1f9e00ec2f3929d0e2a1c2436796130b662194a1487a509a619c4834893124fa0b4430d8247199207ca06cc01728521b5c82a94292042194c4d68b350b66219400b90a51f9e43e42f3803b02ba414c82d93cd01b20374799802f27860b44b979639048e44d259ac0170acd29f62e18566935b194ca2a9429002e1b5c82a9429175a194c00b88818bce3e1c538483596fa2dec6528b7681df03b407792008ca750a4aa4801720a608ec36b905520a258e412385670b66416c7e790f910ca42942f3803b02ba194c7ff88352c26076c5d64835835a4084bee8cc907e23cdc266972e8ca716cc0d6815d03d620a46658e4b17b9194632891788bcf46fc85243b79b72498a1c0d29f1d8e455483e4207840e0f5218ec3f124d202c63e88719293d005e18e80b1278e005c33a867b0f4a0e0425f95d9044222021c0d3c7063a07e400b80b1070e19ac3de86d720e2106c7b340b1802e0c740fc834f0dae1d8c3c7942908ee0984110864a811b07e43c583870682101c86a40178dae4aa49e3876328e619d418e81f915be179c25f847309260f0c18f867b0cd650a49e4902107ae1dbc3d283cd076e0b9414694b10ad24a841fa85b31f6206b488c80e101f205dca988195099a023463e96570bb24794308878b0602005c73783a710f24d5c46f88350ca6005c60c8cc91d960e040f588291996200c05884e31d6e592c0928fab04963e9a41aca7d152d005e00b8ddf135a3fc41258211106a1fdc0589006935b40bc78e8feb1fba58846888210802f30641c08e9f11de26b40d18fe7200a3fcc122836308b6148c00b49ada12e42747cb90c091df3ef40d1906c870330641c080b10fee1fcc41a8eb91d3e40cc8ac82e08bcf0c749e486d70bce60442c288ee8bcf0c749e3867b0cd61d8ca1486d7171e158c1dbc1f9053e0d0410d82210c961e3a18ec3b70dae4f1c18e84bf0cf619ac9e487630bce576412e82ff1d3a4a3a2f3d2a9076e51cc18e86d7278e12fc23993c9296215a4b3983d507e23dec9f29429182e0a344d6902123164a7c7638cf31f8a41f40d18fc11f923e642658b348a07076c9ef43b7a78e19ec33582a1278e0c7425f83b727924aa4a3985030bce3d9cb3983d48bcf4aa49e493c70cd61d8c06d802f18fa3a7405a45038ec61e941d783f101be00bc015850318f90ede4d685e7076e33ca071cf1b01c53a762f493a28bcf26b41db85e6935b1d8c3d2816d029a00cc08b811523690ede9e3867528e61d8c3d283b107aa1cfc1db84cd23ca31f22f3c6d7278e0c740ef954708e619ec3359429135a0f542bd85e6935b4aa49e381df0cea19ec33594730f4a) (ReplayFast.packedGroup 6 0x15843b3808b18fa150c35f90e30c2233bc5778b0715a62c4472cc4fb159d341657e84c1035a145426a852f0df12bf608d901515f931f63a086410f1d2bf692c86bf159928b655f8abd0b1a2b2a4d1d36d1141242e3b38e9d0f1e19044d1890a928b31f430284ff0a810baea15962b0a81046e0d6811b03b6075c175960b052e432c90f9205221a48f48dd824f22950baeb05811b03b6075c0d685152f8a465c90f9205221a48f40788e5884231be483084c724b1046eb0586d702360bac14b88012196487c90291bb049e0cac86581ad0dae14548cb90b72d3a5d2c0b685d9221a084408095172781242e302854090035014ba590e2894335dc5168d0485d7046cb0581ad05d60514297857108e61282175d60b2f8a038c60c9197201641844a2910c818b039c062880105d51be680590cb20c2443437c88f882371d9c2b0855f02360154089890b0a5e2bf4a9a80991d2a065485b87851b612bf6b0581ad01fa022c57e842d09435f1475484a095fb5f1425084931d5244f4320959c8943070c57e411b8ece582c0f283b1094254d404c8451032a046c74a44a1ac16073c2504e9d8ece1c3c93285409d2b1e8c9a586550cda55fa42ed54f1ed50a8e0f482a3104e093c9b98ff310ba4122737d1ef21e60d848f3422da1e608b485044a1af8a1282719c7a307a238ca72cc3611f35392e26a8d15093138ce8d381949bbf14c40f24dc38f4e51ea6d8c7a71b6136d679081e902c642a26d8c3b310fa1c9a001c003278131be7738c6e9a2323e440688271e4132ce66597d498e32b2c55b8597157d31bea288d3e98cf3f9436683f698c3458c81980e7001d311e0fc83d48d4b493435291f68cdf5c7caa3866f1fed306e1278fd6975b42f48c281e89757039c8184b77a06654647f14b459f7e1c4a59ac7a32a6202641e8819494af4804420c4c323f51a0e1a587e50cde1a0c14f477d94ae21043be4afda2724182216d40508e610b4bd84afb81ca03c48204aeb9f1e4524125915c94fb29f456fcc1b15ba16a457d4a7d960a2c3c2ce8aea829731c40a54a71aa2a3954b0e8489308112c62088c7905ae0b3c2584a5790820a7c33d84d293f717542e9867d0cea3cd24bac1971d9125b65658abd129f167c55d488191022c5c77b8b0491032bf477b8e94906b20d4440908b033641ea440c835034a423241ad0b122ea065c89847d39e9a066c7644653aa5e08f418a8350848f2eac79840678346396200bc01702e2091c03392a90ca6005c0b886cf001a4f2c2c2465380ce4aa453e434f869e447c0e390e6894343bc8cb434f836a406a144d197201606648a2414b9b6a36c2087c10d0329019e00b806702e2582caf186d72852043c0a5861b19e640842a18835048f604409a414baa92414209fccf31101043e03394292042005c0b885430dae159c82a813f021e54942e1857b15e23ccc0a595151069052eaa497cc827f019c82d801702e21284087c067002e05c42b684730ace16cc36b942920aa414c8108fcf1ee64294432960b17ba0664087814b1e6629c2087d0a5285206b4aa4823b2bc633241c9894f048e3cda04ec1571289019e9e380170cea1d8c3d287e4802f50a403380172c2651540ee8bac802f019c08786d7027e414403394550dae50a409f9055002e019c32981ad0512043c22181cf027e3fd45ee90f9214a0274bf987d2813b019c0878017088650a4810816d029a00c411e8fd3035a0a2404e81cf027e00ccad590f9214a091c01e815d1e6e16cc2b34289827e019c00b86531fea1b5ca1490550cc904fe0339455002e019c3298763278e19d456f87890e7e07e40b6814d0f4a56047fa80310056027401995ab07ae043c22186d7285240841f8823d1fa604fc07d8291051e0bfca77823f13f616cc05c849312a23dbc8b78b7722ee474a09fc067021e005c2219429204205b4329814d006208f47e981ad0ec64f1c33a8adf0f121e94ac0809d006656ac7fa90f9039e42943328247007a057479b85b30ad2115c9a1409d80ce043c0b6813f069e0274367800d2795043eaa49454813b1b5c00b809d00ce194c148816d029a3fd4147810f022a0a1c1df834f027e295c01892dd2d1e0a22329d3c328aa3ffcc004289851212ec329413f802e027407d813f00cd194e8d791cf242242d44ba9132869f019c0b680170f4a1d8c95493c7029a19ac33a81152aea19540fc878928aa28642288652813b027453e413f82da51ac0a6409d80ce05b43d293c7029a19d4ac090e280cf2cd436b8017027e0d3c04e84b309562d14a1480671caa2eb4810849301f60a3c17f849f047e09941318c1913f616cc7198f4f1ede25b25bbc96d215d06ae23b92aa813b005c09f81ab0dae03ec05c8295050e0274b3690508357019c09f86d7002e03eca8f81ab278e19ac00b834f027e0a442f08586968b4f0c15f966c869f0d3c53e49f1837e06ec80f41ab81f60a440d5413f80ce005c4f88b35168a50a43d286d716ee545409f80f71caa4a74b0982cf0e2a55aca8f90551e652ddea1486d720aa3e1a59ac067002e50a43d28b35253a1c54ab98bac966b005c03395152852408459a4835838620d25a2c9f128521b5c2e1955121c527c695480170ec63c649e3867500ce1e944f88b771f0e2d125c7c1c314cd2dde04c87852de52d1600b806728524aa481087631e32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc548421d845a087401c45e98876027c809443b94a25bca10ec8ef009a18bc85782b71f8a3b4410e89af09ca2d6a116cc1910ca29bc53384e52326430c80386db2215032613486410f1615843b38477023603242c087a30fca0d3c249803909121a8425c85e9093e18bc3208515087608b2064c7850ac21d9c23b8a51181654c407e80c9031d10ee4328c771a423ce47838e2e845b3064432893f128229bc116899f011613bc79c8f1114bd00e660c88312326458c84791711fc6447c873830f049e01343fb8eab100a462401c8cb4873733cc0718bad16ed09a613482ab8afe046a134c269055605b42b88457023617e457890f9007a5f4c777853109261454852815d0b021edc59a8665073616e4352920124b649440788251087517e6155853104d23bbc0b697d3097e18244918af109261b5c28a90a50bce17e41cd859b0b722c9c92d45f9914a4292155d14d0bf2229c85281ad0236013428a815714962bbc87c803d11f2204c4068827055603c471c925b0b7207c2525c5810235229e08d84af092609a428a90a50376263c85281bb02ae013477485b92ae6480492d9249039e0944232804108764d04928881308de23e464090f88db7375c68445f99f9e453428a90a510ca06ec5c2960b21f2179c688426984d242922bac15d02c6427a21dc0510fce01ac4428897087503060288a4a800300243cc80010fb61ff444780c11436415a21dc4012a8610ea29fd0c103464012134ce9f0ac209a40d69329161d09a674f852f02361d9c60a85610abe14542bf8f6f21f2057401e8493114a12bc25586a504d2480452b920723f603cc2dc853f114d09a624980f104d2496c92a85b9098615d2134c4931ede094436d8f7f24a2014442984010fb61f9c26081c3111e22141348f490876519412f82590bf122967b790f902ba00f47e788650bce229476e920114ae16e45a248a5a4b649542dc88a49dbb094436d925100a24d0a74fd0a5229a06ec3b38c1521f245340ab804d0a2a23e44098e9f1dba0aae900920701e611a41558ef7852e469276ece9f229a14543b38c1521f223e4406882702ae21942f381eb1d8f16e49004e9fa29a145408d8767182a43e447c880d104e204c01e815701e23a7c8a6804d1c72496c2bf84af249a59441248297237938e612886db1c724d0492884650d4a12bcb154e9f82ae3f3c2f392d49baf209c414880d199657ec09e4c15a1d253425c2d0a50a2a2c3c5ee8199229a201e0ab8109100e04f24d1ce1911f213ac4d14b178b721fd2588c8f926da58d24b1c10912c52c1e9ca84d4959b305475781cd1db9046e7c8811a93e313a49a141d193e2074225acb071d3d046e25a811b02da2c42400c113298518966bb85051a8912de21684b6835f465c0dd910c823712d408d81711621046e08d84b50c4a57fc92c81af2a3e5f1477b8acc835f12ec0d78a648c4b12d4aff811b10021b5c85b84772d3a3e4c88680850c9e18942448ef70d962122312d259232e424476384bb036e1892400c6d710012c3e85281b517b92c1e5878b170b4e2c1a587c58f0b362c3a4c7cd770a0a2e124b8c9711bae263c5bf495981ca25624dac0f31369194ea2986528633062418c4f1d84ae4c2a5e2c15d17893c6e3cf979e8277057c09d4e1981d63862785c0a703293bee3628f60843b1dbc10e4eb38d32573a4bfc0e912fd260e0b2898292c7055c4b14e4b82ba3c2a6dac6c52795269e38b89a69a531d9c6944a15891e2852005c03f001513b634784ec95071cbc5414ccd8e6e3332610d145039a48f20d8d061232e06c48a24c15836a070475e49759d1225d47724a6da0ba48da334c7891d6512d66da8f910ece12d47c987e4896b046c7258a6d013212d4a8f8081218a19a45288099236654d4b5b8b292afd12d65288c15096a1e1485b4a6d823629b48cb9259228a06d46104a6d8236392c5368efb069e14bca9680f709a93bee08d84bb19de29ba536c4bb2a2a29b46798c710f4a436c92c4a6d897629b225ac767096a5bca536ca6714da162c5374e4ba02a487c902824f2196057c80580ed007649648cb8cef2f8a3c8c7e64bd789aa392c26c805917ad26566eb898f132911f60458bc713b108b68d2822d08fa479a77bd39f2f8a2b2c5318ee78b4e2af2763cb5b16c621c62c58b6087d721c41f583df19d53ae63d18eb38ac21f0a74fca6d14de163453c411b823605cc588811b1b6b1e2c871468383ca5bbc08980368237046c0b88b111d3e046e341811b035a145425d9197219645148718e9523ae040cb4e81e902da209cbae910c85b70b6c22146838ece1a0c08d81ad1d664a7478c81cf097636d48cb4eb38d06046c759855f0ac23d2425d81ad232e438c865921f1d2a475c130917b03d13ade6bd8d330b46358a6dacdb5104e4dcc00492592196487c90291d71d6e00f412784e389c64d0a75bd14529e64182759c11b15fa12ec638499fa186486c8dc899f1e413a5607880f323f909a67a48443052e559c1344aef87a65342341c68315de05c474a913d2d3a3a7e3b38f9321b93a760288fa89d2b2bbc17687a302e21f943b38b109a0b1e8c3f2468395de05c425b8473162615c43b3868298fb2bc40ef46838d06534257ec4d50a5e077a577c11b15de2bf2588d69d21c52bf635f8cef07352bbe57e8d05019a014c337811b0abe) (ReplayFast.packedGroup 6 0x1da0f4d06124a6496426286f8839f3f8c8478dc11ee1061e34692ff1b75054e0ea897082770afc1648686804b1e8c3b385610e7e54c403b80250329046e0e5902c800300040838a4a81fb0cac8d240e3a3ce43cc850802323dd003e85c8ffd033a44da000c00f023600042c080d7a8920ce40c84001823615fc00086d704d211dcb4e80850c9e50a43b6816d00e25d2caff811b001e1a842c087a30f6e54c401c86a10a9e065422483b5258a55bcbee40398eda0ec4633400f823615fc36b8269000211dcb4e80850c9e046c01c800f190205b42718cf30956292c3d188490c021b2c3c381868073003c134811b000215fc36b84772d3a05b40b981532e9632042498039069e14544c7822d0b723e32007c2690236000436b800f08ee5a742bf808502da12ac32785810f46212436686cb2f9903261339638801f003c134847700023204b4e80d702e6054c0d68515223e458c84791711fc6439c9b788f9049e01341878813102213a406440d78556035c07880010dae09a423b969d010a193c00781df03c205ccba595ff035a320424986a1061e3f1463b824f271a0b4493984ef01b64e0c24684b881af00041348477001e06b4640851521e6449c7f690a113464802007c26903de0006134811b0ece1e1406b852b0002003c6e1864a818302fc7208f02801f09a423b811b0002003c06b852f15e214ac3c2878b0ac21d9c3b785810f461c9c14b857f095e127c071918315d603047a481dd04b63b548b1908f22e246048c9915b02be0d7c9db40c1839e423c8c69171038603048c440e3852e0c0408d858108ee051c2978af10a5604dc02a81ad0f16158430884af0956103c0718f4903ba025c11f86372f92533401b81f501fa03c48eb8237215e04ec06a85b908da32546b98a1311d904ee8eb80f108860a9c2dc846c81fb449c85091e7214e22f48d240e38a5e2bc426a81c3156e42bc2dc8d328187024c4da400184d21e2c00780d7000207640eb852f15e2158423b80e322c603f46908fd31f8e464c847918d22e23f8c81991810386057c22d80c281c7003c06b800103b2075c2978af109aa070c21d8d330b723fa2000c00f01ae051c2978af10a5606b413487850f161d9c3b7820100023f8c09d9193093607a4a8391888003080400780d70a5e2bc402a81ad04d21e2c2b0876f08ee00040ee80e310ca0a8c130808b1a4a5d8436d82472a5e486c91b91dd06be306a151c865035a07a47c6899e83d31df412340e3840209a43c5800f01ae14bc57881ad1eba0adc2ba9201224e3fb485091e723f6040c2dc803b00a2116c3a4964b06ea4042000c201001e035c2978af100aa06b4134878b0ac211dc28a80e301fa34840458fd3047e1904130959d1d96475c0e181e91fd214fc22d800083d3475c76580e3133e27c48eb885d03d20b9c15141e99f5e00240f493431052332c453845920ae201c80142018926003c06b814715e214ac0d682690f0a1e2c3b3876f040204ee88f9163211e45c47f18eed26de0244081815f049e03b4b1a87270fee1fcc4368819070a04ec0c2831f22a20e5cb03420184d21e2c00780d7028e14bc08d8af10a561e142b0876708ee16043d18727067a475c24981ad1062080445284ee867b1e8ca66833c89df124c8eb883110ca127c11b8fe90a7e3f1422d80510d4908de8eb8abf046e13bc4cf48a7a27e4304b1a9004867b0cf4b0348a5849e3b4a100cd2104025d844ed4831a402449c58b8fec90171184120464b813216043d1974e81af046c32580d704d21e143b38b350b01201e65988288c97046c325857e900b068c7f946db8db6091c8c946db848e3fa2325c11b04d211dc2b0878b001e035c3c287670c96079407e83b114961e8c3dc95312f76065425f890b2c09192e13480d70f0a1d9c04f8e33149517e68d690a08bd316e40f5443baf9231c206bc00f01ae60e408d80d7001e12ac2fc858081af046c2bf811b0ece09a42f4843b001e16043dc8493056e06b43c585151f1a219406b8fc518ee11dc2b08d212ec251fc477804d035a192c7d784b9271614fc22d86a58b7226ba325c25b0ece2514317823a8877046c2bf811b0ece09a42f4800f0f16160421d84ab0bf31e8c0f081df10920f4416b8443273e541221dc493061f30640d68515045b219406480d703d2209c414880d199608b48368dd71f6d08b647c90d7061e3ef210ecb4916662dbc5b3880b1661003e00782aa819321948859193100e450a060c15f0181003e13487850ac21d9c23b800f045a09a43c28561023610ec1a780c904d21b5c23b800f0c9650a49398970801f09a43c2800f043a046a21dc5810f461f0a007c26902361d9c3c2800f0876138c67985f88877026421d45f9823609a43c287670b02298c1e1981107a245fa271ca710b01003e08d876704d21e142f4878b04c2127c12d823f0192124c271800f0876251405384b90f721602007c865183231dc00745e99a0a1602271c11b019202041cd87670b0225143dc84b8873712249d340d7a11e3f8c88f8b1121cd003e7c58cf310ca035c00784e3073508b621d80990bd10326134878501921a8408d84af052e17d20c3ccf314de299c272858b030d032613487850236032410eceb90b01032613484770c5e0324116864109261e143c585610ece14542f4834f043908b63b38f69134e)) (q (ReplayFast.packedGroup 6 0xfea012c55f0ac208740d582b700aa01b439f82fd0ece07d401281de80db06ac10e85610abe0f0c15182f500d90cde17b82f9011501b614682b700da27fc4dc896f1e1227aa15bc2fb05fa022a10ec21d2d4e0adc187c0011ae90bae1f897c8859335a42c58d38856f087400096a71ad2162c9cf8d38843b06ac10e82b705920c3c6b142c98356087415b858d066d0ade6a883c3056e1a6473b857f277235ec1648ba30b320baa164c58f0b162dfa15bcd6f0a8613ec1648e3117521cd42d28de327720ada164c58f09f6150c5de8735291e249c458850d0b160b2219bc5a716c50cce2c6830f8b362d82175d2931bb90a8e0d5854305450b262088b7f13624ee45d7873916e10876164821d2b0d0b9e4668932843b08741e882c9043a06ac17382eb061e32546998d1f1af2212c39a898d17d90c3e0d5821d05920b9c175945110960c3c39a858d1a3a324c4c68bea861f16346b642eba7725142173c4c10592165c75b42c99aa206acb3882e71cee0b242bf42e79c5259c410e81ab0a861a741e68d3f0d8a4d4c9dc92c720d226c46508d6f188634ac6c68d85060613ec3af884685934ee469f42c583ca0ec40ef42c38d321bba160cefb0ce24a4a15fc4bf0ddd0ade6d586950f5a249c458850d082210744d88e2a848f0e1c045421d8356087415b82bf1cee15fc6b193b9048d0afe0d5821d1cee15fc9dc8c6e843b0adc0d583c307aa251c10e8d4f19b2351c3998661191d08760d583d5128e0f0c2c0821d1af22afc6b18cdf1ae21cd40c0869111d6265c75b801f1252347c362847911c21bb210ec21d056f06ac2a182a31cee35ec6b7857f27725b32151c3c307aa36644a38d8511d6249c4588d511b321cd46bd8acb0b0235bc27d89970b1614346958d3f08223c02123c5a31a6508b602a81de843b0f0c2c68d6d19ba1cd43308c9284230004acd41ef9a9633946b48ac5198e30f20e7c7350cc106ae000959b0002364a046c307060a309a01cc50f0e0a1f52000c6d7000200e42e9828d011a06ac63c84110dae52cc5128dfc811b000401c81cf051a02320e7cc7908220dda046cf7d18f2104438a85d10ba61c3436b855f0ac207d499a8d15144a366a01cc039273e00e40f787a300021b5c0e7821d04220a441e9957129a2023210ec00103de1cfc0e782930f75073e01c81ef0f46000436b81cf042255c42bf41cf8ece07bc2af85610f6e00040fa803909aa1e8c3dc81cf07a20f4c225852f078608b40c88cf3043908b6000876703de1e8c2b0855f0f6e07d401c87b9039e0f441fb8b06840323bc87341cf8afe12241608bca82a72014855413f981a1eea01cc1ef000200e414883d329a212dc046c42d05cd00e600086d7007208449e2803903de1b5c00083d327d6534414682910f721edc046813f25ee5ec412392492326430c90d91b924b6176c7f4832b151904fe23b969d03565a6c0b6876d05d617d2046c0390dae000410882f103de0f4c9f594d1051a0f4414895ff0f721edc3d18493011a4bdc10081cf032204fc0a993a7058104fe7bd82c3056e4a0c09f42018eda128410084e50b72423c8b8915123320cac62741cf835a1b5c00081ef0f6e1ee401c95ff051a023410883d327d653441e882910f460a8c116830f05960b1416097bb094e07840e784a0854707bc3db800105221ee43d182c702760b0c1648fe5094e077c15f82a3039f14bc0e74211a96254ec2b8408d84ca11dc0d5969b05fe17d42538886807307bc3db87a300021d9c01c934b0522098c0468923051a435420384bf0afd02362bf80010ac2157c0f787b70ece07d401c934b0522098c3d1808d0cd20ccc1e7819104210cce0f780010ac21d9c01c93e5269502363db876726961ee43d18385079e0cdc86a808d0666140425c8f0b03bd0e162b0838a807315fc0f7981100710cf67538d7a861f401c8c990c3243625848dc4269978233d201cc0010abe07bc01c9429278a0a4449184bf25be15843db876703ea0f4417283c3038609a201cc03903de1e8c00087b70ece15842af81f5045a054a15fcf8d18e108b60f281e32dde14ac6d88c88807307bc3db80010ac2157c3b381f50f721e8c36b822d00724cd415f813b094e0a34a2242bf851a1b542fa82852f7908b600085610abe07bc3db876703ea1e8ca2482b7042333cc4b84039807214ac2978727045a0ebc1fb40398072077a100d25b200e464c86181a3148107d602990ba83df08040fa8211000207bc15f829114a2582cb4586d31f661224834858705cf3aa467797c515a50afe2c08cef18423e4c5379573051108060fa8211000207bc14882010b0219ba108c00103de07d49cf94e903ea07bc2608515057e13542c0852f20c244348a28ef3232d07be0fa80010dae084458396ef01f2035417f94b12a76098c1328571050a03e43b382e703de1e3c0eb87110781084600086d704221f64132826303ea0354a9d94b103ba15c4173c76701f2014c0f7878f0f4e384c430421180020a440fa84d50a5e2bf428a85812c1606b410842bf87624afc49183f8856f14c4ac742ab8c162a42151c1df0a5e070c69941f580020a442c09259201607d48484269991a34dc66b82b317c908de34686f4839f36742dc81ce845b0b24161860e8403161c8309197247a402c0de8a6503eb5f140b88cbc83df157c3b38561188e) (q (ReplayFast.packedGroup 6 0x27c4a3042e794da0f2434686f50b3e2faa171c0d504e60b8c26a82252ee501ee1e482e71ade34ac27e8181101201ec37d83a685cf0f242cf8d691a3a0b9c97d43a9879213f40c0807b07510df64928aaf2d4e25bc46b83d726661d34a1495492d4e1b0c4398cdb07922fa46488d59155a0f246978be906fa129468d487391ae0f5ca1495492d4e1b0c46c8a4b0b3a0f245f28c8d1a6e21cc556caad0565236666e83c91a622fac64988d91acd2baebf788e691b308a446c880e86fb1e6c64e8d270d2a0df2439c3c917ca323469d8d1704de0c1c395887295a733742cf8cda955f1c0c37e8d6f0e071c0c550c59f0b4634ba381d6971a611c061ee8c928dfb2a846b045798e021bf438185ef0af12a862ce8d3e9523168c6a94a578f420c1439e94fc824f32440938d5c93db0c144f644a58e560f242524925924a295c6af496f84163652492c92512de336caa494291ab60f243468d531ab234bc5f48c910302120c1838b1892df25bc5254a81883e33824d2d79d1acd25be4928a8105862a044d28aa1134a0c1c3b083c912de08645578a9092df36242e6896f1a99268610c89a086fb34ec5fa8d8904de0f641be880e95430f246468c9915423272557cd491a9a2a86395979d2b7e2d2a548cd371a7634b4500c547194926961e487690f9a2bb41eb88212fb226866a68a0117cd20863e683d70ed22bb4364868d193a26945e489a10ea61cac13794911696308c41081f90c22187c15c8c96951b34e42ce8d68950351cc1eb8a810b3a324cbec8d42950334b4bec8c8c940b0c145024a6f883e30aa536c59f1ad1299e2cf8d30945f326c6a583dd2fb124965178d611abe249470585a31ba124964928d010b4633c2492c9250b4637a465c83dd1cfd24961e48cab1b920f743ad8181124926ee49089bb1921299660e8dec945f28bc69f859d1add297e2cf8d6c94af34f42ce8d6c9497335c2ce8cdc945f167c2d48d30924b1a3435792fb283e24cc37d8924942708846674a098e6a1cdc61948738d2a21ca500c68d0e5654224ffc9330fba2f6a4f8c921118e249c3cd84fd2e8d27b6091981293c318949bf92a913c127ae9a692951b691b7e18186de8a2f5a9c312435daed60d7428b49e59cca160a4f0cd551ac6167469949db8d965be24d8c7190f21268e2e68a06933f48bc28e90fe932f203c64a48d9a6ce23622f7c7a10bdd263e27e970892f74d5ca3a43a18eb223ac494892726ae235430a897b07411d0e3a1892092f7146c3ba496f8f361cd427c945f2905258639a87331be506767e2819c894b12949f849478d8e110a176c2ed0ddd251606a80a70d0525060d489ec927f3814771491ba9a20f5441a490b93163b62480c6c705ea5b52477d0b522f2065c89948eda73a458a470c7192aed08c6118956c919b0bec500422d85f60adc683822c917b1cfc3d180d5265a421c3b28f9c914f03eca8f8c1f056d229648081de90cb585c228419da1023f640ce911290bb0fdcbee4851813238ca427c5f922c5192e3259230908f5e6447a483197de078a412c0e713c1206633886790dd1136633b868109b120460fc8353100f1c643c7402384a6008a402ca6d23dd1fde1f38c948fe7071c88b81d3219d1f66616818318bd1f5635388be8f77023c42747879c963c348444245848a093c8e2447188e24e34690477d98f21044770432ba2da422c195914e8eef36e46bf8bb31b1d1d7e1278251241d15363af854d0a8a31923afcc550a9631621cac8b505360d141ca44c98ebe2dcc264475f96e6465231ec63d0c76022a36dc75f0db65a4a3afc6c509b25a4c3188f9c87d70fac05f8b6e8e0b3ba4ab544c98b6a464a0e3c1c7039a437a0e4d11f206607248c044b7896e132237cc361145d1bb613a8f491a42084c101410f8132043a36dc47109a91b5628d845d0aa91a9630f8a088cdf4dd4a7946698e665e5a10bc6a3042d10be218842f011240d2330d197034e402a325d197034a432a2edc5db0c95193e0418f1e8c97326c6898bb68c8337bc66082191c35105e5c08417172918de39687768c17164c6f8453f8a7e35042a68d5c8bb733941f18b688aeb35744288d408a7f152c2a28d4c8a1f35e455f84ef879630e21d1c3a3120d091e1c4824689c72f64ac48bf689af50d46ab44b78b2e164c697439d842a0e72224c1892e06085440a443b8d3a4c92216c6710cf21bba151c6c505464ee2203c4071b1d0b0e1618d8e881f330cabe8d0c880f2abc74d8aa0876b363c64d837918790e1659e897b16910dde5528ac7024e2a4a187c5eb19ba324c0938d6a85f3403c157909c85db1b0410e891a85872a046a542bf88b61184921421d88ee1bc2108cc8d06f230c20e2c7310e5e316a03bc69b057d00963b380250e42300c0e2802505da07142af8025162619d433e866d0e1a15843b3857f042201dc1614211804a19d44918211015101deaea8076838b00942c08f90804b00944f2821d0abe158415b81c4854759dc26b41ef80a6016426a41c5861e009601283d119f501b636197c0804b0094b53806c83570604412406d99f600043b3873f07860f4c0f74025804a08740d5806d0e7e064475c81c50e7e3ae42b087670abe07d41518cf305f10a8e0fa8b6113ba0a8a17cca63030237620e2c5610ece157c0fa89b900ee0be41fd81c516910a8e03b81c505f2) (ReplayFast.packedGroup 6 0x2364171879b094a320c70b8e3f0e6e518427e88b6894b22cc6b042e38f56364c37e83ed2dfe12947118e0f12521d74356935705c51c0615480210d961d94bba86830e01111e22380368e031c0434e95ce8e030aa437e8c431ac213f4a3089270d961e6c5fd87008dfb310c5fc8d931452248432486fc9043144c2cf8c348a2751842cf88208743149cb6c8a091aa6144c4688d671ad617441d08d6491a31b1498c48c999761abcb7f84a512524d5c1718d66917b167c6ad48b7924e3344b9d4809901224cc3ee8a29186922ce65084fd0d1a1d846c689a3188521ee36585d32632144e289887b1b422f3a43dcbeb1ad62e74a5a487399364c9c5f9468391e20fb406a88db04661a0c0f14821924219246488809a64e2fa2380cca10ec21c023d5c3cb18851c06621895f1b091bf66d08d6e8d07062c341844714190aa60108aaf07e250bc557954905522abc01083f10f9a286446b8d6d1abe36543cf84fd18822fdc6c88d8b193e1cc41dec61904450aa65579549155e00841f887cd14321bf446b82a90e020ef42ce8d3a85530aa46ad47018b3a34e2154cd5d1a5e1cacc17892911be1a345f48d59143e0aa478d43bd8b3a1a3439587ab12524d5c5f28d37077a323237ecd5307e21f3450c8d31129a235c1e18d691ad61cac5a5892926ae269237ac72b305d1b6e1e58c348d9b0bd436395108af32a8437e4527879630da289c9330fba528c68e44a59b76528c6d3449180565baa16fc759283d023636682de804300841d3808d024e1b3ca148ce30fa20f5caa492a93022336c66e879f09fa339c6438bd919b230ac397837906065c42093c08d19d6023466d84a5011b27841d38021011a4aa40938574875332e46f482191c19049e36787cb0e12503c3e883d72552604453a840f0b9e21ec467898f0752049a207cc930dea350a046c40f1ac2103c4f08021074e124404698110f42310c18281230a2634ac2bd96730a4e365a289c4fd03025d442bc8761194112466a8840f8922278401083a7011a103cc0885130e9e1dc461a451389f606046ae8c350e7e59cc1e28cc71a361d342bc975089231b6c6a0440f8b3e02366b7808d1072604417a85131aa502366b498110119047e08f8bf4811b354c6a1808d09f2103a046cd6f0eb21abcb39873f020e52741e1808d0a260354c20849103be578c1c080b9010601fc45e45138eb2144a046c177011a1c044c947c7aac2547c2204707a0b6171237dc5c12f8a575c1444513986e1f1c5f5440f9ad655f43a9840f184e0f1418287310e021c1a1d3c3a70a263372320ccf90b3a340a289ccd70b3a336a1d3c02113c20e9caa486f70c82144c37d818109f65de4468935b10120b0c34c933311ae1c243a683d70f7a15e41e181ab28ae09bcc088bbe90135de4468935b03025a9ca3993c707ae19ac2f083c30356515c1378bd28df735a4b5386f51925190637b8d2d0c825a9c69c46f7802e171237ac2191ad5190664682191a7518d610c8cac874f00844f09811074d17be2d1830e8a27144c6a04579878a0c1439e85ee8a4f151cc098e8529a23e02289c59d1a85120e1e284fb0c690e9e1d385130c8231746db852718861e841e28d6f0302120c2bc89ed1b2d144e39f96731456144c6ea8def1c1e31a4ba486348a273544621873f145653942898d6f0c6b1cf418281810dee5de2289cddd18a6367c0c08cc7060a1cf437a898e874f144c54883a71249144e1d386351b7a31246e985131b910e9eb39873f074e350461a8d531a361cf41e28305030213ecba886f7998e1bd63a685ee874f16a41d346db8b3e350a31acd3b0b3e0d92293cdd51bba379c62987530ee1144e3a78770874f299c697437d8dee15e2010c3a706fa4aa40104199a2f23fe40cc9132888352a44a08650886b07e44394021804225ba1d3c02104490ae636584410c6a5e12112cd9900f7297c6af4023a5465252010c9e106fa01ec3d286cf00424ccca1487150046106a06cc04710c5008e6da84892cfe4ee494a8da908690086954802100465bfc37a8ce519b6339c66c86fb305e20fc67189270c22187c458973719c2289ca97976880470084954802300424aa437a8ce519b6321c37d8ce719aa3364c178ce31bc22a2c4938ce10c22216c15c982703f230aa011c3f315da1f343a68ce319ca339c66a82250e562baa010d2a90aea008436793cb08665bfc95483a7079206b416189a1191e324c5e484f900450086aa483c92552008495483a707920b0c4d082c3191e20842a380d88753144c68c43a79a9a2fd464e83d92fb1049e693898f1ad500866ae8c9117d2008468d407b80f633ac03d8808804709bc2a383a703021d4c1e483a9296a232449388b7122622c429396f72512008cb9a407b95a60df44f0807b024e23644928a6511662f3410c8c10824f1b6c09389258b3e0c3a36dc0d519a607bc8e386db14160cda46cc1ef238e348a459c92f1a8101ee03d8ceb00f620261be88091ac121ce1238790901322e4650880917f25bfc69594a31242231c6a897511add20261ec97d91aa10b9e0b5957680f701ec6728a2f1ab501ee1be8ad300f60f244dd868d2b1901ee3ac82e70b3e5bfc380807a8df7336c6738a0119b11bd639a872b19fd17ee388830111665112252c59f19b9089635686192ee217ec112843315c10e9e3958753060a)))) (q (q (ReplayFast.packedGroup 6 0x110a46cc041007e46c2468c3bd2e0d1fde3fb8bec91931e9c0ef81e10a7221ec30384cf2c2d22f63b38142916f03c423648b384ae17ac2c686339aee54a461c4491871a202406cc0d92e0a1242313c627034a5c5a248c63322c904ce09984910269056e725815a910f20b40f8487b8a020c6c08e475d806e2ca470f44458a7201645a740d3888a034c26782750eb921de384870f0a7521ce074885f898e53ca411ca5b2cc920865e494fb17e91eae13987ab053d0eb63a783ac9013202412b432b86562bec5d5454f8a9e38ca1c5c14507150cae236832b1e511266296849880070134413882b101a000c3cc48098422168c2f54787828e58fc2958db12ea5056e786878702b64192301c1472ea511c62388603123d1eaea4292e305b1057e5e28e5302bd1dee11e823b005a020406d475d96522e9c88280368e6f00d4018844f010e04c2383d273110e036a380ca15006d1bf666b8d3b2afa3232379c5eb0eee4c1c6c48d7d2936361a0afc15f22d51b867228a5282bf057c0b190888a4f119c27893650a4d080e1478f1d04051b7e04c8195004e556c5a781470329183e5e88c070606183a36dc5610abe022a35ccc6f1d6d1a0e8b9912f032e42b231fcc93191a168c650463988866062319c9df210118a60b2936a8c4f41cc0cd90808c1f048c41189e889af041c26b4579824605822aacce706f2321a15dcbe7191e35346a482bb1a9508461088d3a8a7f44a4851819722c9050e09a813329a2050a293c4670aa90686014876b0b02068494888350d7e0f5478c83f103c50686014876b03c2077c1f88f1907aa0682289c1230eee432226bc2770d4e3f848148686877b0a1cab5436f8e1249a218ec31d00410d3604089ee855305cc2b44265884e4ee2014c02904ca135c1d3881f06dd0996154802904ca357426b83a714320d32132c2a91aa61e7c6ad8c3500521cc426b83a704ca0dbc1f89429278632446ac83bd17d1135e01482a909ad11063a8877085530aa42c8844089fb335c69d8d2d04323232220c0290552162469842a984fa008415483f106710aa62208c3500520aa42c880291862110622080290552135e697858b1aa5123e3a9891727fa1dea220c029055216440148d3d00520aa4a30892711622624696436f80522aba1a6c5791aa500a60148447069a395c61a434d805211041a68d5d18ea32441b7807b19b50dbe1bc83c5101e0f6450e88770dbe35621a6c02908820d34247836f2c2508961128bea86df00a439884470a961d4c220838d07ae1294181837913ce244c488885f06de3d0479e8521120912962c48c92891f111c64e844919ce0f14247880f2a922fd2247c877116226246a6444987e2572438c97b8869b0d3461a8029088e395c1a6c441089215d422484410052111c81c83d5071a16cc2b3853f12de482ca30834d02c1112603d8028888f01ec0104441a55200a21d0c3a11ac1109e60f86c504ee4c6443e877d052260721a6d41b1311031615780c485c740e461583c9188100a601482e3069a0e862c68d52869b00a42c982e286631d0431f842681fb03f48f342e380520b7e6f88d6084fb00a4557426589fa13ec6a04161986635341bc8c8e8053058401080291ebe52f437981db19a500a64f081610052008206ccfef2d5a4592014c02904ca1b1434c86e9020e0ce4a6692c703b60362132c02907a209dcae894cd1cc24a643a387070c8e1ddca8f8c7a844b095c61b8d69192635ac15d8d6680531e9c2e986cb2ba200a434c883903de1ba438382650c6609dc045967f0b8a05c4b8383d1088100a6ae886cb0ba61e9c1e882770d4e5294a668e6125321a1c384818903165c0c0148359091e00dcaf9860f04265b5a0b0c0210552011c03dc3f12c25011e023807b008e3662096c5cd0d7218e2023c047025a278401085c52e2a0f34b0589911422086cb1c412d8042011c154812d02c20aa41128020825b011c1548021025a05860f78160825b008465b8021079a1ca4b8a812d1942364c5fc8d851b1a1ccc46e820513e50586b8a887d02c108ce97d8872844b50bc39483d707da04b465d89bf044a4be4499859f0fba135a096d42f07da174c0964225ae2a50bc1f683d70e52324c4ee8beb1ad23594ae9887d126e04b49ab96b51acd058636287a704ee0f34b8a869d26321122096c6cb0eca5dd4a179715263206240c581db025a183cb608446825b0f3413b952f19a63be2023c047044901be2c286fa808f011c1548021025a01bc0b096d91041058601082a900de167c36d82a9004201bc2cf8c3500420aa40379461124e235442d892911be1cdc2cf838d1042356c6488d5d13aa275c06a884b0d1a1abc181984513ce0de4c13904905ca1b8419886290c4e0584074834c80df149c03782330741095e61b8c9306f235aa119d6d910f501be61b8d531ad21d6439b852714525f9449083d70c9236845f5827d11e2212c46d86d300de4cb45478233119104b62f5804793c20aa446c82e305be22f428989e1055200843d384a5025a09f41f680d51096236c369806f04ae499c9f08fb305e626ac8e384d527ca011c3ca45138552008428984a51179144e36587652eea1a0a252c59f0a26202461242df9ad2278415482e3186e149c39b8a29124219246a986af0d1a0b7c1eb8da117d603548e3883085c7278401082a90e02) (q (ReplayFast.packedGroup 6 0xf5417582c505220a14149828d01f2038c1c097c51d9603442f58c1704ae2024c0585a3099e52c4a9d82ff20de3e2481f823f0b0a24ec6648f6d04110626014829f124a04cc116801504ca1e9c17580771342192c14780fb04ee034414a88d110121b4c9778073058206240c58e09142a0c6401b820328750b06ab4887b077e1c643ae4265805204cc00a8515035a0b8c60c807713420a3c07d8264853f04cc00a8029053e0f5448f82eb052222cc071429f8266054a132c64b134223bc8bc90ff216a46bc704804d11f2092c91692271026084e0799650826700a44d18029002a084c26d83d5058a0a4414f813304ca0fb4c05429faac20a22132c05329a2050c09985390e2a1db416588f10e6e2792109c029117a084a116c265002a08b414f818b05820b1417a82fd01b6109c20d42c184ca170c116802904ca00544d189252b4e1614160842709210b06132829f005200544d189250b8a15649b095a7114e0ac64048076853f00a41168265002a268c49295a711ba1afc0ce82c10b0908b600a8265045a00a49b085c50ab20bf4466422d87aa00a44d181df065623d446d858526c236d421f822c84cb00a413288bd123e054a132c29f0052569c00a807705620f5414897c5101209942c142b18052569c36b8515035a268407d82b105c609dc14a828f11ba5c0c160c42710110ac64d0864b216a45e447790ff11f2547c70488130926489c4c9922d1152118407984f6853f00a400a821309b60f5416282f5026753440a185390e2a384c0994213a9a2084c11ec4c90a1d084e8bc89bf2421054e2c0864a80ef0be40718291242101be6ca8c4106f2327a00ac02900ee39a4109823d182e00a403b89a300de00540eb8153109e4bd40718347104233f4158903303463e820a9c5c3052e075c1ea82eb0bd60eb460b96ef031217143c38061160e16143a581c3101212bcbb78d3b1a7234f461890ab2356184434685ae802b084c01483d505d601bc03b89a304ee0054be280e310120ed42e285850d520a7c9398fc30bcd038e0a99170802b00a403b821307aa0b14175823d182e01bcb77887d076606240c584db134609dc14b82990b86587407b8c1900525bbc2d981ad1c1255ac9b085c50ab23d2411f80e30582134450a927310c200dcaed86ed0eee48fc91090cd237a4664887857900290b06404844322e24ed4153846c80df00a403b8213047a305cb77806f05821bec1098029047a305c03780772dde0b0449785848583170c0a285c50de21e1c2c2874b016e18f2037c21307aa01dc16282c1125e01ba11ec02900ee39a4014807704260f544d1823d070212ec4ee831b828e015417585c500c2202426a858503ba025c2578a4d0e0108f601480770426136c1ea89a304ee16cc1628c1910f607841d7823d135a0e0425d82970532219407b80972c3a181c24f88c9099e13049399361215e58bc249855910c23d2407a904d047e191c3328f6f0aae13cc0269106847b00a4175869d13ae4a4c404819c842700a403b8e6900ee16cc0d686cd0c9626842c284af042642d48bc921123d6489c91683350af211844c389ae842700a42e082eb00ee1b344d0864b047a17142c284af096615649b08189031609dc05b829d05f220240f78a150116084c01b42f9a2e20694855423d8052170417580770d9a26842f581ad2f0e55a44d688ef0c4e09dca678821049e0efc38c87250636300c12b88090b465fc411e875d03ba257c0d282f88ebb077c04b875c8d9b268c01445c1805201dc2e0956105c616cc28a81ad0d9a45e490891eb216a058c07881f1049e00f42f7882d0b8a48b40eb899d272a48a2366c02900ee1704ab082e30b6614540d681d9183217be8bc91eb21fe2cb485a45c185c601dc477853da9a21712195c91b0b810b06b0e86cd2772110a0afc5ef0df901de0148077117a1dbc0d689d5004a247c0af81a1182e075c2c09061240a5f14676921f247a0ac41278297065506862c084ba80ef00a40d681a100ee5ebca14939f2f920bac0ec81db182e0b8c87f904b242247ac4128211239e132c29e922880ef068403b802905820f5460b85eb0d72212c45991712426566c000921d0b6e1fda160c2c12422264431942c18a1e0b044a3d1710b72486a160c50f058217aa0d0c029128e4e7c0d04947916600a428a81ad22e244b40cb90ab2522534490d90fb0992146490e42c18b1a095a03bc9d50d3a0f5401484db2b4e01dc60b96ef10fa558435c82c1128e09942c197c4928f1b144a3919d2e0d251eb0e93b9128e1bba03bc9d50d3a00a41ea95a700ee1bbc362880913bb4e6c8b8407780524a440f082c513ae0a240a1876d00ee160a4ebce432c3927562c0864b2ac236b24dfd22f0b6e18ca0d5c3c504de06aa4ddc5810d7d0346a598e0101a126968bb819f223d26864d0865093474d8409a49a1a3da3f8c0d4908e9327343c0d2898e932345e44c7c5b9245926260d190c68f57066c83e4347868e1eaa4afd033018a456a4a0c5812f8924bea8886c100ed24962ad9398923f00949cc4077922e01da1b2c5970b1a0d9248bc6731e8503f63628cd30ddd038e07180fd214124462e08ced094101de378869d00ee58f414f40d380a614e429d97cf0e3a1c84069490583be14e47098f6491a303ec46848dda4fe07840ef88db2c3a109c1fb48db85ea) (ReplayFast.packedGroup 6 0x1c34031801504fe0094601855f03520aec1a982470dfe579407b8bd7055509fe0d080a993f60b6c4f08675278e12da031cc790822082451081a105b61dbc02087150e4219fc33685d30baa02a40128c030abe15840d482bb0dfe018c2a0844f1a2a395407b8f49054e0bc411f92cb2c1a0b2c12f827f1ca221542e492e08153068416d8675278e0c6c054420983420b6c3c58477058205c42b481a105b619b41048025056a160417c42c183421e2c33a87230ba219b42e9830f034219d49e380a905b60b040d4802506350b060d08675278e02a423b878b05b61c5439087230e1a0c6c0128c030ac20aec1a98e4f01323a04160431b93f6266a18cc2611b450c3e00a89d906aa368c30b86ee83431c5438687910342255c38a870d0f220c3c032c2db00c90c3e0d08a4505f337dc77141a185b631e438a872105f20c3c0d08f830dfe14ec7438ee31d46142c2db851d1bd50c3e18782db18f2104433e866d097215fa187c2f905b61c5439086ff14ba14ec4f042f985b6019449f42db8e2a19d42e287cb0152156c4fd8702803320cc44280188597013c0268e92858319d433f866d0dde37e448e42bb9216262c756819f1ce50ad638a870d2c160ac64ab8790854746040d38ffc853f03ec1de809a85271f4c772428580ea01cc5dc427f84fe3b5c0ac8e9084ff055c0b18e9684f71b1c13d4235aa5e419c11a40d38d86034a132c17b02f23372122cb6b18122d72118cc8d09ca326a116c1f911c108961f580e083931c7c08c981a837b091476941b3839206f40d99026840f0f9c59e41f396662dac1bc8b3c83c717442e986470eee3e520d4c4151c9a3b640d48e728357198491841a191123b8a0ccc18116c1056e34e86c318d65c1a0a9c8ef134a1eac84741478a8a32fa070d1812172065c89b40d38de2555437740b58002005a055d34d09124a54151407780ee0662014c74f2b421de200ac015015600a405a855b071902d60148015015602d41c680250f1230ba05ac0ab0052051c2ad88bd004a192c01481470156156c2c040ab8b8a00a400a80b504c60e2c29c8877015606ac3d181470ece1e3429d86a70e4213fc2f094f501a6076c2a740d3a4fe2412055c029002a02d4131838b0a7221dc0558515114a4aec0ad80d30f460e343b7876714b21e3429d872102a60a4c16282072f7615fc300849309923d643cb84c120de149c80489892329034e00a80b504c6229495d80290716079405580d2816b17140148147117a1d9c05580b512821cfc0a980e1013e38ca070c029028e1d9c05580e0816b00a40a388bd0ece02ac00a81a103561e8c39f878d04ce0e2c29d81e50e4214040a983b1040e0654353857f016a5eec6e684be8357051c01488bd015625020d0c029117a1d9c0558015114a099c3c6873f1375034e60b89a08157005401480d3071a0d34a8f86a90342171405541a18ece02640eb81db10ee14e429d84450f1a1c7439084ff2ab609fcaee94f5099e0a4496482da815700a40698015071a0d340d0876702ee02ac1b981e319da143c36f81ab182e0a4416281450dc20b6415a860f178506ae0698015005206ac32581e3871a16040d0c7670e7e2144a4e40d38b8a005401481ab034212ec1c6961d0d52025c3b38e45069a12ac2c0873f0e0e1e3406981450c550686014801503560e343b388a504ce1e3439f81a0835728c400a415397363d2a0a3c38d0029050e36383370ddd04ce1d685ea81c7189c29f40e18052050c1c040158052005409986a701c20ce4be481070f465d040a980e30356051cba9981b25ea1b4c06041ab8266005407193db01c25d0401483392f920794c05961d0313030497a40e3802a038419c81332e82054c266802904065f24071860303ca03dcb0e84432602503c13982910db2218443b846f17be08c422740e39012038a0a9c1e3070212ec2bd961c826700a407097c9002a1a9c104974102660ce40c484cd2ab6054c06089453081054e4599212826722cc4ee40e1802a1a9c0148515035a054c2d98203035639841e894cd0316529413b83ed253204cc3a387c71df207640ed88610c0a2ec4070952f183207cc2f78c6103e20be40d2882d048a403c41b90be84071d9c2ad948a83570f5c01481ab273e0fdc00a88c300524e7c2f5830f14ea0b0c1d692fb126649d42e789b9190e339c66c84dd06065ce41cc41ab87ae00a40af97af2852569c3b5814314ea08941018a750422058441081ab0aa9057e0af85ea82a70f5c00a81070d4e1e8c014820902a60bac1e894cd294a09dc94c87c103b21c3c430857f08661ae4937967f0de508263b3873f0bc200943c84189894217ac2cb86fc82a7005408387a30052054c0c4939f07ee55c4250857f19dd0626014801502a61ae43b597af2852569c0a18a75044a0624101d0ab02460aea0c4c6330b1608420a9c7670e7e1e440128b9b0f7d04ceab089a080ef01dc761911e80ef066c0d38fd0802b00a40a98e69002a080c148802903120bac0a98133252201dc1c08c1703ae202458385c4840704cc0c4802905d6054c9488015040607640eb85c5160e0ac2101c01502664a444d081890c9601dc014831b02a506260148133028e4a441ea82e311de5d4c328415382664a4400a8153052225020a9c1332522054a099c22d002a00a40998c19053e16cc492818909b6))) (q (ReplayFast.packedGroup 6 0xfe42ad94550cdb19b45b7427f8d1a1abca65827e86330fe4a2a87a90bb60c64336c19103650d361a6866c884f1b147cf41c78b4e109a0d9c1b3038d1ade2e285650f52348c2ad96a7077a0ed453e467b8d6e568a273c1f92d8512b61cc8d88890f1a742734417895a19ec20b859d090d199e5ec8bc904322fd2256c5a10b4a12b200fc1830e6a0c141e387ad003e248433394808c27184c11146ed8ece2ca428f46e3a5320d04bd640a381461392370c3cf12991b7ea148ac284bb0f4412e4577aa4a284212ed6bd0d4e09dca669703147a020412e85768db305ec6d9418182f606045a646ad95761ab42d586cd952e2b6455446ad961a1694573468795922a4c5618ac51d1a2b1a33fc76306f519f62ce8b5e8cf72dec2ce8b948ceb2d9c59e8229166119ce9fb81d08cdb2c1457c8aa32ef62aca19ac74306690806100943d1341080610081d325e90a7e2cf8ada803b007414f41c9803a0722055c01d0155056e00e815a845b00741164499803a1262315c01d11a10b9e00e82e68c4f00743ea4617803a1c1219fc01d067d0e7600e839c8c1f00746d4443b803a10ea09dc01d0275181e00e8848895300742544603803a5eea300c01d1cc917be00e981a8bcf00746624497803a125a2f2c01d1079178600e8b548bbf00744d345dd803a25da2ebc01d0fc9026e00e809a8bab00743e145d3803a5d3a2e8c01d1029173e00e9318814b007405245c9803a55c22e0c01d1ec90d2600e83488b5f0074b3f451f803a147a2cbc01d2a6115e600e96028ad30074afa405f803a017a2abc01d2ae9153e00e95728a8b0074ab34541803a551229fc01d2b01143e00e95828a170074ab544f7803a22fa279c01d1261044600e811089cf007496344e5803a1a1a26ec01d0e4d136e3469478886b1d9c21a44cf8792339a25dc5a3156d12e65f18a92896f167c54c440f881e3372259c4e7174112b66e78cab1b7a239467844a78b462d6a250c7291a69127e1e48cdc892b1a6cae744918e561cd4703446d8b4e2da2227c3db2fb11116339867b0dd110fe5a0859f16850ece0d683b3086735bc213c5a11ac1106e71285a11c2d10561f495d284cb09940ccc1991691101e5638aa52afa2a4a1e5c5a70bd50ece1d98e46877b1c0cb3742ab85562ef21aec72b305e249c46a879b0d5a18641ae8a1e876b16cc0238a1900410ece2d385ad1aa50ebe2e6861914090eb610c8a92861f2cec5c58b47177a0c3c1e5812306061a34666438b8e665e5c549434d9b76248432492fb2ba639ea1a3c73515710ce67da81cf96ba2d240e78b3c866b60bc39a8b5c85b729a453b8a7914c21cd416d97968657054c1488380838f071c3f981bb21a10c6e00e878106910c665c98c9b176a2e1cbec8b56861f2cec5dd8379168d06ce0e087f2823706cc187811b222d0c3e0da81bf20490be656382f195722a4c10c8aa485bb3ed45358a6914ee29cc3ac87352fc90b6e53183e915250b2e7388ab285831c444d842bb96da0f2c59942ab96fa16a45cb428587c22a9213fccbb25f108261fe97c280cb055c03241e3894e12b203ac15700e9071e0da81c680af157c02b41c58e5607120dcc04110a506de0258ede82970f1466341318e761792083c16512e5034633886e8815315ec44e40758372177a038c3db0dc5018e3a28fb880af21dc52c402795ae107458e401d9f22009c031801d050a016402b80550e2a1c842e885d31806448c5f08a43146a28e451d86151dea38da031c0270e421c54601807100ea00742b685c4804f041c0138580803300643f34027803a31e433a85d10cda174c2e280270efa04c471e86e91f2a3df472e89c70936018a013c6750b8a19f4391814b01a2582ca6881b7051e03ec1a8982b0ab2304c01380a8836f19fc39183bf0cda1c5433a87cb003a17442e986ef0c8e31fc013840681a31714336814b0cea00743918131051e38f41ab86e901a217140a58131051e1c8c1ab801d2395052e14881318cea19b4377801d03c502a633a87150f9629f2031c14b1b5d009e7758f5303363b3200ec0a904120aac391802706a20a3c00e805304fd009e00e8071004e04c41048dbf0556007405480631291007610487150e1a0aac3c781b708ee0b7405482bb003a3e4215dc72306a60d440b88e10803b082415582dd015219b40318c79082219f46df82bb2baa007475842bb8582082438a870d05561e3c0db847705ba159415b42ab836e0aac2ee878b00c631e420885d105750aae7c8820901521c8c1658357051e19b463c84110cfa12e4054870d0cda1ef42c381b7041202a439182cb06ae0a3c38681730e2a158c15542cb841206dc0b993e4841302a40db8723059608241a887150cea174433685d30e1a1bbc18c878e84130b2c104877d036e018c2e985d702e61e2c71a838718fe579405b8b2317be372a165c0a905961c5433f866d0e1a1e3c740829c859712540db878b18fe38d40318c79082217445128b1a85831c3433680a90f7a161a15dca25158102a60db8025015206da012c55b00490ad600b8ac4855707d413fcc791dd63df47368e5d08c2126c451420980c631e42e893f4836f29742e28063157d06a63fc8a6283432af453185a5156d01960db81f080c7068416d806304fe0094b05806505f1018e10481a105b61c5433a87210e461c6c2e985d70baa) (q (ReplayFast.packedGroup 6 0x124cb0891f68123458c00690f302da01e4b0f912680f305740cb80c2801b48042e28091208601e48b18f2d2c1605c489384c71de6145429191fb1ed2175c237800d006657da048c07922c603cc0c692050b663cb4048854f2c3a03dc2e294d1095e582c0b8971523ee449c04a80211f76259411f80af97be47ea04ad205012201e4b0e84af23ee01042e294d103f23cb47b4811101fe05c407b916302ae063428a85590a5a04f4b0491fb102608fc4ce409180f23fb4048809511d9024603c916301e6055c0c685b303d620a466580912c4e02bc8fb84932c5647ec2e289650167582c89340918122449c04ad60b0b8901e68b180f302ae06342d98f2b1e4e428408080791fda17e40f58f17104e20a44068ccb10064f0473a812509f21d84181873d0fde22b42e285430166143203cd0a10202458c079818d0b663cac793890f240601e4b238893032e209c9c889651f463c5c9b985210a4a47ec181873d08de1fbc456850d1f7608fc1ba91e702e63d2427f4079a40a04048b180f3031a16cc79691270a52145429191fb00f2153cb0e80f703b612bc2bd91ef23ee01d48f3817317be003411f83b51f7501e689385290a4a1484080916301e6055c0c685b31e563c9c82184c70aae07ac78b89b5104e20a404a937311a60b84401897f024a0c0c4e8873d10ae24cc467932700f216c22abd2050a52148c8fd80590a2a458c0c681370b6606948f58557058a007414b83cd261a2ce40918b888aaf00840c84529a2c603cc0ab818d0b6658dc47c44f7824213dcb0044ff90be410a204c02f081240da27bd04309265872262d1fb097f58ac8fb44bb8b2e5d4a25bd61d208512ce4ab90a0893b0f1c552418d831a06ec879418d835a06fc0da81c12086449c8f7946d092a044c9f6809f2142479c0c683b1142247ac1948a84892b3cb4a36854f0bf112460ab815d21e651b4850447988f24114261904688f3131c486443f932a25c2219c5b90b6e4862211c01515090fa65c88e8e87b7005456542ab9cd20aacb5383db07d21914b398193076a171420d8423016e26aa155c19307b65a9c1558767077a106e24486c50c1e4ee2155c5c507b60fa432185650f0a156cb5396730836393c9dc85c3003a3cfc155441bad4e156c60f83bc87b717141f484952ce6156c3bf933313d6106c2d983da883759cc20d86b70847256c4aa85a912cd106e5978b030b522ba21f4c3e90b89105e1f08dfa87d321142ad982d2ce616cc53e83db808e0ef215fcf4707d20f6c67541f58a5614a427f85010e3a157c3b3856103ea00942ad85150982134c338868509121ef44fc857d24b24814929924b221a3a7415f80f51436010444888971996105c11f806b02aa0564865921f070e497220bc5610abe3d248058cbd01650c76010831d297a011a0dbc08f009603ac01d81b72c950f3e81e8363203d0ece2ab92d6875f4e7c37b43a58ab6005a14ac2950c550e6e1e8930104b90e2e3b3834927310d36a0487ea8673124c208962b093a11e42694335879e0052093c127008d0c3e3a780df8d4a108a051d4310146037a16dd40f260215eca888745052217ca165cb25153e086457942a38ea20eba093c01512fa049a14fc447008d087600a8a7a81d3199c5f3401381d2131400940db83be07841f980da84031cacae341e38766391a0e7c4a716c102fe23b8819182500762e281cf002e02fc1008b69017e17140e786c30f4a414ca1480d3003a4ccc38488d704021ea42c2869b12f260b419c84f7204211dc3268171171e1ea42c294290f4a414cb1c821d04ee078c394944503e60a3406c421d96ba105c2594201802e416ca2a8201043a4cec16142018d86414ca1480d311ae51543d485850d3613dc0e841cf817e0c3c2e282010f521614165829f066a073a100d455069e0744b058a510a9e080415182da868f45c40dd90fa861f1ea405f830f0b0a0e143d3897907790c3e2e280bf20b651543d48585069e074410e819107361782165c7a917160b2c5cc8a7917761244c17883f061e249c30f81f9116223545d786a107490ce6b4c856d097e11dc99b421d8ce60d3a069c21d01a50ad656584bb157906a60d4841a853f0ad45c940bf8b8a156c05f801706721ea41da858515960d3455e85a3053e5bfc5f183472f2d0d3625b8a9a867317142ad80bf002e0a8e151833508662dba19ace4712a61cd45c142a3839e2d1c66085a11985073e21f85a7039d02fe05f86b70b8a156c3d482a314320ed416dcb2b1602167c58542a38ab60b6c9548d5b06320a8c5cf43198b420b762d58dda85b70b2c6b4859f0b4e2e4a165ce17176e168471242b58b5a167c5cf42a38b3a2de20e7c5ad197106a62d385ad1c1502fe35b85c50aca156c3d481a92852073c1da8ac5017e1d943d4834d11720e2c560862f0d46284c9d141cf8b8a06a4a1487a9039e156ca14945507f219b43d4833904ff46040dd910083531adc2e285650ab61ea40d483b5056a09fc05fc3d710622b2c05f80d515bd09fe56287a9069a22e455c8cbb25f61cd43ef41a98cfe1adc2e2855b28aa1ea413f82a30bb606a416582da85470fe48c0910103760b6c16e8bb684ff17143d4827f039f073c45c87f91f69073e1fc855b28aa19b43fc81ce84ff1adc2e2855b06320fe4a2a86f3197609fc19a8a331ec6153c15146f38b8a) (ReplayFast.packedGroup 6 0x25403e88f912c647bc737836b01fe428489391c527c64acc471960c815f004c87980550a3a480a04ac0552406458c00990f302ae06b404a407580aa480c00990f30096410c8b181db1306449a02ad1631d8e48048b1801321e6055c0259043000606b407980b32142040406181db23de01d48f3817300aa23e4409880d1152209c0f585f901ee13dc0574055801a0152061c01321e602cc850803d22c603cc0ab804d001a449c4d6964712ca4e4441591fb0a2a11bc15491e710d6178c90392cd238902ce059817122c6004c8798157035a00340618fed1c321fd428a849b136647da061c01321e6012c8219163000603dc7a48bdf08e647ec8fb85232c32554c4b140138026012c82181d7224e458c0cb80bb801a02ea025d163001a012c05dcec7157d01863c1963880ab14544f0404b80c2449c8b1800d009643cc0ec91ef00aa480c2db89e10a2a48042db816508ce293c9bb966a80ab0184893804b21e607648f78055002a07e48b180bb001a2bc485081a523d648042dc84c713c214c429597c9160e36c4134404b802a07e48b18061224e039405d800d1e5a04dc02591e70852026490080c32406582c85081a523d60b1409085b90ba647ec29689e08187018489391630096479c9008157035a00342dd846713c2145452788bb101a23e4259404ba2c60184893800d00f2012cb059203240202260ab81ad0b76119c4f085150282285c527404b80c2449c03c837322c6055c90281ad214217e401e8e75102648043ff804b011206f2025c04b133a01cc41b84c48113480400a8003035a08d4153897e80f30dcc09b801522c64814001800d1e5a0d8c73791c500f217e411a82cd05a6142cc08858280f3458c0068f2d2c16480c2db89e1071635dc6048d4480c302ec0bb81df15e242848b180792401012628e85b50a3100be0fe95f88007000c893802f22c6053c03090a1007a480c0b3823f035a00342db89e30092075c82180e503e220ac3cc846724010126017920322c616dc024814f06e600347378c9480930184850802f2406000c893800d03b2076c879904300924802030c0031512449a017c085011200342b88003224e053c8b1960b214201848798101047e06b43b7802f03b6410c07280c3004a47ac19481a50e91030e8b1800d1d8e2782030c003224e06e408980608007000c8b1402fa1e605641b991ef1cde0e0c37c4003a402000c821814f02c600340619205002a60442c04003805e000c0dc800d1e5a480408480ef0886134430385b91bea47aa077d201120203ba084c4ab240903be06a814f001a3cb42a0854505ae47148f7835f04623252039c4af2402084c8fb402f8006124c0bb814f035a3fb48b188ed02c62284665882925a9000e0dc814f035a01cc004904322c603940b18177047e02140408089240203bc01780b9000600ac26094f30ffa1e6401e812f214100be8b18fed11da06da001d20122c6058c049800d017200bc2268515000643cc2979203099257bc9bc8a4e800703940b181092782000c40993d32a6e3bdc8f540ef88c212fa039d163037248040a7823f010a020403981ad0b7258740bb939d02c600347f680ef007648043fa81eb12ba126c415964b10d647dc2749207085618f458a41b9a40a06e4006857e837348148b181b91fda124c0a7823f02c64804075803b23f6014422d88410b7222aa0dcc49323f6053c257920123ee458c0b180f3098601442308041047e1f6c447887f010a02240069655115606e440d414f810a020404491e714a6097c13391c5234a481c0fb9163029e117c900820f23f60b842499205095e47dc86c84010842222c4418843111e5594af582a70982110c75042e1a402099c22f825f234a0204044808514a6471411f80812a3e449c17080f3007e013c3ed93731b8e12da107d1e722c64804079826708be097c8d2803f010202240428a53238a013c11f84650fce20cc107962b240e4694b4a91f6841f479c12f8267029e4814903820f095e1c2a107d1e704ce117c12f91a5007e0204044808514a647140279163240203cc11f84650fce20cc0d6820f063e00549a1446582ae05940ae90f324065854850445fa40e11a4900414fa3ce053c214cfed22c617e447681a72be247aa0a7d1e722c63fb4075825f234a00fc0408089010a294c8e2804f04ce481c11f81ad029e480c214846508be47dc8fd8403001a099c12f8085011215c43c49656885306b411f91e7010202240428a53238a013c12f91a5007e458c7f680eb2686458c170c15702ba004c879414f82ca11ac2db964a812b14740a040918a6214ac2b4405d81ca19bc4ac401395e24282006d205001a43cc2d9890f24062bc48b1920121420634079815d012a01744d6814f2086024429791fb08b6004c443414f83ae125202ec095121e480c8b1800d21e62bc4850815d240203cc0c685b303d6209c416888f115201742ac852f23f6130cb2a96532c02250c8fb405d812a458c0c6805d14d502564879203001a43cc0b68515029e01764879203240200348798af121420244821961b135a16cc8b180f3031a05740f5882d1152017404b80f7012a130453e95490885017600690f3121e480c9008af121420244821961b135a16cc8b180f3031a449c0ae81eb1052332c0b68fed13321fd4239849300ba10a204ad61d2c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x421210fc21f187d09a62368d6884cf10cc8b585b522d1097e00a8880848f17242bf4235a85e2f52118c397035a0f8c0bc8191226d0256225809481670c1cc21405380a602ca117c0530dd9050e0298142803b014c00e422780a610d2110c0530db5084e0298822841f014c19b420d80a60ada105c05308f907de02996e283eb014c72741ef80a630a20dec053178d06e60298b1e836f014c14041af80a62ca20c6c053081900de02980368117014c045414f8c2e33b2068c5b7061502961e680a50d865442052d6a72e2a235c0fc869b0d861e9405280d10ed212a2068c0530f4a1b0c34d83b909ca122c05283132f6e194c39496c10c020bec086908329ce193406840ab99da189202cc41b0155014e0a7805300b213544e5414f80b2014c0e141478bae0d4a09dc3f1074d04de36184e4823b0f441df40f982760ff2067d1cf06c6484203ac69300e902ee34a96752b0902563b686cb26365264bba825b08ee02ec2ae80950116218c26980f90ce21bba05dc0bb292605b4a4c969d0eda1b2cbba949908ee4c6c12d80bb292605b4045878509a65b4434085d48177526436580cf01765a72067c52b0e1e526436585150bee05c4269927308ea19c49df857d2196492c92981af221a1164200820c81771c3c0fa84d4812b526423b931b04b61db436597750ab64f2c2ae94971a4a022c26984d508ea19c406789f72a5e1c3c2fa4089aa92047403d96a7012a1b3c044811119ce2fd46c482b3101e0b9443c897b2d19022604a96a7023a01ecaa481370d9e1f2c38c939f01d2053c223814704160224a5a892926ae1cac05d8ce31fb65ae43088a80828f04dc1e1814727b2138c0c68ce319c256b4674418d84320f246a7414f812a01ec083414794aa58e42e289e10b0633b209bc015071a0f5408480792421047604a96a707d21124c0894292a920f0c00a8a7b02122a9450e8ac282232b1c2678d9482132b1c1bc8a8481d350a407441079cfa2a9205fc0950d9e16cc22387d115720fc45528219158d0256aa481070222042405f80b9255232746458c8f0d1e0254a1486e109d6280c1cc4111817e326a084c0bf0172041c9cf95b713c212946484107802a2a4a074c4890d9e1e949dc939f0c1e27aa05fd6a726661d343b580bf07d21b3c3e883d707e20f0ca148c8701d2324464c8c8f0b9a13e452b83d3184503f627d8a5681df5caca2340bf817e55245e440c3990e0f2454940bf991e030c2ec80ef273e02e4a1496a70d9e171482980bf0c9a1a7471040efa73e50a405c96a70f4a03ba061c0b92d4e1e94a14939f018603be2b380ef24be161c20d89ea81df30240a38d7681874a7438b87190e124e7c46b9429054e1e942d98447153a07bc34b93e9252618ec91c84270b8a076c0ee903f02e226f408e85d1151e0a1c1418ca713d658ac71640bba9c61eba05cc01300f64aa416140b383f22f1c26e40afafe24c6c22582b9045e3ddc0a2909a80274aa400986cf015e2b1c491829e815f1b3c49180b3015e08640098447157102ce0098095a73e111c5494013815e584c1f99429273e004c64f8bc9193a025464c4013a73e005ca14961307e6004c5fb8d951abe362c11486190a96477c91c926080274e7cb0983f307ae02bc03d8307285202cc6c48bf100261a1a059c0b31aba3a345f440b38d1a0c1c00b942906ba2fd42848229187e02cc3bb86472002147493040b3883e511c3089239252a400429191d8815f01ec0579429273e33a46438ce719c60d7466d40af80f602ccb0983f30d9e1e9405c8cd509121aa42728275015e5fc466e858919b502be03d8bd919d2321c67180af19c21cccb5a88e70fba60ba057c6cf0d521e9424484e504ea09e4511807b13721d8c05783310e82511c1238221084a00dc5e3811106a902e603d80b32c260fcc5ec86b319d21a3464383d709d602e467180bb0dba1844639841f002a254205dc8fd11f623a43ee96b51fb60e44670861114dd02e62758bd90d661a343678bfb19c250d4494892711be22c436e86112932336c9ea8cd881674aa405c80b300f6336403d8ce70176338c3b48aed154a0a7cbf89273006a3354b918de119c102ee03d8aa500f6321c14f97af143e08a45ec40b980f633a2059c07b015f005455240958c321acc346872b143e60bc0218ca5009e0ab4113892705d2152c2a8949111aa26a43f4976a812330d464883791ab902265f4858917d501f6171807995920b8c24e82e3150901d627d847f282501ce8b881b522590156a3685e70a75012e6c08c3b06f2325a024cee7159500661d9853128a9004e346872b0792610a006c6950fe1002608580910299000e8b180bb0012449c0099203000606340068f2d2c1642842fc81a50a9e47ac9009043098e16e45ba80fd174a000405a8b8c8013004c90180030922003479681771ef202ec0cd88ed214e153ca6891eb1ed200241a58a450bba00ac8d291e70106115c2398477017200fc12591f7240e124c00c4013831a000c00685b716c5000e90080552406004c87981ad001a000c024912680070154901846722c616ec0018fed01d6004c87981ad001a14740838429011201e48f34003815e012c821961d0006205c462881300aa480c8b1801321e6055c026800d240a01cc2db8069149d000e025904301ee0154901801321e6458c00181ad00ea) (ReplayFast.packedGroup 6 0x1cf418183752b86484442c962d065e0934919402f807a00bc914403d808a00ac9168651002201a401f9179069616cc00290ff216a04040aa84c30a46048409e904b10265874454964c805f00ac328801108de00bc14780fb0372092c8d7402f8022000c12182510492473c919802f235d00460229179069616cc00290ff005642d40aa803d009a0144825922d00221e64415806480a301449168011807e01148bc834b0b66001487f802b216a055422d846908c248a491992270806016c0f58827101a23e473a85150021016e01586512b56192a028c03f008a45e41a585b3000a43fc01590b502aa00f4026964b0fb6054c028880d002a076c47c942f0a2a0082028c02b1eae153c3284045800a43fc02281bb22f10116916917901e6001487f802b216a04040aa898f13c21454b1d403fa2f200140dd90fe806716d4916402ba2f2263c0048171000a43fc8bc81bb1eae0d2c0158515025e582c2eb803301fe44cc29693c1272248a4409923100ee2254ad5922d244e130cb2a402ba2f20d2c0048171000a43fc8bc81bb1eae04bcb0585d7006603fc899802b245225942918077278248c440995ab245a2254b0c9226805711bc1948e788023001487f962d259a033a004c5c522f248b400290ff037648bc4cf815701e6119c0a84005807e264400285c513c100164c88005007e45e4035810b2bc63ffc85a81ed226500168bc898f000a48bc8bc834b0012016c237810b02da00fc8bc8f572bc63ffc0a68c05008a42d489980330056045408b853f0652276c44980112af2014c1ac87b2801345e41a58005245e042c035816d007e0d7c9148051245a116caf18fff029a002485a9133006607ac389803d00ba209c41684932c96412c44788a92e5e08fc27a92270802126c21c8ff90c3a3d2423b9232821700fc8bc81ad036a5284899406b807e3ffc1ae40058a8617148bc81650a8600fc1af85050c4a578cbeb806b2452117428d86d51176230444788a9087a10dc1ff8005245901aea0b929524ca546caf089da807f45e47ab815d007e48bc2db806b245214d42998221067e1414beb92911aee042c0fc85690f210cfe8bc803f245e16dc0ae8d44844345e401f922f0b6e057428a835f0442124c916830b82ca03cc2a985050a4d0886035962b245101ae916851506be00fc917845d22f205940ae85b7149e22ec447843d086e0ffc50d9227118222a4002c0f3000a13d4278861d09265c84919403fa2f200244c7922d02ba35142828d770abe14c4295803f0a5e48a40b6851506be45e47ab80f300d608fc1108b632fb607040da8d07244644cc001850f08f61d7a110c15d1a8a14146bb835f0a2a14bc91485310a5600fc8bc80f300d608fc11081ad2da20c2c657835d002a0b8c0ec851f1bc6488c1ee8cf4807f3d5c01e803f216a46bc19f929080d7116c028806a82bb14541af91790b6648b42e280f30a5e48a4028845b06d642d401e815d06f201ae455806b0926225c1b74379a2f20dac85a815d0b8a14bc914855902da48b42d98515047e022c1bc838306165f6c0e081b51a0e488c899800308f6093c90843838b8a54fc1ae4379a2f20dac85a815d0b8a14bc914855b0a5614c491685b30a2a0d7c0d696d106160d7400a81d90a3e5f2437e430b88b60d7c8bc830b0e26209c249888f06df5954b12922707fe5cba1b5c5c50a623d5c2eb400982da45e47ab816302ba484400490b486bf0dac260922d0b8a130c1af436b86d626444f0436ba2f2263c5788d450a0a35dc1b7852f06d50dbe3b384c12fae0dac30292df24ca50b21b5d229098648b21afcc052451092e125921086bb2bc40a9434b81e648b219bc34528150cc62db8ee486531d943b6856c82a3293c9bb8150861703cc2f4411ba8da046c5b1830b03764602185d0df16c604340df9019034b027c0c7411b96c62afc08d81a5001d046e5b1830b0a9e046a185c7a706150696a3681b2833f067c0cd81a520ed0c2e5558ebc85d313bc6bc42e3a73e04fc5b18d630b4a34ca09fc13f0a2e35d209fd7af17da2afc00a813f19be0fc4a17413f957e04fcc088014827f35e455f868d079204fc9ad892d0f6104fe55f83c9132d01d624980750b0a138492c4075956e01d409f82e329390b961728ac700ea2adc185929905d2168caca8b0886174a64185407580ea2adc171813e86172c84aca8af885c71d145609595157101d603a813f85ca2b1a03ac4e100ea31c405a925718122ae203ac5c5027e1ee41728ab709c20b8c2a186b10d1e1b5ca148017157a2ae456197c9278a15643cf872f00ea173453d8ac10b4a5b9c531841107e223dc1378aa485d3350c2d18af8827f2adc1718abd0b3a04fc55d42e385c62b2a172c2e5157e0b1415a42e58b660b9439f82e90f7a02d426442e98b6631c2172ceb505690b8e2d18abc800b03cc261800485c352941b7839a85af1b3c2e742d385ea09ccc0142cd812a56f2133c7452949038e1e880e32532351a071c3d10d4e1f042ec98112ba20f440b0838d04ee1d1c3d18ab9002a5af412e857b2a1a35142a780e316ba5e8c13342c5874a171215cc01515710ade24485e485671cbc398872d18ad097e12f8b8c853f552414f42a98d32189c377429f853e2d242d08cdc853f4f1466d42818b36325213cc58d16c509d66bd8b6f0b1e35ba0cfd117033e)) (q (ReplayFast.packedGroup 6 0x496401e90e119de35d2025c27722be01dc2c1404384ee01dc8af813b001600ec021857d035612d2021c55b03c500ee13b865d053600ec0ff83bf0b8a132442689a1157d00ee00587950b8a0a6c10280770cba18442648d792cb235c2015ca63012e0012005c13b00a609dc005871907760efc01d804b00560f5c3a682a10d125ff432e8043009a17ac97d85a71ad61a946b2404d84d2364a021cb6f16ca2da406f8b6a8057284414d81ad2da607640ed814d0056000c027804d1f42010c0d38a92809f439c0ac8c60809b01347f390ed034e013a026c825055e3ef40d38a7a8097014c01d8a1104ee002c38c83bf07760a6c02581db029a00ac8b89049239a000c7f981a70f75012e029803b142209dc005871907760f5c09d97fd0cba51b41a385eb16ca2da44e48b6a8077197413b97fd02760a6c01d8205021100ee13b8077000a002c38c83bf2bae171411e400b80a60a6c10282772ffa01dc7f0865d028a002c1ac838f0c8e012c910400ba85e0a6cb8a81450282014c09d82772ffa457c03b90291fc219740158edb02920e3c3239221201a443c8f1803b0bd601341b18c97193632740058c9e82930c4c3d381470b8a05220a6d6d32a5d05262c1926308e2134c35c41458282014c13b97fd22be01dc7f0865d05361e9c3088149071e18241ac81fd03f250bcb8a83130a3e165c20580370316051c76d802b0b8a160c33081448293197413b97fd0eed050614d865d1fc209dcbfe805314220d641c7864702821ddc9104141853619747f082772ffa014c5088359071e081403b8777009701bcb2c804a8267290482f8d8e821326845498ac7158a2b040998109139d014e45a8053134205020a2c7a703f2165c53181a503a10506b1c85c509922afa09fc5a51ad104f603a8ab482770a6c995952f04ee5ff47f0865d122a2534a1493c70f96248c3238719077e3c143bb9199221e478c0dd8674826f1e9409b40d181a2274c8be4139857e2cf2095ce690b660ed409585fc824f158c2b2820c824b39a42d996a7024a17f409c8125024e20e209cc3bd14fa04ae19a8020824f049475986990ac615947348427207e3882092c2ab0b09007600e85c28243112c04a853881134a743b4808880b31a6c02c40e3a9b600540718d430302392208bc6a70caa170c08accef0c4902ae2e380aa82172d8464981391aa504061fc823081ff1c4440340f78b760c2a07ac7a502b503c6155892e81db067c34140db84ca3afa019c70f0065033e3988e5a815f1f141f5409d888e04ea04bc015057501de3d384d680d7198c1be4069827e2782009c6d70025019615989c480bb07e45eb405b835a0522029c16f0729013e076809c808b05ac24b4043879e4122020c219154d00c6909923b0ee648fa005c61f0d5e1a443a79435126a596402182011252249c49084630492237c46a864909b618dc97c80f502ce0c9c00583e70fd1004614480110a9e01047ad8ec9039a1e9c0cc4011851201141488297008206b400a831f285e017400887a512ea3b9477f8f25068603c41248f3b02c6030415380d51e5e22dc1b2865e80230a2402d8045002a0104a1781f915e200c4008804f29b61144116816d19d9013e2d9816b05ce013ca73856f19d9013e3c18cec80630a24022801500b6010402e8af1285e536c1458297012e58740a2806500a6013c39281af06aa5b04018838700d25ebc16a814f0b7e0cf2034c0f7088602bc11d40538ed61d9c488404f8512011400a805b028a025c03280f70a6e013c0294065ac3a025c2958531004a014c24593970b8615c202ec05b00822bc46ff405b80820782018c0312d8204bc1b3839308a101460de8053073a06ba027c403081101161448041299e01142a782651d910116020973f10690106144961d012e03dc032801503ba536cb8a805d07ee0144144961d01ee025c02d8065002a536c0ee805d035a1aa406a82d1058e0b3c25896c10426011414e8835068a086c095960908ae01a4027804d0082455a027c04f008245b41b1863e8083066c8f49225245616e49068041135d01a687e819b21c90116144805b00ca58740ee805109620b1c16882a7002a06b414b88d9008a013c03490e52212440c87881970b72118483589af068643da034c015063e01a48b09187231e453c23080f5048205640aa916d0686422a034c015063e3a540ab8069234647f440591f280d3065c02788d9002a0c7c0d68243254e535c8db91b1212a16e42308343135e46a2022d19f238243ac8ab91d523b60924078804d02ae59442dc8813008a14544b140518512587407b809700ca0054a6d81dd00ba5c5418f81ad052625d47728ea505220d0c7928f3b00a20d8c1fb82d11e290196958854e80b70a2404b80f72c3a3b242a7801503ba536c02d805d81b603a405c405b85123b242a7911d03ba434c0ab804d002a5c540d6961d07ee49fc16884b1224a3a5489096c12276084c8a0824301fe16e4b28804510260a92028c15701e2093c1bf886910da203441581410c1607c2022c045088e049a022c13b024d00fe36c97e11a1500f623b8261181500ce38b8578805f11dc6904011863a0052004cb9b0b010016002922f00660024002c00521fe00ac85a810102aa3d547a880450b6645e41a5803f002200bc78b81eb104e20a4406880311f239d4092851509f2) (q (ReplayFast.packedGroup 6 0x2a637881470efe0bb2052d8112c85025e25c8aca80bf005400d40398b1e006e015801b001a2d842c696a716dd00ae006805f001a00ac4388b5a80572d740578b6d001a2da4975802b16b213ac01c86c91252226c34a8339012e2d9439c8b60812f006c3178efc8073006c5ae80af16da00345b492eb1252237c44d802b16b213ac34a8b67139a184481d803916b61b3c19c8efc807300340158b5916ba02bc5b692eb1252237c5b389cd2076184400d80bb08223bf200dc00d16ba02bc5b6802b16b22daca2d892711aa02a400d8b69148e033200dc02b16b200340578b6d16d6516c494889b16ba1a540528b5b250e24ac3f085b3048a137c2de80eb003610745b284190822249c46a885b11621cd44b589690d2e031c98f8779130a184412998050be24d0c0fc8205012e068c01c8b32818f2dac3aa8b3c814b02a4052939f16bd0296052800c8153003402fcb6f0b1a2d8200dc02b16b200340578b6d16d6516c49388b10b6609145ae87350a1a13ec5b0400d801a2d9400d8b6b00be184430a8b6701522dbc70e8b5f2932073a054c00d16ca006c5b5805f0c2a033202fc0af16da00345b28b5d005624645ac401b80562d645ae800d16ca2d8c7348b5f09f2006c308890f159d006e5b1801b0b8a049c378401b80562d645ae800d16ca02bc5b68b6900360e7c5ad401b80362cc45b486b300562d645ae800d16ca10740578b6d0e6a25ac4b492a916de4d544c6891916a224a449389210c221884311903b1136237c4588649293213b45af84f90eb20d6c28889fd25f615240fd8105064a0f84188401b80362d6c480802b16b22d740068b65015e2db41cf8b68803700345b28b5d015e2db40158b5925522dbc4808b691232184481d94991c2a2d7a006cb6100562d640578b6d16ba4d54006802b16b22d7427d80af16da1cd43cd8929124e226c00d86cf0d921b0c5ad8b6716d22704208944701522cca00dc01b166200343d2802b018e2ccc394840504d60fd402f40c796ba249c27d8b5d015e2db439a879b285202a45b3401b801a02bc5b6802b16b22d749aa8921118e006c9e48b6a80bf00ac5ac80af16da1a54494812d0f9a2d9a00dc02b16b211fc5ae96f102ee4cbc251400d80562d740578b6d001a2d2400d8b3116b21a541f5949116662dbc2cf8b5f04de11fc39a80ef00be2da453f81cf059a2d9a02fc41f16de00ac5ac80af16da1a5431688f316cd003600d802b16b202bc5b6869516ba1cd4531805f001a1ed40bb89272e7a216c2088729166617ec104401b96de00ac05782a714c6161406b87a7167a006c02fc729012d006e3ad8b5d09f600ac5ac80af16da1a5439a879b12d625a42cf800d0f6a168c5af817702fe05f4494892712425cf45ad801126ae0c2420987d700361ff444b80c7143639ac82c8a07120e112c599830116ce07e402f85ff06d2407206bc0af1f6a2d740578b6d16de00ac5ac86950b462d6c3da892712521cd42cf8b5f001a11fc27d879b1692035c5b3844b0c1a0e1206bc5cd0d6a1d5c1d188fe815f00ac5ac8b5d015e2d8c06b8109111a037c5b2919b0c2234a45b586e527ba2da45b386992b51037e08b80df118e1d1434f80d7015e2d8c0158b5d14c62d245b084fb0dd62dac101855b0ece17b444f959f0dc62cca08bc0af07362d8a084c8cb01bf298c0158b5916ba2d8427d970904ba2d2206bc0d716c22d7c0f1859d04e1035e06b8b6b16ba1c2459e8219294a2d2206bc0af16c617140578b63022e04945b482c503c502be01585b30afe045a015c02b01ae02bc06f939f16b5037e5b0802b0b162d8a06bcb6100562d8c2c48b5e815f2d8413c8b6e815352e459e40a58b122d82015c0af00562dbc0548b5d167a02945a4867f04322daa052d42916ce2d6c99d8675014a2da41628b6d143e2daa052c7a50d360aac05286c32b4e60b40f9838d0146552c23c40af80562dbc5ae92a916d62cf410c8b4900560b5c5b7402b96ba02a45b6873516c2167c5af802b0d4202bc3d385a316b649cc15b8b67166225e45b4820714fd02be2cf8b5f094e1f145b6873524e62d9c0578b69027229fa057c7c505560e12015c0a916da2d845ae87350b3e2d7c5b28691286a168c4948b5b24e64d5c2448b67264200ac05786d3069a40ec30a8b6905562daa015cb5d01522db45b08b650d221cd42d18b5b0b3e2d7c9398b6726420f5ca1780a916c200ac3d38b6d16ca0f0c47585a3125224845ad93570c92173c2e486ab0d8a1b2c5988b6916ce40ec98e8903055a061a054cb5d2ce615ec5b580a916d25034a0781f91666035c5b78b6101be0f445a440df8e9e1dc453140d78d860b6a054c0d716ba59cc0548b6f281e2d8438481f9253a2ccc5ad867d16c213ec3cf8b6516d61cbc9e29429023e2d9c3098b3c8153035c5b080a9094d035e2bd9404819b50a45b340c5b022097a03bc1f90f261d9411c405384ae0f2c0f9404f802a09a2026c01501ad012ea14939f1f49010e6368b370b421694631939f189900f60f9803b8422169412b400b80ee00ec021803d0016156c1da813b12d900f601d800b027600f40b881730ac2284412f403d801600ec021813b04ee5ff4025865d05361e9c01e88b503fe1e0c3c4833710760efc26e8f4b042a062c0d78880807b000c0d6921f049e1ae4260884b2a5e47840629061019a) (ReplayFast.packedGroup 6 0x106020831f004e00540118abf0b1a2af2020c31f07b6009e3b780230c4a01040138e988083298c013c01b0ede0c7c1c685950b32079c3b7831f004e45c4048939f0421009e199865e8047008c01385c30af601049548e6900925a9c0a04041804e170c2bd80230082569c9cf804e8083009c2e194290af6008c0208087009617142a19699002e018c57a8ad516162c6c0998e588097010401386c32f4a11dc2e24041804e01043679613009a017c154804a80bf0104013929d0e12170c36794290af6008cb2d8fad27a204ccc08838d146e4882026c0bf004d010601385c3285215ec011806525320f0c026805f00c21e7c27d806b2a9229ecc0882e1154a2b1c54280df00820c146d2826f1d160b2c3a8872f08fe195c080406b80462aec0118a630b8615ec2d08060809b008c0358a63009a1ab2032c02700ca235c035807105c20fd2038c0272852019436186990dde0bdc32697a880d7009c34c86c30dde50a422980230f46552440f85c1158e1b34c0880df071a11e2032c0270b8650a42bd802300be0184099879f09f601ac531954930220b845528ac700ca037c5438abb0596151c247406b804606b40d0405f95ea01d468c402f82664882011c05f002a00bc01386c305b603d446b942905520b841fa82d305ea008a02fc02f0d32009c36195a70b66573401088d72d4e50a4154804309fa16cc010840f0b4a006a021ce21115e218a017c02f1ad201340178049081d00be0139429005e59ccadb940f260215ec00a853d0e121d1407187cf0c8e512402f85130085017e8a2926302f615ca017d811009a00bc0139429002a01c402f80430db216940528d8f004e04ec0358ce4814b009c39f87632552052c66b40718092013403886a7004e00540c8853d005e50a405791450f6e0292057c01504c9029683e9143024602945ee91472dba087a052c6472dda44fc26183af186101c60138015293a1c241bd404d85c2009a017cd4b302200bc6a68049858a009a017c0270ede01c2013c027015e4c02013c129302200bc09e80af01fa0124c08804d00ca04a4017879f150a2ae455a8ac1158e13ec2e58693083a1d3c0528005004e04c4190975b10dd009e0028a8500ca051c19691ab085e4854013874f0271051e8558c4b014a10c401390be82733cf4191832d2dbe46ac489842f2f8e1de2057c3d1005e6044094804d027202ba09ec015015f169c0574129809a17aa080c5cd0ea219ea07ed8110a7901360268e6912d901360179811002a006c73481c6805f00bc026873f0b8a0e6c0c887a307f2006c00c81b2805f01341cd81913022012429e8101157a35a407e82730656171433286472e9a193c01783f92ad9040648080fdb02214f46a1804d0736064455e83fb186e09941f5812320ed013e09e8ac4809b604400a8abc80936044026929907a2012467585a719b901260268049009a50142bd804f029234aa027c04d035a4a641e88101009a05e40d6929907a2064429e83c31aa235bc62184fb2ea2048c4659079295622c424d8e66809b017ca02857b14c62ad4026940525321d142bd82e5009e29ec359868f07a20f0c5658aa5157a0a14137847f2a25013e13980d509aa58ac0949445042e0a34afc9794809b051c026804f1589013613381470f3a4a641e1940529e204940268a85120229ec1428abd01fa1d3c3988aa515862ae418289090b9a283a07ecb2515622bdc2e6875701f901360a38015003601342d38c36809b4a64026801504ce051c29e890101b6006c1f583fb20ee048c2d38d428293169c68e4147a53250140a3814d07a205220a6ce03024a381a0a4c745028e2b2c6b78c431b26365c6758483194634fa0a3cd51159635bc6218d93002a53c41cd8d8d088233aa067c8d510b66114b7a80ce828b33cc00d4125824a1712013c02715ed05060308ae50b3a2c02038c2e105e2103c1708015003609942d28a75285204ec3cf82e10e6201ac14f8cd919c62f6427d86190446321a035c73105c20f1403587711a5a4e7c64780710ae904ee3a68751253a34da09cc015080d04b600d812784fe074c0e090e680832a540208ad6823f077c93f85c0822f54fc2e241098ab65c32082c6470ed20e3a077c28d06a903ae18a96c1042a0d4412c84e681bf005451b40d7837e444a054c1cb036a40aa030cad100ea2c2a02bc5910b122b72023cbf9263a2fc45e4875b04664be435d8be504562fb402b8be90b5a006c53d8015008e57340104057812a1712004c00900c2015a004c00900c20c4c48b83bf0de2582c1a989d92c71018600496d500121bc431886430626245c1df92d30d8a018451f81d90f2e02ea030c3130cd61bc4322912b0f4e1e2c05440098012018418987a701ae0efc222828306360d4206bc00900c2035cb0580ba81af0c4c0fc87a70ece13740db85df0561018600480572c165c5202bc5c509921892004c31306a6031c0fc80090d865c5402b94e70e521a7406b86e9255e193202bd6a700135c54a178009099217141898357157e0a3c4d0400981be1454189835308f6389c06381f90f4e05cc03084990e2e58e47348057041e07d41fe81ad001207a2030c06109b9037e05d8e2706260d5c1a980c7051e58e44d0878b103253b453e40d7862607e4243818d042a26dcb6040cd8c160e82063c263127902ee2e284c913c1)))) (q (q (ReplayFast.packedGroup 6 0xfcc5628ac7152629ec346872b00ae02ca02ac07b00aa010c55f80810b222b92040c043157e0154040859115cd0206071868d00862afc3e680550e561d4c2a580570f5a249c46a87750c321644571407b809e0be2038c08700fe1584113404fad4e1a74552890114f609bc3b786d7082e038c5498acb0eb64c9c35e89f5126e24e4973804f222a08a45614057820e030a017cac7005e006c5fa8057193a0f9403d80710102574c49987dd14525e2461f40819b2e01ee02b801d005e006c94e8cf71a75015e5fa802f00e2339c34680570035001e1fa8006805f2fd4038807b005e1a340888ce7193a0f6418398430e6a353203dc01500f61ca4a1783d7193a17ac03886691b0101ee67381111b2e08dc038401983f2006202cc3f10085015e84c848480874f0c003d7c900861f3c00388d700ae16cc0108ac48087235c02c80572f92584c021405980b200743e7405980ae5f24b09805916f216745c94059ac265f2402b80f300ae2fccb0997c900ae02f432083df0306413c9ef91368087010c5cf4057af921bda021c2dd1c15007600383f10ed6010c2e28017003a029c3b48043000e0fc43b587a500ae016403c85c280af001c1f880430ed600742e2945507de1da43b1902100ae01ec1c6806f202e11e407a407b800e0fc43b580430b8a515400483b10289015e30d80dd0102034a003c0b10086584c003876b2676015c40f85c5002e2a3202bc56b27be28cc00d40438ec61894003804300ae010c01880068087001c017804280af01ec02b40438b2a006a018c59514c500be1f8942f0029001e06780070ed63552003d33b0ed62fa43b5802f07e200c43d287c90ed2010c34e80a3090e1154003810b207a47642658d2e8217070c6e782291955001e91c80072885010e3b586f71ab500c63b58be90f4a1dac3b4802f0f920fc43b18031017e32446ac8d5d1d1a356a018c69d18d613cc021402f8ed600bc08587630ed650bc1c68091242500be01787690ec61daca17838d012200548e68a9914f608a457f402fac261da43b1876b0e12514ca9792390062207ca1795630122005401740318ed21dec3b5803102172d7c5f483e5192100c63b480072472514c3b1876b209e042c018801702a6055405e8151172505560a88c0e82a737440a8c6c32d19042e5ca8c11017a374a067c1510ed61d8c6ae87691ab2324438c870904ee4cec5f482291d1a356c34e80cf00a650ec1df801b1e0a09b4876858f0215033e1e183cd186a2aeca3089272b5a033c6ab41518ed602fa016c7a7079a00b2041c72b305e607cbcb407d80fa020c002414d86623e120a5c02519d903ce6ed85a11ba102ae05581ad232e497c3b7851519da496407984670c5103f606280f901fa120405f402380460ba205cc0230171004e011801280fb008c03e406f804601ba0a4c0230a0d04460118110828f008c1da4141804625ba09ec023038904ee01184508273008c345413380462262098c023182d04a601188b88247008cbfa411d80463dd2080c0231b0503f60118c9e81f3008c5fb40f580462df2073c02318a1038e0118ac881b7008c6c540cd804633a2065c0231bc903160118d3c817f008c6af40af80463662053c0231b2102960118dc48113008c2c1408380460f5203cc0230b0901d60118d7880e3008c6ca406b850e245a032c0231ad9018e1e6800880bf008c66d83c91abd0156011808901710146011801507aa01e4002404d80461602020c0cd13c100feb0584c8807b01fc04183d701821b1c10780ca804f168c66b4023804e00fc01180c4804f009c9e480270ec66044ae8805f002a0fd43e74027804e01c401f8041186e01ac2c48c34804f60440269811004e108c0318023007e18942b3854d171a014416b838d007a45aa028c42300c600fc0c8801b223616543ec403fb0220294c088065007e1c4402894a50321014601f8711293a00fcc0887110e321c94028805507a2036c0118dd905c501561e8802300aa0a4421f805514e20fe4bf4822480ab0fe4417800e80a31e8c02a403f80be014403a95a70046604400a806305c650a49e2803f2532191c264802328ba57fc17f90a5008230f201fc02300be604402897c92b4e005417183d128921324000803f1bb101d6c08805f002a0144ae8867e80bf6044032405387e250ea028d81100a2140402f805300c9017e3d1807480a76044011801500c61e8c1c6805300be10fc1e8943b07fa091c8b64053802a014a02fc38d07f2017c8b34051b0220144052c041084501d639f876709b90146028807530220fe4031882f01b6445a03ac2770239014635387a30322063c05383d12876026407c8a48806b5c540c5822e805b00d4016805080e3536c011857e80d7008c0208c3880cb010454240638046010475d406181820fdc068405f8082006c62183e31855013e1ec830704de1f8c43382bd25e60db41b880e7049e0bba020c31f0082013c01180150036017c2cd952a80bf00540118274809f008c51680418046013c0208abf157a4aa40254041809e0c7c02080150cfd013e013831f009b008c6bb8d6b158e005401c40498b1e35a2020c023004e0104ae88d768083010400d80270b1e57446b54041804e0c7c00a95d1158d009e18f8023004e0054020804900d22a9403d8abd0097162c55b4049863e009c15c80150759) (q (ReplayFast.packedGroup 6 0xd3a00ec01d006a011200ecd6b003a5ebc017401d802634ec2ce8d5c800f007400380e90b66010c02e8030803b0074022c191003d00a60198108803f006c00f87a70f4a0fe4566401f8052171400f807d003600641a7401f803e00a401dce690015007e00f802928aa1712014c04d007600a400f946d00361afc2a781b080772afc74c801a80531e9434086770f4e007c7748b531d822e3421f85150982134c2978ec51d5e03dc24980891f25007e1a7801a8017011400f838d001600ec00a80570052025c9094029805200ec02b8045002a002c0d6838d003e1e9c15390490ff63fcc02980512fd21724179951e80a7011400f800b0052034c1c6803b002a06b415390490ff63fcc13b94cf0782293414882990e22398c04682d904b64c5406f40298076015c02280150052025c06a8051802a0ad201dc045003e0e3400d8029038245c2014c04502c2002e022800b071a007c29e804d243d002e1eb8045071a007c0298a850016014402b83ed007601cc0ee807b15961acc8b88ac70e6200a42a1808e80f701ec022838d003e09dc3d380810b66021c87d9171028a31142218ff2810f19e40588045071a007c3d385b321f645c42e18063188a0a547f9407b808a0e3400f912c80e70144029800b008a0e3400f81ad072e44b485590490206024c0c2881d0ffe025490d40518036002c022838d003e01ca005c00b03b60142005c0450262014c1c6801f0016076460c807b0103251c55f407b87da00ec0298045150a0e3400f85b322e242ac8248005065a03944ac91ab105254bc66591cd055e000c14780871fe5002e00d804502620e3400f9017100202040054053808a0e3400f87a7002a006c029813100a20364400901680a7006c0ce854f0152035c811402380462afa028c3b10f4e153c03d4045879a0024063872904ee4b4cb8a87a700a20fb4005801b0a9e07440298044818f0f34004831304ee4b4cb8a80c71c4e01141f680f301ea15da022c01b03a21e9c0228edb1421014601a83d7062600bc2f58139061e325c028810082c726842a781d082c3007c11a40df94824882037c40f0b1215d2029c0852651011e0269144804f33ac0138cdc8057035436984d50a5a00aa00fc0df04ae011c0f9805304ae007c01a80e8803f05840378a75003e1552029c5eb04ae169c02940358dae00d2003c81f000d04960928006809f013c003403d807a001a035c06b000d04ae0958006826f04dc00340098012001a0aec27b000d056e16980068287050c00341579202001a0aac7ed000d03c6078800682a7510c0034151885a001a0a2c43b000d01b60368006827f54440034111adaa001a04dc09b000d042e0f78006820f5a9c00341058b5e001a07ac6d72d1d03ce36b94b081d74a4c00340e9ab4e001a071c875000d03760c9800681a74d7c00340cf8c62001a064c6e7000d030e3638006817b1b1400340b98d86001a059c6c1000d02c634e8006815b1a6c00340a78c8a001a050c2fd000d027617a800681230bec00340638dde001a02dc6e9000d0166378800680a7037c0f9401d806a007499940478122037c2d081f2807729ec00a806300a600d400383d7007629ec07c89ff008d014ea17821c80772fe401ad33b006a016c04e80530076006a029c05900d100ee029801d035a16942d08c0117fe00ec021409d80a62faa02dc05317d6014c2c58be4807739a401d85c480a7014c02d82c5000d016e029947307e24aa400d805b013a34cc2d58d54813b027402dc05328e60fc4954800705c6028402d801b0b323232050c01b2852166469b405ba8e60fc400d801d0f9619ac95480a11fb65ad4308805b017a12849d18d3480b7006c954805b0f1e16643a08d348143239c3ee8599018a4bac696405380a6029c04ec007002e1322029c053015a029c04e8b63071a18cc1a3856b00e5014e18980ad014e001c15383cd0e525c54a1780eb00a615ac59f801b01421b3c2e780b129ce5374b5d95e72e6e3c3a058c007003a0c4c1e680eb167e1ca425e838f020a02241db40a181420742056c0070dee029e153801d273e0bac05380430b8a006c01dc03b069e140c0e8403b8a56045c28f838d007601ca053c0a705c60bac026919703ce006a053c2e305d64e7c5318599156d027602c89e0812b072c43940338e3a00ca02ec09d04f9012607480b88057136402e400d8f420a8a003cd4b1ad200346c9858d000d0036003800d005602e4164400d8092001e003809503520032003c0ad012a382c0588007015a00340538c9b089e342a058c00d006a0c62056c00d0b4202546ad401f8306007c1e383050cb619641d5935d2de1025600680951ad2169c6c94095801a4e7c09f8d38801b35d40068ac5012a364c02183f1013a39a416140959ad202542d18d38812b35d40068ac50f8a09f400a80a7193639a46c782c30b8a02546c3830d0e5235fa051cca922b1023e2e285b7157d02068b88073037e0202043ce3b015a44b404780819c4e412203dce270015015e00e926880ab1e2c06440518e565e5a01ac01d253900b601a8767005900c655d8007800e14544b6400780a200c455f800715261b4455293c71d0500c6018805180aa1d8c3e78aa515260c1c1eb851500f62b1400b80550ec62bb453d805103f226043c683730c2251a436f405580f6038c552805507ae) (ReplayFast.packedGroup 6 0xa002c01b001e00040588005000e01f40fc80030022032406e80130efe180a009c007000a000c03e807107120b0400f803f13c1004600d8005000e01f41c480112f02007c0b48012803f0d541468352802301f40028007071205c407f80ef1021001600080b10036001c03e838903f2000c00e8011019e02cc3b2879302e201340e480050c0500760008007000604ac0c8401b800e005e0008106802300440038561008100460068001010a000c00889e10026075c0ec815d00c1004e00080b100222784003807d071201fc0018175021a004c026814d0bdd004e0068001018602f442e4011800e01c403e4007800e003c312800f005d001e00080b900fa07e43d280030162180c3b5800700de1892006c001001a000c00d81d5024e027c089818e801f170c007804500020494005400f8006000400a800f00220ec400440118046003e2e1802700f2000400780ad26c217142ac8143002a000cb058ddf03ca044c295851f2ea60622007c5c30002009c03c93610b8a156400a80032c16076c04f942f032a046400b8f491a0e03c2006c15707f900161a98ee51d1204ec0334003800202c400180c3013a018a001c00f00060004b8a80070162003400883f701d6600400f4003809a00140018974800b00a400080b1000a004c272801d02a1004e010801f002a5c5400080c30112004a014c021003e0054b8a80050002041401480c30c720032014c01d000204fa010c01d000202c400280b9020e04dc3128021009a007c00a848d091606f4b8a80050006000441a86bf029e04ec02a8152804300040838625000a02c409b80b90f4a007400180890d7e026c0a98ced00fe5a7200ec01f002a5c5400180010142027400887a501720074044809b0d7d007600280010162007c00a9715013a004409b810701721e94048800300921234245811f037a321407788468027000c06083f71bfd0046001800102aa0034060829101d9003e00a801e801b000c1fb80c1001d0016000806b0702000e001801f000204ac0058003003e2bc40f08001000a001c1fb40058002055a001c04d003e004463e40018026000c00085b3003a0e5c03e8045004200140fc9361001a54944a5815e804f16cc013401d800216cc014801d004f09f402e8042803b00a400a81f9000600049b0800d002600742f5800b019a321c6738027010604842564029802600a4001401d8026000c0008005006a0074014c01b003e4c3cb5b810d006e027c0e8401d8b6639a413e401395e2000a006c7a50ed615e2002c5b3008a00848e38028800700040028003008a16cc0108e690b8a150c006802b0ab201e49b0807d003a004c060401d80fa038497a84cd2ea6026405b81190116082c7a28804801b0ebca14801d001a338c65280cc805700040018045004701f42d980210b8a39a41fb80138056057a001c0010f4e000c00d801f022e004c1d881628027000c000801f022e04b2001c0010b8a000c00540058b860002001c55b028d000602681150002007c00183c300261f14000801b287a00146dd89210c9210541404001800200bc4f040018006000402680aa8027000c009800100460b8c0268cec8047000c0098d7b009a052a009c02d015e00b400980230026006c2ca80be80271d8c01a807d03f2000c05a8177002601a44e180c501f204cc43c935711be03f43c680db0c2218bc09c969e805b27840168003006a02d4a3983d703221d8c01a868d07861ec4490928b1252237c0bb801300623234a2b8cd6806301f40fc868d28465a7a016c2df13c1008e6bd80350321001600d81490245000e0188003000a05bc4ab9715026900160028003006200e401181a70336000c018807d067605bc9688129005a00cc26e8ecf021e397a016c76713c2164c02f4023800600c403e80230ec61d9c3b287810252017c20f9199005a0f24639402d8b2601d2011ceed0691000e001804d232d000e01d8005004604a400180150062066c016859f00be01c4a928046805b127c03240238006005401d802d0081000e018803b15e200143b7801b0096013c87391710006008c8ac836123020ff416881d08047006c2cd8ca08007008ca1784bd063e0ff464a82a722e2439c0ac80a322b2000c1688f131e5d013e00d811d03ce008c6bd8c950e5225844a9404b803620bc1fc96a3023500ee018803500fa07e43b187a50bae260201cc7a50ec60d22018c04d0c9500be0268cee80332af4017894f157a00642c6802e80332afc01d802f0032013c1bb402f803200bc02782f8805f2b2c00c8007157e3bc400c8acb157a001c55f806d0071006600c8031006a25b200cc0191cd200bc5168abd00324e7c734804b00d100be00c801b157a163c7348abe8033002c2038aa5273e003200bcf4513b20162006c00d005e014400b83a90b220062028c01d005e18d46a1402f803a003400b802f0b8a189402882190b1232aa028c5891b7900be00680170b1600662e28624801b007401a87a500a2014c0d6818300ae010c9e289230b8a0f5c364802f0a86006409e800d0d1a505453a400d8b4a029406580e709f6003202bc05300a2163c312405380a2007400d94292f5e014c31280570b161bd4494935717fa08645418cb080af00d40a04053a852007401a85c50a86050465284ac80a300746a18219192500be0d681d127be))) (q (ReplayFast.packedGroup 3 0x30c0568010803f0074044801b003a003c0098f4b00fa00041a0815a8027004c00d801d001e001c3b387830175004e03e81f90006000425d801f015a004a00fc01b003a0fdc06080891ff5004e00e800300fa07e42cb84bb2ab601340fb4011800e01f40fc80030002180c3c0805a801f001c00780110582007c03e4011800e0004007802101c6003400889e1000a004c011810b0f29008e000803d01a1004e010800303b6004a010c00700fa000401080a704aa5e041aa4021800e01f40008239019e01da009c00107ee030ca4a4011800e01f40fc87670f21003e003800f004a0102007c04d1e9601f41a983172ea6) (q (ReplayFast.packedGroup 1 0x5400b800c8003000c00083cd0011000e0018007021a00140974007800e000406e801b003a003c00180010026030c008801f2a3e03ec08840118002) (ReplayFast.packedGroup 0 0x64001800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36191 : (runProg 6 (evenMask 217) (s36191,get4 s36191 0) p36191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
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
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h80 h86 h91 h96 h104 h106 h109 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36191 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,Z6861,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z4465 u32 32) u96 96),(R (R (R Z7677 u64 64) u104 104) u128 128),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z5261,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,(R Z5783 u106 106),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z169 68),Z3620,(R Z7071 u80 80),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R Z4778 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1881 53),Z5412,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2749 117),Z6138,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3830,(R (R Z7264 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1235,(R Z4872 u78 78),Z1235,Z1235⟩,⟨(R u121 Z2125 121),(R Z5551 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),Z6394,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z609,Z4257,(R (R (R Z7460 u64 64) u80 80) u128 128),Z609⟩,⟨Z1418,(R Z5012 u106 106),Z1418,Z1418⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z5640 u32 32) u96 96),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3087,(R Z6673 u46 46),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3454,(R Z6917 u80 80),(R u65 Z22 65)⟩,⟨(R u86 Z908 86),Z4543,(R (R Z7732 u64 64) u128 128),(R u86 Z908 86)⟩,⟨Z1735,(R Z5313 u91 91),Z1735,Z1735⟩,⟨Z2678,(R Z5826 u109 109),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z213 65),Z3684,(R (R Z7117 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u86 Z1126 86),(R (R Z4809 u78 78) u91 91),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z1948 u46 46),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2785 117),Z6214,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z446,Z3873,(R Z7328 u46 46),Z446⟩,⟨Z1289,(R Z4893 u78 78),Z1289,Z1289⟩,⟨(R u47 Z2202 47),(R (R Z5592 u32 32) u96 96),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u121 Z2942 121),(R Z6470 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z660,(R (R (R Z4317 u32 32) u91 91) u96 96),(R (R Z7500 u64 64) u128 128),Z660⟩,⟨Z1459,(R Z5033 u109 109),Z1459,Z1459⟩,⟨(R u47 Z2414 47),(R Z5669 u106 106),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6730 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3503,(R Z6978 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),Z4611,(R Z7797 u104 104),(R u4 Z973 4)⟩,⟨Z1797,(R (R Z5350 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2707,Z5866,Z2707,Z2707⟩⟩,⟨⟨Z303,Z3729,(R (R Z7157 u64 64) u128 128),Z303⟩,⟨Z1158,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1158,Z1158⟩,⟨Z1977,(R Z5480 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2833 117),(R Z6272 u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z518,(R Z3976 u78 78),(R (R Z7384 u46 46) u104 104),Z518⟩,⟨Z1325,(R Z4957 u91 91),Z1325,Z1325⟩,⟨(R Z2241 u111 111),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2974 121),(R (R Z6531 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u47 Z715 47),Z4406,(R Z7574 u46 46),(R u47 Z715 47)⟩,⟨Z1499,(R (R Z5195 u32 32) u96 96),Z1499,Z1499⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R Z5712 u106 106),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨(R Z3208 u128 128),Z6765,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3574,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u68 Z1012 68),(R (R Z4736 u78 78) u91 91),(R (R Z7848 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),Z5384,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),Z6038,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,Z3780,(R (R Z7196 u80 80) u104 104),Z334⟩,⟨Z1180,(R Z4853 u78 78),Z1180,Z1180⟩,⟨Z2033,(R (R Z5515 u32 32) u96 96),Z2033,Z2033⟩,⟨(R Z2883 u64 64),(R (R Z6326 u80 80) u104 104),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4034 u78 78),(R (R Z7430 u46 46) u80 80),(R u4 Z561 4)⟩,⟨Z1347,(R (R (R Z4983 u32 32) u96 96) u109 109),Z1347,Z1347⟩,⟨Z2278,(R (R Z5624 u32 32) u96 96),Z2278,Z2278⟩,⟨(R u57 Z3015 57),(R (R Z6598 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z4442 u32 32) u96 96),(R (R (R Z7629 u46 46) u64 64) u128 128),(R (R Z754 u80 80) u111 111)⟩,⟨Z1568,Z5234,Z1568,Z1568⟩,⟨Z2582,Z5735,Z2582,Z2582⟩,⟨Z3337,(R Z6791 u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R (R Z6877 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z879,Z4478,(R Z7691 u104 104),Z879⟩,⟨(R u65 Z1698 65),(R Z5274 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,(R Z5789 u109 109),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z173 68),Z3637,(R Z7077 u80 80),(R u68 Z173 68)⟩,⟨(R u86 Z1108 86),(R (R Z4789 u78 78) u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u117 Z1900 117),(R Z5424 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2753,(R Z6156 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z398 1),Z3839,(R (R Z7279 u46 46) u104 104),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R (R Z4877 u78 78) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2145,(R Z5560 u109 109),Z2145,Z2145⟩,⟨(R u121 Z2930 121),Z6406,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z637,Z4266,(R (R (R Z7467 u64 64) u80 80) u128 128),Z637⟩,⟨Z1436,(R Z5019 u106 106),Z1436,Z1436⟩,⟨(R u47 Z2402 47),(R (R Z5644 u32 32) u96 96),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3094,(R (R Z6685 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3470,(R Z6934 u80 80),(R u65 Z26 65)⟩,⟨Z935,(R Z4567 u106 106),(R (R Z7753 u64 64) u128 128),Z935⟩,⟨(R Z1760 u106 106),(R Z5325 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2684,(R Z5837 u109 109),Z2684,Z2684⟩⟩,⟨⟨Z225,Z3692,(R Z7124 u46 46),Z225⟩,⟨Z1130,(R Z4815 u78 78),Z1130,Z1130⟩,⟨Z1957,(R (R Z5454 u91 91) u106 106),Z1957,Z1957⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6230 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z464,Z3877,Z7343,Z464⟩,⟨Z1300,(R Z4898 u78 78),Z1300,Z1300⟩,⟨Z2217,(R (R Z5596 u32 32) u96 96),Z2217,Z2217⟩,⟨Z2946,(R (R Z6490 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z669,(R Z4333 u91 91),(R Z7518 u46 46),Z669⟩,⟨Z1471,Z5041,Z1471,Z1471⟩,⟨(R u47 Z2418 47),Z5687,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3158,Z6736,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3540,(R (R Z6991 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R Z4638 u109 109),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u4 Z982 4)⟩,⟨Z1805,Z5364,Z1805,Z1805⟩,⟨Z2714,(R (R Z5950 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨Z311,Z3735,(R Z7168 u46 46),Z311⟩,⟨Z1164,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1164,Z1164⟩,⟨Z1990,(R Z5494 u91 91),Z1990,Z1990⟩,⟨(R u117 Z2843 117),(R Z6280 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z540 u91 91),(R Z3988 u78 78),(R Z7399 u80 80),(R Z540 u91 91)⟩,⟨Z1330,(R (R Z4966 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2246,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2246,Z2246⟩,⟨(R u121 Z2981 121),(R Z6546 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z719,(R (R Z4426 u32 32) u96 96),Z7580,Z719⟩,⟨Z1510,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1510,Z1510⟩,⟨Z2507,(R Z5717 u109 109),Z2507,Z2507⟩,⟨Z3255,Z6772,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3581,Z7048,(R u4 Z157 4)⟩,⟨Z1018,(R (R Z4741 u78 78) u106 106),Z1018,Z1018⟩,⟨(R u4 Z1837 4),Z5389,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R Z6078 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3787,Z7220,(R u4 Z341 4)⟩,⟨Z1192,(R Z4857 u78 78),Z1192,Z1192⟩,⟨Z2042,(R (R Z5519 u32 32) u96 96),Z2042,Z2042⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R (R Z6345 u64 64) u80 80) u128 128),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4069 u32 32) u96 96),(R (R Z7438 u80 80) u104 104),(R u68 Z574 68)⟩,⟨Z1355,(R (R Z4987 u32 32) u96 96),Z1355,Z1355⟩,⟨(R Z2290 u106 106),(R (R (R Z5628 u32 32) u96 96) u109 109),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3036 121),Z6622,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4446 u32 32) u96 96),(R Z7648 u46 46),(R Z779 u32 32)⟩,⟨Z1572,(R (R Z5238 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2602,(R (R Z5753 u106 106) u109 109),Z2602,Z2602⟩,⟨Z3352,Z6821,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3425,Z6901,(R u1 Z13 1)⟩,⟨(R Z890 u22 22),Z4502,(R (R Z7696 u64 64) u128 128),(R Z890 u22 22)⟩,⟨Z1712,Z5282,Z1712,Z1712⟩,⟨Z2666,Z5799,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z180 1),Z3644,Z7087,(R u1 Z180 1)⟩,⟨(R u86 Z1116 86),(R (R Z4799 u78 78) u91 91),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u117 Z1913 117),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2758 53),(R Z6174 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3858,(R Z7295 u80 80),(R u65 Z422 65)⟩,⟨Z1256,(R Z4883 u78 78),Z1256,Z1256⟩,⟨(R Z2161 u46 46),Z5575,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2934 121),(R Z6426 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4290,(R (R Z7477 u80 80) u104 104),(R (R Z648 u78 78) u109 109)⟩,⟨(R Z1444 u91 91),Z5024,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u47 Z2406 47),(R (R Z5648 u32 32) u96 96),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3101 u128 128),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R (R Z6942 u46 46) u80 80),(R u65 Z31 65)⟩,⟨Z950,(R Z4579 u106 106),(R (R (R Z7765 u46 46) u64 64) u128 128),Z950⟩,⟨(R Z1764 u106 106),(R (R Z5341 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2697,Z5852,Z2697,Z2697⟩⟩,⟨⟨(R Z251 u22 22),Z3710,(R Z7133 u46 46),(R Z251 u22 22)⟩,⟨Z1137,(R Z4823 u78 78),Z1137,Z1137⟩,⟨Z1969,(R Z5459 u91 91),Z1969,Z1969⟩,⟨(R u53 Z2809 53),Z6238,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3881,(R Z7358 u46 46),(R Z490 u106 106)⟩,⟨Z1311,(R (R Z4924 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2225,(R (R (R Z5600 u32 32) u96 96) u109 109),Z2225,Z2225⟩,⟨(R u57 Z2950 57),Z6498,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z707,(R Z4368 u91 91),(R Z7542 u46 46),Z707⟩,⟨Z1476,Z5048,Z1476,Z1476⟩,⟨(R u47 Z2425 47),Z5695,(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6742 u104 104),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3547,Z7009,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),Z4674,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u4 Z989 4)⟩,⟨Z1815,Z5371,Z1815,Z1815⟩,⟨Z2718,Z5986,Z2718,Z2718⟩⟩,⟨⟨Z321,Z3741,Z7179,Z321⟩,⟨Z1172,(R (R Z4841 u78 78) u109 109),Z1172,Z1172⟩,⟨Z2022,(R Z5505 u91 91),Z2022,Z2022⟩,⟨(R u117 Z2847 117),(R Z6294 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z3999 u32 32) u78 78) u96 96),(R (R (R Z7410 u64 64) u80 80) u128 128),(R Z545 u91 91)⟩,⟨Z1336,(R Z4971 u109 109),Z1336,Z1336⟩,⟨Z2259,(R (R (R Z5616 u32 32) u96 96) u106 106),Z2259,Z2259⟩,⟨(R u57 Z3001 57),(R (R Z6565 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u47 Z723 47),(R (R (R Z4431 u32 32) u96 96) u106 106),Z7597,(R u47 Z723 47)⟩,⟨(R u86 Z1535 86),(R Z5215 u91 91),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5721,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z6778 u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3586,Z7056,(R u68 Z161 68)⟩,⟨(R u53 Z1039 53),(R Z4746 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1854 68),Z5398,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),Z6106,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3801,(R Z7234 u46 46),(R u4 Z351 4)⟩,⟨(R u86 Z1209 86),(R (R Z4862 u78 78) u106 106),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2052,Z5533,Z2052,Z2052⟩,⟨(R (R Z2910 u104 104) u128 128),Z6354,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4206,(R (R (R Z7443 u64 64) u80 80) u128 128),(R u68 Z587 68)⟩,⟨Z1367,Z5001,Z1367,Z1367⟩,⟨(R Z2294 u106 106),(R (R Z5632 u32 32) u96 96),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3062,Z6634,Z3062,Z3062⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4453 u32 32) u96 96),(R Z7661 u104 104),(R Z783 u32 32)⟩,⟨Z1595,(R (R Z5242 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2609,(R (R Z5767 u106 106) u109 109),Z2609,Z2609⟩,⟨Z3359,(R Z6833 u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,Z6908,(R u1 Z17 1)⟩,⟨Z899,(R Z4522 u109 109),(R Z7718 u104 104),Z899⟩,⟨Z1723,Z5297,Z1723,Z1723⟩,⟨Z2671,Z5814,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z206 65),Z3671,Z7096,(R u65 Z206 65)⟩,⟨(R u86 Z1122 86),(R (R Z4804 u78 78) u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1931,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1931,Z1931⟩,⟨(R u117 Z2781 117),Z6194,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3862,(R (R Z7301 u80 80) u104 104),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z4889 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2193,(R (R (R Z5588 u32 32) u96 96) u106 106),Z2193,Z2193⟩,⟨(R u121 Z2938 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z654,Z4302,(R (R (R Z7488 u64 64) u80 80) u128 128),Z654⟩,⟨Z1448,Z5028,Z1448,Z1448⟩,⟨(R u47 Z2410 47),(R (R Z5652 u32 32) u96 96),(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3105,Z6715,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R Z6965 u104 104),Z35⟩,⟨(R Z967 u91 91),Z4600,(R Z7787 u46 46),(R Z967 u91 91)⟩,⟨Z1788,(R (R Z5345 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2703,Z5861,Z2703,Z2703⟩⟩,⟨⟨(R Z276 u78 78),Z3719,(R (R Z7144 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1153,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1153,Z1153⟩,⟨(R Z1973 u104 104),(R (R Z5473 u91 91) u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2819 53),Z6254,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z512,Z3886,(R Z7371 u104 104),Z512⟩,⟨Z1316,Z4950,Z1316,Z1316⟩,⟨(R Z2237 u111 111),(R (R Z5604 u32 32) u96 96),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2954 57),(R Z6519 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z711,(R (R Z4372 u32 32) u96 96),(R (R (R Z7556 u64 64) u104 104) u128 128),Z711⟩,⟨Z1487,Z5054,Z1487,Z1487⟩,⟨(R u47 Z2463 47),Z5702,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3204,(R Z6749 u80 80),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3563,(R Z7018 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),Z4708,(R (R (R (R Z7839 u46 46) u64 64) u104 104) u128 128),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),(R Z5379 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),(R Z6016 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z329,Z3763,(R Z7188 u80 80),Z329⟩,⟨Z1176,(R (R Z4849 u78 78) u106 106),Z1176,Z1176⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R (R Z5511 u32 32) u96 96) u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2865,(R Z6310 u80 80),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z554 4),(R Z4014 u78 78),(R Z7421 u80 80),(R u4 Z554 4)⟩,⟨Z1340,(R (R Z4979 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2273,(R (R Z5620 u32 32) u96 96),Z2273,Z2273⟩,⟨(R u57 Z3011 57),(R Z6578 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z743,(R (R (R Z4437 u32 32) u96 96) u109 109),(R (R Z7617 u64 64) u128 128),Z743⟩,⟨Z1564,(R (R Z5222 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2560,(R Z5726 u109 109),Z2560,Z2560⟩,⟨Z3323,(R Z6782 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3594,(R Z7062 u104 104),(R u68 Z165 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4750 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1871,Z5407,Z1871,Z1871⟩,⟨(R u117 Z2744 117),Z6125,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3823,Z7246,(R u68 Z366 68)⟩,⟨Z1218,(R (R Z4867 u78 78) u106 106),Z1218,Z1218⟩,⟨(R u57 Z2086 57),Z5538,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2917 57),Z6370,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z602,Z4234,(R (R (R Z7452 u64 64) u80 80) u128 128),Z602⟩,⟨Z1398,Z5008,Z1398,Z1398⟩,⟨(R Z2320 u46 46),(R (R Z5636 u32 32) u96 96),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3075 u64 64),(R Z6666 u104 104),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4459 u32 32) u96 96),Z7671,(R u1 Z817 1)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5246 u32 32) u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2623,(R Z5773 u106 106),Z2623,Z2623⟩,⟨Z3382,(R (R Z6847 u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R (R Z6862 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z859,(R (R Z4466 u32 32) u96 96),(R (R Z7681 u64 64) u128 128),Z859⟩,⟨(R u65 Z1689 65),Z5263,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R Z5785 u106 106),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z170 68),Z3632,(R Z7072 u80 80),(R u68 Z170 68)⟩,⟨(R u86 Z1103 86),(R (R Z4784 u78 78) u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u53 Z1885 53),Z5414,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2750 117),(R Z6146 u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3833,(R Z7268 u46 46),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R Z4874 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2131 u106 106) u109 109),Z5555,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2927 57),(R (R Z6398 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z615,(R (R Z4261 u32 32) u96 96),(R Z7461 u80 80),Z615⟩,⟨(R Z1419 u32 32),(R (R Z5013 u106 106) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z5641 u32 32) u96 96),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3088,(R Z6674 u46 46),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3456,Z6921,(R u65 Z23 65)⟩,⟨Z914,Z4550,(R (R Z7740 u64 64) u128 128),Z914⟩,⟨Z1736,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1736,Z1736⟩,⟨Z2679,(R Z5831 u109 109),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z214 65),Z3689,Z7118,(R u65 Z214 65)⟩,⟨(R u86 Z1127 86),(R (R Z4812 u78 78) u91 91),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z1949 u46 46),(R Z5445 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6218 u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z459,Z3874,(R (R Z7331 u64 64) u128 128),Z459⟩,⟨Z1294,(R Z4894 u78 78),Z1294,Z1294⟩,⟨(R u47 Z2207 47),(R (R Z5593 u32 32) u96 96),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2943 121),Z6474,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z663,(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7508 u46 46),Z663⟩,⟨Z1464,(R Z5035 u109 109),Z1464,Z1464⟩,⟨(R u47 Z2415 47),Z5678,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6732,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3505,(R (R Z6981 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),Z4612,(R Z7799 u46 46),(R u4 Z976 4)⟩,⟨Z1799,(R (R Z5351 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2709,Z5867,Z2709,Z2709⟩⟩,⟨⟨Z304,Z3730,(R (R (R Z7162 u64 64) u104 104) u128 128),Z304⟩,⟨Z1160,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1160,Z1160⟩,⟨(R u47 Z1982 47),(R (R Z5487 u91 91) u109 109),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2834 117),Z6273,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z523,(R Z3982 u78 78),(R (R (R Z7387 u64 64) u104 104) u128 128),Z523⟩,⟨Z1326,(R (R Z4958 u91 91) u109 109),Z1326,Z1326⟩,⟨Z2242,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z2242,Z2242⟩,⟨(R u121 Z2976 121),(R (R Z6532 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z716,Z4418,Z7576,Z716⟩,⟨Z1500,Z5201,Z1500,Z1500⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R Z5714 u106 106),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3209,Z6767,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3575,(R (R Z7036 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z4738 u32 32) u78 78) u96 96),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),Z5386,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),(R Z6042 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3782,(R Z7197 u80 80),(R u4 Z335 4)⟩,⟨Z1181,(R Z4854 u78 78),Z1181,Z1181⟩,⟨Z2036,(R (R Z5516 u32 32) u96 96),Z2036,Z2036⟩,⟨(R Z2884 u64 64),(R (R Z6334 u46 46) u80 80),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4038 u78 78),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u4 Z563 4)⟩,⟨Z1349,(R (R Z4984 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2285,(R (R (R Z5625 u32 32) u96 96) u109 109),Z2285,Z2285⟩,⟨(R u121 Z3026 121),(R (R Z6600 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z4443 u32 32) u96 96),(R (R Z7632 u64 64) u128 128),(R (R Z755 u80 80) u111 111)⟩,⟨Z1569,(R (R Z5235 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2583,Z5737,Z2583,Z2583⟩,⟨Z3339,(R (R (R Z6792 u64 64) u80 80) u128 128),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3420,(R (R (R Z6880 u46 46) u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R Z885 u22 22),Z4490,Z7692,(R Z885 u22 22)⟩,⟨(R u65 Z1700 65),(R Z5277 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,(R Z5792 u109 109),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z174 68),Z3639,(R (R Z7078 u46 46) u80 80),(R u68 Z174 68)⟩,⟨(R u86 Z1110 86),(R Z4792 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 Z1903 117),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2754 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3840,(R (R (R Z7282 u64 64) u104 104) u128 128),(R u65 Z415 65)⟩,⟨(R u57 Z1251 57),(R (R Z4879 u78 78) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2151,(R Z5562 u109 109),Z2151,Z2151⟩,⟨(R u121 Z2931 121),Z6410,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z639,(R Z4275 u106 106),(R (R Z7468 u80 80) u104 104),Z639⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5020 u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u47 Z2403 47),(R (R Z5645 u32 32) u96 96),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3098,(R (R Z6686 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3471,(R Z6935 u80 80),(R u65 Z28 65)⟩,⟨Z938,(R Z4570 u106 106),(R (R Z7755 u46 46) u104 104),Z938⟩,⟨Z1761,(R (R Z5327 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2690,Z5842,Z2690,Z2690⟩⟩,⟨⟨Z228,Z3696,(R (R Z7127 u64 64) u128 128),Z228⟩,⟨Z1132,(R Z4819 u78 78),Z1132,Z1132⟩,⟨Z1959,(R Z5455 u91 91),Z1959,Z1959⟩,⟨Z2806,(R (R Z6232 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z469,Z3878,(R Z7349 u46 46),Z469⟩,⟨Z1302,(R Z4900 u78 78),Z1302,Z1302⟩,⟨Z2219,(R (R Z5597 u32 32) u96 96),Z2219,Z2219⟩,⟨(R u57 Z2947 57),(R (R Z6491 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4340 u91 91) u109 109),(R (R Z7521 u64 64) u128 128),(R Z677 u46 46)⟩,⟨Z1472,Z5042,Z1472,Z1472⟩,⟨(R u47 Z2419 47),Z5692,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6737,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3543,(R (R Z7000 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R Z4646 u109 109),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z984 4)⟩,⟨Z1808,Z5367,Z1808,Z1808⟩,⟨Z2715,Z5958,Z2715,Z2715⟩⟩,⟨⟨Z315,Z3737,(R (R (R Z7169 u46 46) u64 64) u128 128),Z315⟩,⟨Z1165,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1165,Z1165⟩,⟨(R u47 Z1995 47),(R Z5497 u91 91),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2844 117),Z6286,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z541,(R Z3993 u78 78),(R Z7400 u80 80),Z541⟩,⟨Z1331,Z4968,Z1331,Z1331⟩,⟨Z2248,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2248,Z2248⟩,⟨(R Z2998 u106 106),(R Z6554 u46 46),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4428 u32 32) u96 96),Z7586,(R u47 Z720 47)⟩,⟨Z1519,(R Z5211 u91 91),Z1519,Z1519⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5718,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z6773 u104 104),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3582,(R Z7049 u46 46),(R u4 Z158 4)⟩,⟨Z1023,(R Z4742 u78 78),Z1023,Z1023⟩,⟨(R u4 Z1838 4),(R Z5390 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),(R Z6085 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3789,(R Z7223 u46 46),(R u4 Z345 4)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4858 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2044,(R (R Z5520 u32 32) u96 96),Z2044,Z2044⟩,⟨(R Z2907 u128 128),(R (R (R Z6346 u64 64) u80 80) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4071 u32 32) u96 96),(R Z7439 u80 80),(R u68 Z580 68)⟩,⟨Z1358,(R (R Z4988 u32 32) u96 96),Z1358,Z1358⟩,⟨(R Z2291 u106 106),(R (R (R Z5629 u32 32) u96 96) u109 109),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3037 121),Z6623,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z780,(R (R Z4448 u32 32) u96 96),(R (R Z7651 u64 64) u128 128),Z780⟩,⟨Z1573,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1573,Z1573⟩,⟨Z2606,(R Z5754 u106 106),Z2606,Z2606⟩,⟨Z3353,(R Z6823 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3427,(R Z6902 u80 80),(R u1 Z14 1)⟩,⟨(R u86 Z891 86),Z4510,(R (R Z7704 u64 64) u128 128),(R u86 Z891 86)⟩,⟨Z1717,Z5283,Z1717,Z1717⟩,⟨Z2667,Z5801,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z186 1),Z3645,(R Z7089 u104 104),(R u1 Z186 1)⟩,⟨(R u86 Z1117 86),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1924,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1924,Z1924⟩,⟨(R u53 Z2759 53),Z6182,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3859,(R Z7296 u80 80),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R Z4884 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2162 u46 46),Z5583,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2935 121),Z6430,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4291,(R (R (R (R Z7478 u64 64) u80 80) u104 104) u128 128),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5025,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u47 Z2407 47),(R (R Z5649 u32 32) u96 96),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3102,(R (R (R Z6700 u46 46) u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R (R (R Z6945 u64 64) u80 80) u128 128),(R u65 Z32 65)⟩,⟨Z956,(R Z4586 u106 106),(R (R Z7768 u64 64) u128 128),Z956⟩,⟨Z1765,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1765,Z1765⟩,⟨Z2698,Z5854,Z2698,Z2698⟩⟩,⟨⟨(R Z254 u22 22),Z3712,Z7135,(R Z254 u22 22)⟩,⟨Z1141,(R Z4825 u78 78),Z1141,Z1141⟩,⟨Z1970,(R (R Z5464 u91 91) u106 106),Z1970,Z1970⟩,⟨(R u53 Z2810 53),Z6242,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3882,(R (R Z7361 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1312,(R (R Z4939 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2230,(R (R Z5601 u32 32) u96 96),Z2230,Z2230⟩,⟨(R u57 Z2951 57),(R Z6510 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z708,(R (R Z4369 u32 32) u96 96),(R (R Z7545 u64 64) u128 128),Z708⟩,⟨Z1479,Z5051,Z1479,Z1479⟩,⟨Z2454,Z5698,Z2454,Z2454⟩,⟨(R Z3183 u46 46),(R Z6744 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3548,(R Z7010 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),Z4676,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z990 4)⟩,⟨Z1816,Z5372,Z1816,Z1816⟩,⟨(R u53 Z2721 53),Z5990,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z322,Z3750,(R Z7184 u46 46),Z322⟩,⟨Z1173,(R Z4842 u78 78),Z1173,Z1173⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5506 u91 91),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u117 Z2848 117),(R Z6298 u80 80),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z546,(R Z4002 u78 78),(R Z7412 u80 80),Z546⟩,⟨Z1337,Z4972,Z1337,Z1337⟩,⟨Z2264,(R (R (R Z5617 u32 32) u96 96) u109 109),Z2264,Z2264⟩,⟨(R u57 Z3002 57),(R (R Z6566 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u47 Z724 47),(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z7601 u46 46),(R u47 Z724 47)⟩,⟨(R u86 Z1544 86),(R Z5218 u91 91),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5722,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3263 u111 111),(R Z6779 u80 80),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3589,Z7057,(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4747 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1859 68),Z5403,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),(R Z6110 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3803,(R (R Z7237 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u86 Z1211 86),(R (R Z4863 u78 78) u106 106),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2053,(R Z5534 u109 109),Z2053,Z2053⟩,⟨(R (R Z2911 u104 104) u128 128),Z6358,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4214 u106 106),(R Z7444 u80 80),(R u68 Z592 68)⟩,⟨Z1394,Z5003,Z1394,Z1394⟩,⟨(R u47 Z2308 47),(R (R Z5633 u32 32) u96 96),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3072,(R (R Z6650 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4454 u32 32) u96 96),(R Z7663 u46 46),(R Z784 u32 32)⟩,⟨Z1599,(R (R Z5243 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2610,(R Z5768 u106 106),Z2610,Z2610⟩,⟨Z3372,(R (R Z6838 u64 64) u128 128),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3445,Z6910,(R u1 Z18 1)⟩,⟨(R u86 Z901 86),Z4526,(R (R (R Z7722 u64 64) u104 104) u128 128),(R u86 Z901 86)⟩,⟨Z1726,Z5303,Z1726,Z1726⟩,⟨Z2672,Z5815,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z207 65),Z3675,Z7098,(R u65 Z207 65)⟩,⟨(R u86 Z1123 86),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1937,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1937,Z1937⟩,⟨(R u117 Z2782 117),Z6206,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3863,(R Z7302 u80 80),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z4890 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2194 47),(R (R Z5589 u32 32) u96 96),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2939 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z655,Z4303,Z7490,Z655⟩,⟨Z1450,(R Z5029 u109 109),Z1450,Z1450⟩,⟨(R u47 Z2411 47),Z5657,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6716 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3496,(R Z6967 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z968 u91 91),Z4604,(R (R Z7790 u64 64) u128 128),(R Z968 u91 91)⟩,⟨Z1789,(R (R Z5346 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2704,Z5862,Z2704,Z2704⟩⟩,⟨⟨Z281,Z3725,Z7147,Z281⟩,⟨Z1154,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1154,Z1154⟩,⟨(R Z1974 u104 104),(R Z5476 u91 91),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2820 53),Z6258,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z514,Z3911,(R Z7373 u46 46),Z514⟩,⟨Z1317,Z4951,Z1317,Z1317⟩,⟨(R Z2238 u111 111),(R (R Z5605 u32 32) u96 96),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2955 57),(R Z6520 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u47 Z712 47),Z4373,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u47 Z712 47)⟩,⟨Z1495,Z5055,Z1495,Z1495⟩,⟨Z2472,Z5705,Z2472,Z2472⟩,⟨(R Z3205 u128 128),Z6757,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3566,(R (R Z7021 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u68 Z1006 68),Z4726,(R (R (R Z7842 u64 64) u104 104) u128 128),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),(R Z5380 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),Z6022,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z330,Z3775,(R Z7189 u80 80),Z330⟩,⟨Z1177,(R Z4850 u78 78),Z1177,Z1177⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5512 u32 32) u96 96),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2878,(R Z6314 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z555 4),(R Z4016 u78 78),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u4 Z555 4)⟩,⟨Z1342,(R (R Z4980 u32 32) u96 96),Z1342,Z1342⟩,⟨Z2274,(R (R Z5621 u32 32) u96 96),Z2274,Z2274⟩,⟨(R u57 Z3012 57),(R Z6588 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z745,(R (R (R Z4438 u32 32) u96 96) u109 109),(R (R Z7619 u46 46) u104 104),Z745⟩,⟨Z1565,(R Z5225 u106 106),Z1565,Z1565⟩,⟨Z2576,(R Z5728 u109 109),Z2576,Z2576⟩,⟨Z3327,(R Z6783 u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3595,(R Z7064 u46 46),(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),Z5408,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),Z6126,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3827,(R (R Z7247 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u86 Z1221 86),(R (R Z4868 u78 78) u109 109),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u57 Z2089 57),Z5540,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2918 57),(R Z6378 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z603,Z4238,(R (R Z7455 u80 80) u104 104),Z603⟩,⟨Z1403,Z5009,Z1403,Z1403⟩,⟨Z2388,(R (R Z5637 u32 32) u96 96),Z2388,Z2388⟩,⟨Z3076,(R (R (R Z6669 u64 64) u104 104) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4461 u32 32) u96 96),(R (R Z7672 u64 64) u128 128),(R u1 Z819 1)⟩,⟨(R Z1603 u96 96),Z5256,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2634,(R Z5776 u106 106),Z2634,Z2634⟩,⟨Z3384,(R Z6852 u46 46),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3415,(R (R Z6868 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z864,(R (R Z4468 u32 32) u96 96),(R (R (R Z7684 u46 46) u64 64) u128 128),Z864⟩,⟨(R u65 Z1692 65),Z5266,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z5786 u106 106),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z171 68),Z3633,(R Z7073 u80 80),(R u68 Z171 68)⟩,⟨(R u86 Z1104 86),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u53 Z1887 53),Z5416,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2751 117),(R Z6153 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3835,(R Z7274 u46 46),(R u1 Z395 1)⟩,⟨(R u57 Z1242 57),(R Z4875 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2138,Z5557,Z2138,Z2138⟩,⟨(R u57 Z2928 57),(R (R Z6400 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z620,(R (R Z4262 u32 32) u96 96),(R (R Z7462 u80 80) u104 104),Z620⟩,⟨(R Z1420 u32 32),(R Z5014 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z5642 u32 32) u96 96),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3092,(R Z6676 u46 46),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3458,Z6923,(R u65 Z24 65)⟩,⟨Z917,Z4552,(R Z7744 u46 46),Z917⟩,⟨Z1744,(R Z5318 u91 91),Z1744,Z1744⟩,⟨Z2681,(R Z5834 u109 109),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z218 65),Z3690,(R Z7122 u104 104),(R u65 Z218 65)⟩,⟨(R u86 Z1128 86),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z1950 u46 46),(R (R Z5446 u91 91) u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2787 117),(R Z6220 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z461,Z3875,(R Z7339 u46 46),Z461⟩,⟨Z1296,(R Z4895 u78 78),Z1296,Z1296⟩,⟨(R u47 Z2208 47),(R (R Z5594 u32 32) u96 96),(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R u121 Z2944 121),(R Z6480 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z664,(R (R (R Z4319 u32 32) u91 91) u96 96),(R (R Z7511 u64 64) u128 128),Z664⟩,⟨Z1469,Z5038,Z1469,Z1469⟩,⟨(R u47 Z2416 47),(R Z5682 u109 109),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6733 u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3538,Z6985,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),Z4620,Z7801,(R u4 Z978 4)⟩,⟨Z1802,Z5352,Z1802,Z1802⟩,⟨Z2710,Z5869,Z2710,Z2710⟩⟩,⟨⟨Z306,Z3732,Z7165,Z306⟩,⟨Z1161,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1161,Z1161⟩,⟨Z1984,(R Z5491 u91 91),Z1984,Z1984⟩,⟨(R u117 Z2835 117),Z6276,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z526,(R Z3984 u78 78),(R (R (R Z7394 u46 46) u64 64) u128 128),Z526⟩,⟨Z1328,(R Z4963 u91 91),Z1328,Z1328⟩,⟨Z2243,(R (R (R Z5610 u32 32) u96 96) u106 106),Z2243,Z2243⟩,⟨(R u121 Z2977 121),Z6534,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z717,(R (R Z4421 u32 32) u96 96),(R (R Z7577 u64 64) u128 128),Z717⟩,⟨Z1506,Z5202,Z1506,Z1506⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R Z5715 u106 106),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3211,Z6768,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3577,(R Z7038 u80 80),(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),(R Z4739 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),Z5387,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z6062,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3784,(R (R Z7198 u46 46) u80 80),(R u4 Z339 4)⟩,⟨Z1182,(R Z4855 u78 78),Z1182,Z1182⟩,⟨Z2038,(R (R Z5517 u32 32) u96 96),Z2038,Z2038⟩,⟨(R Z2885 u64 64),(R (R Z6336 u46 46) u80 80),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4046 u78 78),(R Z7434 u80 80),(R u4 Z564 4)⟩,⟨Z1352,(R (R Z4985 u32 32) u96 96),Z1352,Z1352⟩,⟨Z2287,(R (R (R Z5626 u32 32) u96 96) u109 109),Z2287,Z2287⟩,⟨(R u121 Z3027 121),(R Z6606 u104 104),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z4444 u32 32) u96 96),Z7641,(R (R Z756 u80 80) u111 111)⟩,⟨Z1570,(R (R Z5236 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2585,Z5745,Z2585,Z2585⟩,⟨Z3341,(R Z6800 u104 104),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3422,(R (R Z6883 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R Z887 u22 22),Z4494,(R Z7693 u46 46),(R Z887 u22 22)⟩,⟨(R u65 Z1703 65),Z5280,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,(R Z5793 u109 109),Z2663,Z2663⟩⟩,⟨⟨Z175,Z3641,(R Z7080 u80 80),Z175⟩,⟨(R u86 Z1113 86),(R Z4793 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u117 Z1907 117),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3841,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),(R (R Z4880 u78 78) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2157 u46 46),(R Z5565 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2932 121),Z6414,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4278,(R (R (R Z7473 u64 64) u80 80) u128 128),(R Z646 u78 78)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5021 u109 109),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u47 Z2404 47),(R (R Z5646 u32 32) u96 96),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R Z3099 u128 128),(R (R Z6688 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,(R Z6937 u80 80),(R u65 Z29 65)⟩,⟨Z940,(R Z4574 u106 106),(R (R (R Z7758 u64 64) u104 104) u128 128),Z940⟩,⟨(R Z1762 u106 106),Z5331,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2693,Z5844,Z2693,Z2693⟩⟩,⟨⟨(R Z249 u22 22),Z3707,Z7128,(R Z249 u22 22)⟩,⟨Z1134,(R Z4820 u78 78),Z1134,Z1134⟩,⟨Z1967,(R (R Z5456 u91 91) u109 109),Z1967,Z1967⟩,⟨(R u53 Z2807 53),(R Z6234 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3879,(R (R Z7352 u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1305,(R Z4902 u78 78),Z1305,Z1305⟩,⟨Z2223,(R (R (R Z5598 u32 32) u96 96) u106 106),Z2223,Z2223⟩,⟨(R u57 Z2948 57),(R (R Z6492 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z705,(R Z4354 u91 91),(R Z7525 u104 104),Z705⟩,⟨Z1473,Z5044,Z1473,Z1473⟩,⟨(R u47 Z2420 47),Z5693,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨(R Z3180 u64 64),Z6738,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3545,(R Z7005 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),Z4651,(R (R Z7817 u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z1813,Z5369,Z1813,Z1813⟩,⟨Z2716,(R Z5970 u80 80),Z2716,Z2716⟩⟩,⟨⟨Z316,Z3738,(R (R Z7172 u64 64) u128 128),Z316⟩,⟨Z1166,(R Z4838 u78 78),Z1166,Z1166⟩,⟨Z2000,(R Z5498 u91 91),Z2000,Z2000⟩,⟨(R u117 Z2845 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R Z7405 u80 80) u104 104),(R Z543 u91 91)⟩,⟨Z1334,(R Z4969 u106 106),Z1334,Z1334⟩,⟨Z2254,(R (R (R Z5614 u32 32) u96 96) u106 106),Z2254,Z2254⟩,⟨Z2999,(R Z6556 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u47 Z721 47),(R (R (R Z4429 u32 32) u96 96) u106 106),(R (R Z7587 u64 64) u128 128),(R u47 Z721 47)⟩,⟨(R u86 Z1531 86),(R Z5213 u91 91),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5719,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3259 u128 128),(R Z6775 u46 46),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3583,(R (R Z7052 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u53 Z1036 53),(R (R Z4743 u78 78) u109 109),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1848 68),(R Z5393 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3792,(R (R Z7226 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R Z1207 u32 32),(R (R (R Z4860 u78 78) u106 106) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2046,Z5526,Z2046,Z2046⟩,⟨(R Z2908 u104 104),(R (R (R Z6348 u64 64) u80 80) u128 128),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4202 u32 32) u96 96),(R (R Z7440 u46 46) u80 80),(R u68 Z581 68)⟩,⟨Z1363,(R (R Z4989 u32 32) u96 96),Z1363,Z1363⟩,⟨(R Z2292 u106 106),(R (R (R Z5630 u32 32) u96 96) u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3039 121),(R (R Z6626 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z781 u32 32),(R (R Z4449 u32 32) u96 96),(R Z7656 u46 46),(R Z781 u32 32)⟩,⟨Z1593,(R (R Z5240 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2607,(R Z5758 u106 106),Z2607,Z2607⟩,⟨Z3355,(R (R Z6828 u64 64) u128 128),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3428,Z6904,(R u1 Z15 1)⟩,⟨(R u86 Z895 86),(R Z4514 u106 106),(R (R Z7711 u64 64) u128 128),(R u86 Z895 86)⟩,⟨Z1718,(R Z5288 u109 109),Z1718,Z1718⟩,⟨Z2668,Z5805,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z188 1),Z3647,(R Z7091 u46 46),(R u1 Z188 1)⟩,⟨(R u86 Z1118 86),(R (R Z4801 u78 78) u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1925,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1925,Z1925⟩,⟨(R u53 Z2761 53),Z6186,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3860,(R Z7297 u80 80),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z4885 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z5585,Z2189,Z2189⟩,⟨(R u121 Z2936 121),(R Z6436 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4294,(R (R (R Z7482 u64 64) u80 80) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1446 u96 96),Z5026,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u47 Z2408 47),(R (R Z5650 u32 32) u96 96),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R Z3103 u128 128),(R (R Z6710 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,(R (R Z6958 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R Z964 u91 91),Z4596,(R Z7782 u104 104),(R Z964 u91 91)⟩,⟨Z1782,(R (R Z5343 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2700,Z5856,Z2700,Z2700⟩⟩,⟨⟨(R u86 Z264 86),Z3713,(R (R Z7136 u64 64) u128 128),(R u86 Z264 86)⟩,⟨Z1146,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1146,Z1146⟩,⟨(R Z1971 u104 104),(R (R Z5466 u91 91) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2817 53),Z6246,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3883,(R Z7366 u46 46),(R (R Z492 u78 78) u106 106)⟩,⟨Z1313,Z4941,Z1313,Z1313⟩,⟨Z2235,(R (R Z5602 u32 32) u96 96),Z2235,Z2235⟩,⟨(R u57 Z2952 57),Z6513,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u47 Z709 47),(R (R Z4370 u32 32) u96 96),(R (R Z7551 u64 64) u128 128),(R u47 Z709 47)⟩,⟨Z1481,Z5052,Z1481,Z1481⟩,⟨(R u47 Z2459 47),Z5699,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6746,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3550,Z7014,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),Z4683,(R (R Z7832 u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z1817,(R Z5373 u106 106),Z1817,Z1817⟩,⟨(R u53 Z2722 53),(R Z6006 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z327,Z3756,Z7186,Z327⟩,⟨Z1174,(R Z4845 u78 78),Z1174,Z1174⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5509 u32 32) u96 96),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2857,(R Z6302 u80 80),Z2857,Z2857⟩⟩,⟨⟨(R u4 Z548 4),(R Z4008 u78 78),(R Z7416 u80 80),(R u4 Z548 4)⟩,⟨Z1338,Z4973,Z1338,Z1338⟩,⟨Z2267,(R (R Z5618 u32 32) u96 96),Z2267,Z2267⟩,⟨(R u57 Z3003 57),(R (R Z6567 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u47 Z725 47),(R (R Z4433 u32 32) u96 96),(R Z7608 u46 46),(R u47 Z725 47)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5219 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5724,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3317,(R Z6780 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3591,Z7058,(R u68 Z163 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4748 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1860 68),Z5404,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),Z6114,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3806,(R Z7242 u104 104),(R u4 Z353 4)⟩,⟨(R u86 Z1212 86),(R (R Z4864 u78 78) u106 106),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2055,Z5535,Z2055,Z2055⟩,⟨(R u57 Z2914 57),Z6362,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z595 u80 80),Z4218,(R (R Z7449 u46 46) u80 80),(R Z595 u80 80)⟩,⟨Z1396,Z5005,Z1396,Z1396⟩,⟨(R u47 Z2310 47),(R (R Z5634 u32 32) u96 96),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R Z3073 u64 64),(R (R Z6652 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z811,(R (R Z4457 u32 32) u96 96),Z7665,Z811⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5244 u32 32) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2611,(R Z5769 u106 106),Z2611,Z2611⟩,⟨Z3373,(R Z6844 u46 46),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3446,(R Z6913 u46 46),(R u65 Z20 65)⟩,⟨(R u86 Z903 86),Z4532,(R (R Z7726 u64 64) u128 128),(R u86 Z903 86)⟩,⟨Z1729,Z5305,Z1729,Z1729⟩,⟨Z2673,(R Z5822 u109 109),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z208 65),Z3677,(R (R Z7106 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u86 Z1124 86),(R (R Z4807 u78 78) u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z1945 u46 46),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6210 u104 104),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z436,Z3866,(R (R Z7303 u46 46) u80 80),Z436⟩,⟨(R Z1282 u91 91),(R Z4891 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u47 Z2196 47),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2940 121),Z6454,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z657,Z4309,Z7492,Z657⟩,⟨Z1453,(R Z5031 u109 109),Z1453,Z1453⟩,⟨(R u47 Z2412 47),Z5661,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6719,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3498,(R (R Z6970 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z969 u91 91),Z4606,(R (R (R Z7793 u46 46) u64 64) u128 128),(R Z969 u91 91)⟩,⟨Z1790,(R (R Z5348 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2705,Z5863,Z2705,Z2705⟩⟩,⟨⟨Z301,Z3726,Z7150,Z301⟩,⟨Z1155,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z1155,Z1155⟩,⟨Z1975,(R Z5477 u91 91),Z1975,Z1975⟩,⟨(R u53 Z2821 53),Z6260,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z515,(R (R Z3922 u32 32) u96 96),Z7375,Z515⟩,⟨Z1319,(R (R (R Z4953 u32 32) u91 91) u96 96),Z1319,Z1319⟩,⟨Z2239,(R (R Z5606 u32 32) u96 96),Z2239,Z2239⟩,⟨(R u57 Z2956 57),(R (R Z6529 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z713,Z4397,(R (R Z7566 u64 64) u128 128),Z713⟩,⟨Z1497,Z5056,Z1497,Z1497⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5708 u106 106),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3206 u128 128),(R (R Z6763 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3569,(R (R (R Z7026 u64 64) u104 104) u128 128),(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),Z4727,(R Z7844 u46 46),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),(R Z5381 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),(R (R Z6026 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z332,Z3776,(R Z7191 u80 80),Z332⟩,⟨Z1178,(R (R Z4851 u78 78) u109 109),Z1178,Z1178⟩,⟨(R Z2029 u111 111),(R (R (R Z5513 u32 32) u96 96) u109 109),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2880 u64 64),(R Z6316 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4023 u78 78),(R Z7423 u80 80),(R u4 Z557 4)⟩,⟨Z1343,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1343,Z1343⟩,⟨Z2275,(R (R Z5622 u32 32) u96 96),Z2275,Z2275⟩,⟨(R u57 Z3013 57),Z6594,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z748,(R (R (R Z4440 u32 32) u96 96) u109 109),(R (R (R Z7622 u64 64) u104 104) u128 128),Z748⟩,⟨Z1566,Z5228,Z1566,Z1566⟩,⟨Z2579,(R Z5731 u109 109),Z2579,Z2579⟩,⟨Z3331,(R (R Z6787 u80 80) u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3596,(R (R Z7067 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),(R Z4773 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1877 53),Z5409,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2747 117),Z6130,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z384 u80 80) u104 104),Z3828,(R Z7253 u46 46),(R (R Z384 u80 80) u104 104)⟩,⟨(R u86 Z1224 86),(R Z4869 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u57 Z2095 57),(R Z5544 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),Z6382,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z606,Z4242,(R Z7456 u80 80),Z606⟩,⟨Z1404,Z5010,Z1404,Z1404⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z5638 u32 32) u96 96),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3078 u64 64),(R (R (R Z6670 u64 64) u104 104) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4462 u32 32) u96 96),(R (R Z7674 u46 46) u104 104),(R u65 Z840 65)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5258 u106 106),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2635,(R Z5779 u106 106),Z2635,Z2635⟩,⟨Z3385,(R (R Z6855 u64 64) u128 128),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R (R (R Z6873 u64 64) u104 104) u128 128),(R u1 Z8 1)⟩,⟨Z873,(R Z4474 u106 106),(R (R Z7687 u64 64) u128 128),Z873⟩,⟨(R u65 Z1694 65),(R Z5270 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,(R Z5787 u106 106),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z172 68),Z3635,(R (R Z7076 u80 80) u104 104),(R u68 Z172 68)⟩,⟨(R u86 Z1105 86),(R Z4788 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u53 Z1888 53),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2752 117),(R Z6154 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3837,(R (R Z7277 u64 64) u128 128),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R (R Z4876 u78 78) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2140,(R Z5559 u109 109),Z2140,Z2140⟩,⟨(R u57 Z2929 57),Z6402,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z621,(R (R Z4263 u32 32) u96 96),(R (R Z7464 u46 46) u80 80),Z621⟩,⟨Z1435,(R Z5017 u106 106),Z1435,Z1435⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z5643 u32 32) u96 96),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3093,Z6682,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3469,(R (R Z6931 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z924,(R Z4554 u106 106),(R (R Z7747 u64 64) u128 128),Z924⟩,⟨Z1750,(R (R Z5319 u91 91) u109 109),Z1750,Z1750⟩,⟨Z2683,(R Z5836 u109 109),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z219 65),Z3691,Z7123,(R u65 Z219 65)⟩,⟨Z1129,(R Z4814 u78 78),Z1129,Z1129⟩,⟨Z1955,(R Z5451 u91 91),Z1955,Z1955⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6226,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z462,Z3876,(R (R Z7342 u64 64) u128 128),Z462⟩,⟨Z1299,(R Z4897 u78 78),Z1299,Z1299⟩,⟨Z2213,(R (R Z5595 u32 32) u96 96),Z2213,Z2213⟩,⟨(R u121 Z2945 121),(R (R Z6489 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z666,(R Z4328 u91 91),(R Z7516 u104 104),Z666⟩,⟨Z1470,Z5039,Z1470,Z1470⟩,⟨(R u47 Z2417 47),(R Z5683 u109 109),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6734,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3539,(R Z6986 u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R Z4622 u109 109),(R Z7806 u104 104),(R u4 Z980 4)⟩,⟨Z1803,(R Z5363 u106 106),Z1803,Z1803⟩,⟨Z2713,Z5915,Z2713,Z2713⟩⟩,⟨⟨Z307,Z3733,(R (R Z7166 u64 64) u128 128),Z307⟩,⟨Z1163,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1163,Z1163⟩,⟨(R u47 Z1986 47),(R Z5493 u91 91),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2836 117),(R Z6278 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z532,(R Z3985 u78 78),(R (R Z7397 u64 64) u128 128),Z532⟩,⟨Z1329,(R Z4965 u91 91),Z1329,Z1329⟩,⟨Z2245,(R (R (R Z5611 u32 32) u96 96) u106 106),Z2245,Z2245⟩,⟨(R u121 Z2979 121),Z6542,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u47 Z718 47),(R (R Z4422 u32 32) u96 96),Z7579,(R u47 Z718 47)⟩,⟨Z1507,(R Z5208 u91 91),Z1507,Z1507⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z5716 u106 106),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨(R Z3233 u64 64),Z6769,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3579,Z7042,(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R Z4740 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),Z5388,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),(R Z6077 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3786,(R (R (R Z7201 u64 64) u80 80) u128 128),(R u4 Z340 4)⟩,⟨Z1189,(R Z4856 u78 78),Z1189,Z1189⟩,⟨Z2040,(R (R Z5518 u32 32) u96 96),Z2040,Z2040⟩,⟨Z2892,(R Z6342 u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z566 4),(R Z4048 u78 78),(R Z7435 u80 80),(R u4 Z566 4)⟩,⟨Z1353,(R (R Z4986 u32 32) u96 96),Z1353,Z1353⟩,⟨(R Z2289 u106 106),(R (R (R Z5627 u32 32) u96 96) u109 109),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3028 121),Z6610,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z762,(R (R Z4445 u32 32) u96 96),(R (R Z7642 u64 64) u128 128),Z762⟩,⟨Z1571,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1571,Z1571⟩,⟨Z2600,Z5751,Z2600,Z2600⟩,⟨Z3351,(R (R Z6817 u64 64) u128 128),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3424,(R (R Z6900 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z888,Z4498,Z7695,Z888⟩,⟨Z1706,Z5281,Z1706,Z1706⟩,⟨Z2665,(R Z5795 u109 109),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z176 1),Z3642,(R (R (R Z7081 u64 64) u80 80) u128 128),(R u1 Z176 1)⟩,⟨(R u86 Z1114 86),(R Z4794 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u117 Z1909 117),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2756 53),Z6170,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3854,(R (R Z7292 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),(R (R Z4882 u78 78) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2159 u46 46),Z5571,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2933 121),(R Z6425 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4282 u109 109),(R (R (R Z7475 u46 46) u80 80) u104 104),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1443 u91 91) u96 96),Z5022,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u47 Z2405 47),(R (R Z5647 u32 32) u96 96),(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨(R Z3100 u128 128),(R (R (R Z6697 u46 46) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3475,(R (R Z6940 u80 80) u104 104),(R u65 Z30 65)⟩,⟨Z947,(R Z4578 u106 106),(R (R Z7762 u64 64) u128 128),Z947⟩,⟨(R Z1763 u106 106),(R (R Z5340 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2694,Z5847,Z2694,Z2694⟩⟩,⟨⟨Z250,Z3708,(R Z7131 u104 104),Z250⟩,⟨Z1135,(R Z4822 u78 78),Z1135,Z1135⟩,⟨Z1968,(R Z5457 u91 91),Z1968,Z1968⟩,⟨(R u53 Z2808 53),(R Z6236 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3880,Z7353,(R (R Z488 u78 78) u106 106)⟩,⟨Z1310,(R Z4903 u78 78),Z1310,Z1310⟩,⟨Z2224,(R (R Z5599 u32 32) u96 96),Z2224,Z2224⟩,⟨(R u57 Z2949 57),Z6494,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z706,(R Z4366 u91 91),(R (R Z7530 u64 64) u128 128),Z706⟩,⟨Z1474,Z5046,Z1474,Z1474⟩,⟨(R u47 Z2421 47),Z5694,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6740,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3546,(R (R Z7008 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),Z4663,(R Z7821 u104 104),(R u4 Z987 4)⟩,⟨Z1814,Z5370,Z1814,Z1814⟩,⟨Z2717,Z5974,Z2717,Z2717⟩⟩,⟨⟨Z317,Z3739,(R Z7173 u80 80),Z317⟩,⟨Z1169,(R (R Z4839 u78 78) u106 106),Z1169,Z1169⟩,⟨Z2016,(R Z5503 u91 91),Z2016,Z2016⟩,⟨(R u117 Z2846 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z7407 u46 46) u80 80),(R Z544 u91 91)⟩,⟨Z1335,Z4970,Z1335,Z1335⟩,⟨Z2258,(R (R (R Z5615 u32 32) u96 96) u106 106),Z2258,Z2258⟩,⟨(R u57 Z3000 57),Z6562,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z722,(R (R (R Z4430 u32 32) u96 96) u106 106),(R (R Z7596 u64 64) u128 128),Z722⟩,⟨Z1533,(R (R Z5214 u91 91) u109 109),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5720,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R (R Z3260 u111 111) u128 128),Z6777,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3585,(R Z7053 u80 80),(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R Z4744 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),(R Z5395 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3795,Z7227,(R u4 Z347 4)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z4861 u78 78) u106 106),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2047,Z5530,Z2047,Z2047⟩,⟨(R (R Z2909 u104 104) u128 128),Z6350,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4204 u32 32) u96 96),(R Z7442 u80 80),(R u68 Z586 68)⟩,⟨Z1364,(R (R Z4990 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2293,(R (R (R Z5631 u32 32) u96 96) u109 109),Z2293,Z2293⟩,⟨Z3052,(R (R Z6628 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4450 u32 32) u96 96),(R (R Z7659 u64 64) u128 128),(R Z782 u32 32)⟩,⟨Z1594,(R (R Z5241 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2608,(R Z5760 u106 106),Z2608,Z2608⟩,⟨Z3357,Z6829,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3430,Z6906,(R u1 Z16 1)⟩,⟨(R u86 Z897 86),Z4520,(R Z7712 u104 104),(R u86 Z897 86)⟩,⟨Z1720,(R Z5291 u109 109),Z1720,Z1720⟩,⟨Z2669,Z5813,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z202 65),Z3651,(R (R Z7094 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u86 Z1119 86),(R (R Z4802 u78 78) u91 91),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1928,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1928,Z1928⟩,⟨(R u117 Z2780 117),Z6190,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3861,(R Z7298 u80 80),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z4888 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2191,(R (R Z5587 u32 32) u96 96),Z2191,Z2191⟩,⟨(R u121 Z2937 121),Z6442,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z653,Z4298,(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),Z653⟩,⟨Z1447,Z5027,Z1447,Z1447⟩,⟨(R u47 Z2409 47),(R (R Z5651 u32 32) u96 96),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R Z3104 u128 128),Z6714,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z6964,(R u65 Z34 65)⟩,⟨Z966,Z4599,(R (R (R Z7786 u64 64) u104 104) u128 128),Z966⟩,⟨Z1787,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1787,Z1787⟩,⟨Z2701,Z5859,Z2701,Z2701⟩⟩,⟨⟨(R u86 Z270 86),Z3718,(R Z7141 u46 46),(R u86 Z270 86)⟩,⟨Z1151,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1151,Z1151⟩,⟨(R Z1972 u104 104),(R (R Z5470 u91 91) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2818 53),Z6250,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z493,Z3884,(R (R Z7369 u64 64) u128 128),Z493⟩,⟨Z1315,Z4948,Z1315,Z1315⟩,⟨(R Z2236 u111 111),(R (R Z5603 u32 32) u96 96),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2953 57),(R Z6517 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z710,(R (R Z4371 u32 32) u96 96),(R (R Z7553 u46 46) u104 104),Z710⟩,⟨Z1485,Z5053,Z1485,Z1485⟩,⟨(R u47 Z2461 47),Z5700,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3203,(R (R Z6747 u64 64) u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3555,(R (R Z7015 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),Z4694,(R (R (R Z7836 u64 64) u104 104) u128 128),(R u68 Z1002 68)⟩,⟨Z1818,(R Z5376 u106 106),Z1818,Z1818⟩,⟨(R u53 Z2723 53),(R Z6014 u46 46),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z328,Z3762,(R (R Z7187 u64 64) u128 128),Z328⟩,⟨Z1175,(R Z4846 u78 78),Z1175,Z1175⟩,⟨(R Z2026 u104 104),(R (R Z5510 u32 32) u96 96),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2859,(R Z6306 u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4011 u78 78) u106 106),(R (R Z7419 u46 46) u80 80),(R u4 Z551 4)⟩,⟨Z1339,Z4975,Z1339,Z1339⟩,⟨Z2268,(R (R Z5619 u32 32) u96 96),Z2268,Z2268⟩,⟨(R u57 Z3010 57),(R (R Z6568 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z742,(R (R Z4435 u32 32) u96 96),Z7610,Z742⟩,⟨Z1553,(R Z5220 u91 91),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5725 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3321,(R Z6781 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3593,Z7059,(R u68 Z164 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4749 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1864 68),Z5405,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),Z6118,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3808,(R Z7244 u46 46),(R u68 Z361 68)⟩,⟨Z1215,(R (R Z4865 u78 78) u106 106),Z1215,Z1215⟩,⟨Z2056,Z5536,Z2056,Z2056⟩,⟨(R u57 Z2916 57),Z6366,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z599,(R Z4222 u109 109),(R Z7451 u80 80),Z599⟩,⟨Z1397,Z5007,Z1397,Z1397⟩,⟨Z2313,(R (R Z5635 u32 32) u96 96),Z2313,Z2313⟩,⟨(R Z3074 u64 64),(R Z6654 u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4458 u32 32) u96 96),(R (R Z7666 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5245 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2613,(R Z5771 u106 106),Z2613,Z2613⟩,⟨Z3375,Z6846,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R (R Z6916 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z905,Z4542,(R (R (R Z7729 u46 46) u64 64) u128 128),Z905⟩,⟨Z1734,Z5310,Z1734,Z1734⟩,⟨Z2677,(R Z5823 u109 109),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z212 65),Z3679,Z7107,(R u65 Z212 65)⟩,⟨(R u86 Z1125 86),(R (R Z4808 u78 78) u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z1946 u46 46),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2784 117),Z6213,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z440,Z3868,(R (R (R Z7306 u64 64) u80 80) u128 128),Z440⟩,⟨Z1288,(R Z4892 u78 78),Z1288,Z1288⟩,⟨Z2198,(R (R Z5591 u32 32) u96 96),Z2198,Z2198⟩,⟨(R u121 Z2941 121),Z6458,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z658,Z4310,(R Z7497 u46 46),Z658⟩,⟨Z1455,(R Z5032 u109 109),Z1455,Z1455⟩,⟨(R u47 Z2413 47),Z5662,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6725 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3501,(R Z6976 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,Z4610,(R (R Z7796 u64 64) u128 128),Z970⟩,⟨Z1796,(R (R Z5349 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2706,Z5865,Z2706,Z2706⟩⟩,⟨⟨Z302,Z3727,(R (R Z7151 u64 64) u128 128),Z302⟩,⟨Z1157,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1157,Z1157⟩,⟨(R Z1976 u104 104),(R Z5478 u91 91),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2822 53),(R Z6270 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z517,(R Z3975 u78 78),(R (R Z7382 u64 64) u128 128),Z517⟩,⟨Z1322,(R Z4955 u91 91),Z1322,Z1322⟩,⟨(R Z2240 u111 111),(R (R Z5607 u32 32) u96 96),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2973 121),(R (R Z6530 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u47 Z714 47),Z4405,Z7567,(R u47 Z714 47)⟩,⟨Z1498,(R Z5193 u91 91),Z1498,Z1498⟩,⟨(R (R (R Z2502 u80 80) u104 104) u111 111),(R Z5711 u106 106),(R (R (R Z2502 u80 80) u104 104) u111 111),(R (R (R Z2502 u80 80) u104 104) u111 111)⟩,⟨(R Z3207 u128 128),(R Z6764 u80 80),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3572,(R (R Z7030 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u68 Z1010 68),(R Z4734 u78 78),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),(R Z5382 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R (R Z6028 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z333,Z3778,(R Z7193 u80 80),Z333⟩,⟨Z1179,(R Z4852 u78 78),Z1179,Z1179⟩,⟨Z2032,(R (R Z5514 u32 32) u96 96),Z2032,Z2032⟩,⟨(R Z2881 u64 64),(R Z6322 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4030 u78 78),(R (R Z7428 u80 80) u104 104),(R u4 Z560 4)⟩,⟨Z1346,(R (R Z4982 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2276,(R (R Z5623 u32 32) u96 96),Z2276,Z2276⟩,⟨(R u57 Z3014 57),(R (R Z6597 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z4441 u32 32) u96 96),(R (R Z7626 u64 64) u128 128),(R (R Z753 u80 80) u111 111)⟩,⟨Z1567,Z5233,Z1567,Z1567⟩,⟨Z2581,Z5732,Z2581,Z2581⟩,⟨Z3335,(R (R Z6789 u46 46) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3613,(R Z7070 u80 80),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R Z4775 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),Z5411,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),Z6134,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z387,Z3829,(R (R Z7256 u64 64) u128 128),Z387⟩,⟨(R Z1233 u96 96),(R Z4871 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2123 121),(R Z5548 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),(R Z6388 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z608,Z4250,(R (R Z7457 u46 46) u80 80),Z608⟩,⟨(R Z1415 u32 32),Z5011,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z5639 u32 32) u96 96),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3086,(R (R (R Z6672 u64 64) u104 104) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4464 u32 32) u96 96),(R Z7676 u104 104),(R u65 Z845 65)⟩,⟨Z1659,Z5259,Z1659,Z1659⟩,⟨Z2639,(R Z5780 u106 106),Z2639,Z2639⟩,⟨Z3386,(R Z6857 u104 104),Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36191 ok36191)
