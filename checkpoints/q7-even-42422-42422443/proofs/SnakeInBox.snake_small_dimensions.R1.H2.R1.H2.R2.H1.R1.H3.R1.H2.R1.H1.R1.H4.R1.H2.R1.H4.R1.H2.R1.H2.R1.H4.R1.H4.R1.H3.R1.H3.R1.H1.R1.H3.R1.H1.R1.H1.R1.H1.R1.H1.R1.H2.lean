import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33425 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 10625473221738958618640) (lf 1144016568389681180) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 140200551768223) (lf 113263388508236) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500755045) (lf 7674692292762348781588) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2885902347) (lf 3457393) (lf 2885902347) (lf 2885902347)) (node (lf 3154485291) (lf 8855247890182446678046) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 1080977167783460942) (lf 14564335817) (lf 14564335817)) (node (lf 7584211023) (lf 104463939911706) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027202705) (lf 1089580) (lf 14027202705) (lf 14027202705)) (node (lf 62125695688745) (lf 16912449580) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901350691461164236816) (lf 6051198665889813790732) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980549861) (lf 103365904662576) (lf 16980549861) (lf 16980549861))) (node (node (lf 32437673631771) (lf 1080977169192976462) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 12080283700) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 7969687072256372719630) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3162383))) (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 1080976068271767580) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 136353267253326) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835915945) (lf 6936669408524805292054) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 136350046027806) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 9298276019115222040654) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 7231916398394055458848) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 1026919680013271092) (lf 14161240211) (lf 14161240211)) (node (lf 11289668610479358230546) (lf 7896044228741662457902) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 8265082710607389065360) (lf 7969687071156861091852) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13872496542763149099064) (lf 104466221613116) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 18143888236557) (lf 1117019160485757030) (lf 18143888236557) (lf 18143888236557)) (node (lf 11584834534455803985946) (lf 1080962874132299828) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 23220338714) (lf 96766553096206) (lf 23220338714) (lf 23220338714)) (lf 3375389))) (node (node (node (lf 122887) (lf 3391835) (lf 122887) (lf 122887)) (node (lf 88859811084653856798556166) (lf 139646433132572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 138552827412566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 108861718052886) (lf 892971) (lf 892971))) (node (node (lf 113809185431691) (lf 98964972404764) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941189316623) (lf 1134993975838146590) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523139655) (lf 1144040757645852756) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789224625) (lf 107762877497376) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256777031044749778950) (lf 13690830855) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 33538930286613) (lf 9150503890549486485550) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486623764) (lf 7305703363693911605260) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1711436585663037500) (lf 7674737355146901635140) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 18144022454287) (lf 927828389891653660) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548349) (lf 117660227125306) (lf 1548349) (lf 1548349)) (node (lf 15101272225) (lf 7969669061156398088212) (lf 15101272225) (lf 15101272225)) (lf 3260711))) (node (node (node (lf 1384583) (lf 3506533) (lf 1384583) (lf 1384583)) (node (lf 3825541157) (lf 1135039055815114780) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 139653412798566) (lf 5436416071) (lf 5436416071)) (node (lf 7584194605) (lf 90170288537626) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957263) (lf 139647037456412) (lf 5435957263) (lf 5435957263)) (node (lf 96218744414351) (lf 1144009971319816236) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071971074416656526) (lf 9372026976508780085344) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1728691) (lf 1343524) (lf 1728691) (lf 1728691))) (node (node (lf 3825410069) (lf 15301640197) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 9371909855430677545006) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118761685827734) (lf 127552744914956) (lf 118761685827734) (lf 118761685827734)) (node (lf 3227907) (lf 118760544075846) (lf 3227907) (lf 3227907))) (node (node (lf 105014166282383) (lf 11677319196) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 9298086856935755857978) (lf 1564735) (lf 1564735)) (node (lf 1099008066820014244) (lf 7969714097152671875092) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3309881)))) (node (node (node (node (lf 286731) (lf 3440973) (lf 286731) (lf 286731)) (node (lf 123705863954585) (lf 14362001436) (lf 123705863954585) (lf 123705863954585)) (node (lf 13356277955) (lf 125358016593996) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 103364025614356) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624254603) (lf 3424627) (lf 13624254603) (lf 13624254603)) (node (lf 3154468899) (lf 837756397747126302) (lf 3154468899) (lf 3154468899)) (node (lf 5302231115) (lf 8486466157483194499150) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 107762474844186) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 11678031918) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849705) (lf 1144027563506122796) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709085573321) (lf 7674512144379207122956) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 107763951239216) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080595987) (lf 1144027563506122757) (lf 2080595987) (lf 2080595987)) (node (lf 12416622745) (lf 126455917625396) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 6936696425724523053070) (lf 123709622509721) (lf 123709622509721)) (lf 3326223))) (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 113255335444508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112713432342723) (lf 15033172052) (lf 112713432342723) (lf 112713432342723)) (node (lf 136904835899593) (lf 6936696430122569564182) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 79174300680324) (lf 3473789) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538124849165) (lf 918821191039942686) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124497688531337228) (lf 1080981565829988436) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129856913489) (lf 6936804522011184791584) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801187861) (lf 1144013269854748677) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 9371783754641110941742) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609772716176) (lf 6936696424625011425292) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 136904835801273) (lf 108864268189756) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537051025421) (lf 1144040758250029158) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559979) (lf 9371909858729212428340) (lf 105016045559979) (lf 105016045559979)) (node (lf 16980385997) (lf 104463134605326) (lf 16980385997) (lf 16980385997)) (lf 3490079))) (node (node (node (lf 1171591) (lf 3539291) (lf 1171591) (lf 1171591)) (node (lf 15503532199) (lf 1117010363385823260) (lf 15503532199) (lf 15503532199)) (node (lf 127007486189767) (lf 131956428636256) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545496010794) (lf 1228822) (lf 1630363545496010794) (lf 1630363545496010794))) (node (node (lf 113810124955787) (lf 229383) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637770711055) (lf 9371909846634584522782) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920481182758551566) (lf 1144050653250650196) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1085498367919390896) (lf 118757993938976) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14429659287) (lf 13825064967) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025196665124454420) (lf 8486430111093989425198) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 101164465455116) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 7969930296323065118788) (lf 2089087) (lf 2089087))) (node (node (lf 34636831121423) (lf 1035914782559158300) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064438813) (lf 131953878499386) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 6493947549655459119124) (lf 1876069) (lf 1876069)) (lf 3457325))) (node (node (node (lf 1384581) (lf 3457383) (lf 1384581) (lf 1384581)) (node (lf 7046897705) (lf 1144052852273938460) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 138555109113976) (lf 5973286981) (lf 5973286981)) (node (lf 8389501005) (lf 96767358402586) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288604689) (lf 10604290078) (lf 3288604689) (lf 3288604689)) (node (lf 131403384938639) (lf 12482723884) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 9372026979807314968678) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131109) (lf 96768163708966) (lf 8121131109) (lf 8121131109))) (node (node (lf 5973155865) (lf 15435874311) (lf 5973155865) (lf 5973155865)) (node (lf 12819308723) (lf 9298194936729743179822) (lf 12819308723) (lf 12819308723)) (node (lf 66526426882133) (lf 81373390077966) (lf 66526426882133) (lf 66526426882133)) (node (lf 3449251) (lf 8560262142076933308496) (lf 3449251) (lf 3449251))) (node (node (lf 105014031999119) (lf 12080021532) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216607263) (lf 1135009369000935482) (lf 69823216607263) (lf 69823216607263)) (node (lf 13208364209916567142438) (lf 6493992585651732906004) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3473723)))) (node (node (node (node (lf 548899) (lf 3457359) (lf 548899) (lf 548899)) (node (lf 123156108132496) (lf 16107044892) (lf 123156108132496) (lf 123156108132496)) (node (lf 14161600707) (lf 138552156323916) (lf 14161600707) (lf 14161600707)) (node (lf 108807751488355205487591464) (lf 108861583835156) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11476885643) (lf 3375481) (lf 11476885643) (lf 11476885643)) (node (lf 11745452195) (lf 112160789856286) (lf 11745452195) (lf 11745452195)) (node (lf 614411) (lf 9371909873022863589454) (lf 614411) (lf 614411)) (node (lf 16175194343) (lf 1261594) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 1080959577141149742) (lf 10134659219) (lf 10134659219)) (node (lf 131953275027600) (lf 1144031961552699436) (lf 131953275027600) (lf 131953275027600)) (node (lf 132505178595473) (lf 5903633720499123699724) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986798679) (lf 114361021104176) (lf 7986798679) (lf 7986798679))) (node (node (lf 102815008776339) (lf 136348368306260) (lf 102815008776339) (lf 102815008776339)) (node (lf 136901614280873) (lf 139650057355316) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930329) (lf 87970459942926) (lf 136904298930329) (lf 136904298930329)) (lf 3162391))) (node (node (node (lf 106501) (lf 3473751) (lf 106501) (lf 106501)) (node (lf 810740302977712260) (lf 1135020364117164060) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8412634141899923931268) (lf 16643981396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579048063176) (lf 87970996813846) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 90673421184014633310388236) (lf 8412643126002923978782) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027432133) (lf 1026943867054456916) (lf 14027432133) (lf 14027432133)) (node (lf 62129454063665) (lf 7674692299359418548256) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83572884127876) (lf 12483354682) (lf 83572884127876) (lf 83572884127876)) (node (lf 12550824099) (lf 117659421818926) (lf 12550824099) (lf 12550824099)) (node (lf 712787) (lf 87970325725196) (lf 712787) (lf 712787)) (node (lf 1121530463204868280) (lf 118759872987196) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 33537050976269) (lf 1144050653720461432) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399583387) (lf 9371981916323250487348) (lf 103916399583387) (lf 103916399583387)) (node (lf 2064588) (lf 108861181181966) (lf 2064588) (lf 2064588)) (lf 3244321))) (node (node (node (lf 204807) (lf 3440993) (lf 204807) (lf 204807)) (node (lf 15503581351) (lf 1080989262411497500) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044291) (lf 126459138850916) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958091) (lf 6936696432321592819738) (lf 1958091) (lf 1958091))) (node (node (lf 7600770206283894702214) (lf 9060384796) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155307) (lf 9371972897029367824414) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967751) (lf 9298194958719975735382) (lf 131405666967751) (lf 131405666967751)) (node (lf 958547) (lf 96768029491236) (lf 958547) (lf 958547))) (node (node (lf 14429708439) (lf 688135) (lf 14429708439) (lf 14429708439)) (node (lf 103916265447573) (lf 9371873826633658515502) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419007622332438) (lf 103363488743436) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 210015244632126) (lf 8560262135479863541828) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 34636696838159) (lf 1144001175226662940) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570810925) (lf 7600977394952135344186) (lf 68723570810925) (lf 68723570810925)) (node (lf 13134604257418382180388) (lf 7969687075554907602964) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3309873))) (node (node (node (lf 1646737) (lf 3391851) (lf 1646737) (lf 1646737)) (node (lf 15637749927) (lf 1080950779504066590) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 8855365009061525962828) (lf 7047159881) (lf 7047159881)) (node (lf 16980517101) (lf 7010609509406131847194) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715087) (lf 86870478979102) (lf 10805715087) (lf 10805715087)) (node (lf 8781442908838841073806) (lf 13825065004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434513) (lf 5460875833932270125068) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566549) (lf 104464745218086) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877015) (lf 16643981317) (lf 14563877015) (lf 14563877015)) (node (lf 12819308695) (lf 9298276001523035996206) (lf 12819308695) (lf 12819308695)) (node (lf 66526426865737) (lf 6936651389728249266190) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 1769560) (lf 3211529) (lf 3211529))) (node (node (lf 855771900802187406) (lf 1144013269854748700) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12819325087) (lf 9150548933142830039098) (lf 12819325087) (lf 12819325087)) (node (lf 128108608413863) (lf 6936723450620822208532) (lf 128108608413863) (lf 128108608413863)) (lf 3244351)))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 3422855203) (lf 927853678659469340) (lf 3422855203) (lf 3422855203)) (node (lf 46734412128323) (lf 123159127523406) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108608659625) (lf 118757188632596) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 24740957921293) (lf 3473785) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550758539) (lf 123155906297886) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 9371981930616901648462) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 6789149504627947126816) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 12080685108) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 1144050653250650156) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 6493947545257412608012) (lf 132505178579089) (lf 132505178579089)) (node (lf 13872496543863466164312) (lf 107764488110136) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102265185853586) (lf 1080989263820882020) (lf 102265185853586) (lf 102265185853586)) (node (lf 34638710399003) (lf 7896134304032744914996) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117012018962432152) (lf 91268994875406) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3293463))) (node (node (node (lf 1155205) (lf 3227993) (lf 1155205) (lf 1155205)) (node (lf 1026919682362613892) (lf 126450682986524) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1630279) (lf 125358687682646) (lf 1630279) (lf 1630279)) (node (lf 9150666052579047833768) (lf 103364159832086) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 81605370651179753903570950) (lf 3506559) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1433647) (lf 9371873817837565493278) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 1117018059967332436) (lf 13758931085) (lf 13758931085)) (node (lf 132507192074449) (lf 103364830920736) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 1026922978548154426) (lf 1237015) (lf 1237015)) (node (lf 31339638579237) (lf 131953073193006) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 6936723446222775697420) (lf 48933972369477) (lf 48933972369477)) (node (lf 1711436585663037500) (lf 108864402407486) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10478020865789331144716) (lf 783713199668314140) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 855787295844221082) (lf 9372080995515052818484) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 193520556769360) (lf 1163278) (lf 193520556769360) (lf 193520556769360)) (lf 3227941))) (node (node (node (lf 598041) (lf 3375461) (lf 598041) (lf 598041)) (node (lf 3288670247) (lf 1117019159478976540) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 139653278580836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 87971265249306) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 126452897726492) (lf 1187857) (lf 1187857)) (node (lf 131403519221927) (lf 9298275992726942973982) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532684431) (lf 9372026971011221946454) (lf 131405532684431) (lf 131405532684431)) (node (lf 679987) (lf 103365099356196) (lf 679987) (lf 679987))) (node (node (lf 2214797335) (lf 15033171973) (lf 2214797335) (lf 2214797335)) (node (lf 134702859460773) (lf 1144009971320127534) (lf 134702859460773) (lf 134702859460773)) (node (lf 118211661586583) (lf 108861046964236) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089150) (lf 114362497499206) (lf 2089150) (lf 2089150))) (node (node (lf 88521357615247) (lf 117653515894812) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685099188) (lf 927843783457488954) (lf 12685099188) (lf 12685099188)) (node (lf 1099008067021611204) (lf 6493974571253223391252) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3178809))) (node (node (node (lf 7379454317793767374980) (lf 3285391) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416589993) (lf 8855220868584682405918) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 9372026965513663807564) (lf 15638012103) (lf 15638012103)) (node (lf 16980484301) (lf 103364428267546) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456909) (lf 1035914784774340638) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 15301640236) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 78074720927756) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852433461) (lf 1359910) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416458905) (lf 16912449543) (lf 12416458905) (lf 12416458905)) (node (lf 104465954128022) (lf 8855274923874838855732) (lf 104465954128022) (lf 104465954128022)) (node (lf 103972048137830297584173128) (lf 82472901722126) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3326217)) (node (node (lf 18144022470681) (lf 102260219002908) (lf 18144022470681) (lf 18144022470681)) (node (lf 140200551866527) (lf 9298239979323086733370) (lf 140200551866527) (lf 140200551866527)) (node (lf 127558852591782) (lf 96766955749396) (lf 127558852591782) (lf 127558852591782)) (lf 3424579))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 90119) (lf 90119)) (node (lf 87046200935750735069642768) (lf 13690830876) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1144019321196232862) (lf 13690896460) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66528037642343) (lf 7969840197942238478356) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 3020251171) (lf 9150395795362336374814) (lf 3020251171) (lf 3020251171)) (node (lf 15638077641) (lf 1117005965339295822) (lf 15638077641) (lf 15638077641)) (node (lf 7584210991) (lf 104463939911706) (lf 7584210991) (lf 7584210991))) (node (node (lf 7674638256168252850316) (lf 1105964) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 62125695672361) (lf 17046683692) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573325) (lf 6493920523659648335884) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980549813) (lf 103365904662576) (lf 16980549813) (lf 16980549813))) (node (node (lf 2080612379) (lf 1080977169327194190) (lf 2080612379) (lf 2080612379)) (node (lf 1405154423310975000) (lf 117659824472116) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 103972048137830297449857048) (lf 84671925010446) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3211535))) (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 801734203301724323) (lf 1117004865827602460) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 97926090784102505085681668) (lf 138552290541646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136905372803301) (lf 7010456384819777716246) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350181) (lf 138549069316126) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124497688531386436) (lf 9372062995410194464846) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040714415) (lf 7305703374689027883040) (lf 16040714415) (lf 16040714415))) (node (node (lf 7748434236364146507923) (lf 1035926879268028468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482931) (lf 8855274920576303972398) (lf 1482931) (lf 1482931)) (node (lf 8855378520966094717072) (lf 84671790792716) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905641238745) (lf 8560145037491505184828) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537319477275) (lf 1135033558995271782) (lf 33537319477275) (lf 33537319477275)) (node (lf 11584825526706189451290) (lf 1116991671688134708) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 23220273178) (lf 103363622961166) (lf 23220273178) (lf 23220273178)) (lf 3440925))) (node (node (node (lf 188423) (lf 3440987) (lf 188423) (lf 188423)) (node (lf 10847144904496058220550) (lf 1026938369496236060) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217785703672605851654) (lf 139652339056726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 108861718052886) (lf 909387) (lf 909387))) (node (node (lf 96217938927759) (lf 98965106622492) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637904994319) (lf 1144001175227105310) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 1117024657037197396) (lf 44535523106831) (lf 44535523106831)) (node (lf 1085498367919587536) (lf 108862389141536) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118207768879251) (lf 13691314252) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638464533) (lf 9371864819434403758126) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308434414017740820) (lf 7674638245168773726220) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549821) (lf 108864805060676) (lf 16980549821) (lf 16980549821))) (node (node (lf 34636831121435) (lf 86867055984668) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064504365) (lf 123157785346106) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101206689) (lf 82473304375316) (lf 15101206689) (lf 15101206689)) (lf 3309863))) (node (node (node (lf 1646727) (lf 3359079) (lf 1646727) (lf 1646727)) (node (lf 7046766629) (lf 1144046255204073500) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 136355548954736) (lf 5973286983) (lf 5973286983)) (node (lf 8389501029) (lf 6936768489915630878746) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 810734803271188510) (lf 2214731789) (lf 2214731789)) (node (lf 105015105904783) (lf 12080021548) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071971074416623758) (lf 9371981942711529554020) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16376283314) (lf 127554355527716) (lf 16376283314) (lf 16376283314))) (node (node (lf 5972893717) (lf 15301910628) (lf 5972893717) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 8855446057362144362542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211594469526) (lf 6493920524759159963662) (lf 118211594469526) (lf 118211594469526)) (node (lf 3260675) (lf 1622086) (lf 3260675) (lf 3260675))) (node (node (lf 87421577519247) (lf 1080959575597105180) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576082975) (lf 9371873833230728282170) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731273252903) (lf 87970862596116) (lf 57731273252903) (lf 57731273252903)) (lf 3359035)))) (node (node (node (node (lf 548875) (lf 3457357) (lf 548875) (lf 548875)) (node (lf 123705863954577) (lf 15033171996) (lf 123705863954577) (lf 123705863954577)) (node (lf 13624713411) (lf 126457528238156) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227497) (lf 104463537258516) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403045515) (lf 3473779) (lf 10403045515) (lf 10403045515)) (node (lf 3959808043) (lf 8855274911780210950174) (lf 3959808043) (lf 3959808043)) (node (lf 630859) (lf 8855401038958056620110) (lf 630859) (lf 630859)) (node (lf 8523735119) (lf 114359544709146) (lf 8523735119) (lf 8523735119))) (node (node (lf 3422724115) (lf 11677319175) (lf 3422724115) (lf 3422724115)) (node (lf 132503030849681) (lf 131948912214060) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178595529) (lf 7969660049559096819724) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147479) (lf 108863462883376) (lf 8121147479) (lf 8121147479))) (node (node (lf 2080595979) (lf 1144027563976278094) (lf 2080595979) (lf 2080595979)) (node (lf 16711622837) (lf 131953475846196) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043081) (lf 7010483402019495477262) (lf 136903762043081) (lf 136903762043081)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 963883575726948380) (lf 125905424130211) (lf 125905424130211)) (node (lf 125907840311491) (lf 15301640276) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835899561) (lf 7010483406417541988374) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918813498284261508) (lf 3506557) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926403915789) (lf 8265060166213724373022) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432139) (lf 1117010363385823316) (lf 14027432139) (lf 14027432139)) (node (lf 62129856716849) (lf 101165807632416) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83417800140907063963435012) (lf 1144013269854748679) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1532083) (lf 112161863598126) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 7674566187574735667212) (lf 1728595) (lf 1728595)) (node (lf 136905574121688) (lf 108864268189756) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 18143888187405) (lf 1144046255673950320) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559963) (lf 8855464075059188760628) (lf 105016045559963) (lf 105016045559963)) (node (lf 16913268940) (lf 107761669537806) (lf 16913268940) (lf 16913268940)) (lf 3522847))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 1135024762163740700) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 136354475212896) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 127553416003606) (lf 1958125) (lf 1958125))) (node (node (lf 113811198697611) (lf 1105948) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957943850287122169894) (lf 8486529181489698734110) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920480632667160590) (lf 1144052852273938516) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1085498367650955440) (lf 1310752) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10671546515) (lf 13825531982) (lf 10671546515) (lf 10671546515)) (node (lf 93091568025198314593222676) (lf 8855364992568851546158) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104419557713788998) (lf 7010609501709550452748) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 210015244697710) (lf 114362363281476) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 17044242358287) (lf 1080950779503951900) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860077) (lf 136351925076026) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731139018789) (lf 6789095454835348815892) (lf 57731139018789) (lf 57731139018789)) (lf 3522861))) (node (node (node (lf 1646725) (lf 3506535) (lf 1646725) (lf 1646725)) (node (lf 11342766245) (lf 10603560990) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 139654620758136) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 6936804518712649908250) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436088337) (lf 10603446279) (lf 5436088337) (lf 5436088337)) (node (lf 131404458745999) (lf 1080966172666970156) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434573) (lf 9298276032309361573990) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131093) (lf 8560118003799113007142) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893333) (lf 16107044869) (lf 10268893333) (lf 10268893333)) (node (lf 12416606375) (lf 9371981913024715604014) (lf 12416606375) (lf 12416606375)) (node (lf 66526963769431) (lf 5682272792713718054926) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 118761215164496) (lf 3514795) (lf 3514795))) (node (node (lf 7010483411371519295630) (lf 98961684070428) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1432179320012783646) (lf 1144016568389894202) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 13208400242012120989734) (lf 7231862348601457147924) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3506491)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837821472912) (lf 16643981340) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161633475) (lf 139651667968076) (lf 14161633475) (lf 14161633475)) (node (lf 108807751488355205353373736) (lf 108861583835156) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624369291) (lf 3408249) (lf 13624369291) (lf 13624369291)) (node (lf 12550791339) (lf 113260301500446) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 8486511193479468286030) (lf 13893214411) (lf 13893214411)) (node (lf 17114734831) (lf 127553684439066) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403094675) (lf 1116988373152940039) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026295952) (lf 1144037459110920236) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085556937) (lf 82472767504396) (lf 123709085556937) (lf 123709085556937)) (node (lf 2039929) (lf 1441840) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776331) (lf 1026938371710943318) (lf 102815008776331) (lf 102815008776331)) (node (lf 136901614280857) (lf 8855355988668131672116) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117015867454570696) (lf 87970459942926) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3211543))) (node (node (node (lf 172037) (lf 3490135) (lf 172037) (lf 172037)) (node (lf 1026913085091496068) (lf 1144027563506122780) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1026930679425286276) (lf 16912449620) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579048063144) (lf 6789149499130388987926) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 43433863553039) (lf 3408255) (lf 43433863553039) (lf 43433863553039)) (node (lf 90673421238059478307651596) (lf 8486430102297896402974) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906513101) (lf 1080987063388209236) (lf 15906513101) (lf 15906513101)) (node (lf 13577312605488510992464) (lf 7969840204539308245024) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810731505810817156) (lf 918836587491065914) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824083) (lf 123156980039726) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 6789140486433576091660) (lf 14430134467) (lf 14430134467)) (node (lf 136904768684216) (lf 118759872987196) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10477894764999764770828) (lf 1144052852273938437) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015911276699) (lf 9298239976024551850036) (lf 105015911276699) (lf 105015911276699)) (node (lf 16913268940) (lf 114358739402766) (lf 16913268940) (lf 16913268940)) (lf 3277089))) (node (node (node (lf 204805) (lf 3473761) (lf 204805) (lf 204805)) (node (lf 8486285992611741450374) (lf 1117018059967332380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 131956697071716) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958059) (lf 7010483408616565243930) (lf 1958059) (lf 1958059))) (node (node (lf 7600842263877932630150) (lf 117656804573212) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524510351) (lf 8855473070163815612446) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858267791) (lf 9371981935014948159574) (lf 114912858267791) (lf 114912858267791)) (node (lf 958515) (lf 96768029491236) (lf 958515) (lf 958515))) (node (node (lf 7895918115861830975622) (lf 1106004) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859493557) (lf 1008901980485746734) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748167) (lf 103363488743436) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884563640382) (lf 118760409858116) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10551816850933027127318) (lf 360476) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 68723570810909) (lf 918836584202731578) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307766132901) (lf 84672327663636) (lf 130307766132901) (lf 130307766132901)) (lf 3309875))) (node (node (node (lf 1384601) (lf 3457387) (lf 1384601) (lf 1384601)) (node (lf 11879653541) (lf 1144001175226777630) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 1144026463994544204) (lf 13490512069) (lf 13490512069)) (node (lf 16175177933) (lf 7674692296060883664922) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456911) (lf 963857190736281630) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 688172) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418185) (lf 5903597691702104670220) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389566517) (lf 108862791794726) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780629) (lf 16644087928) (lf 10805780629) (lf 10805780629)) (node (lf 12819259543) (lf 9372080992216517935150) (lf 12819259543) (lf 12819259543)) (node (lf 66526426865689) (lf 7010438366023221690382) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 1900648) (lf 3227913) (lf 3227913))) (node (node (lf 855771900802154638) (lf 12482723868) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 17114325179) (lf 9298122885732774887482) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 91269397528596) (lf 131407143297191) (lf 131407143297191)) (lf 3309887)))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 112155823800348) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021443) (lf 125358150811726) (lf 55531042021443) (lf 55531042021443)) (node (lf 136905372803303) (lf 1212436) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42333143965709) (lf 3506553) (lf 42333143965709) (lf 42333143965709)) (node (lf 837765199679471754) (lf 125354929586206) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893197963) (lf 9150666037728258162766) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 6936723457217891975200) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 918833288956182580) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 98967723868206) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353737) (lf 6936669403027247153164) (lf 132506252353737) (lf 132506252353737)) (node (lf 13872496543863466164280) (lf 114361557975096) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 102265185853578) (lf 1117018060839911524) (lf 102265185853578) (lf 102265185853578)) (node (lf 34638576115755) (lf 8855364995867386429492) (lf 34638576115755) (lf 34638576115755)) (node (lf 9150593986187843141784) (lf 91268994875406) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3326231))) (node (node (node (lf 1220741) (lf 3277145) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 131948912214044) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 126458199326806) (lf 56630151028807) (lf 56630151028807)) (node (lf 9150666052578913616040) (lf 103364159832086) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 81605370723237347941498886) (lf 3539327) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189349415) (lf 963857187447930910) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906480269) (lf 1144039658134208596) (lf 15906480269) (lf 15906480269)) (node (lf 132507192074417) (lf 7969849211738563002400) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10256524826167014998022) (lf 1080966174076698682) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 31339638579221) (lf 136351119769646) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610181) (lf 91268860657676) (lf 64327403610181) (lf 64327403610181)) (node (lf 208915598835772) (lf 114361960628286) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 10478020867438799912972) (lf 837756396002066460) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 855787295844155546) (lf 112162668904506) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 193520556769312) (lf 127552879132686) (lf 193520556769312) (lf 193520556769312)) (lf 3309861))) (node (node (node (lf 79791760605869320014184452) (lf 3391845) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3825541159) (lf 1135033558256893980) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 131956831289446) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584194661) (lf 8560009910810986151962) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 136348368306204) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155279) (lf 9372080983420424912926) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074416656582) (lf 9298276023513268551766) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1666396741098422322) (lf 103365099356196) (lf 1666396741098422322) (lf 1666396741098422322))) (node (node (lf 3825410071) (lf 15033475168) (lf 3825410071) (lf 3825410071)) (node (lf 134702859460757) (lf 8855401021365870575662) (lf 134702859460757) (lf 134702859460757)) (node (lf 118761685926086) (lf 114358605185036) (lf 118761685926086) (lf 118761685926086)) (node (lf 17114710206) (lf 8560226107782356140102) (lf 17114710206) (lf 17114710206))) (node (node (lf 105014166282395) (lf 126450682658844) (lf 105014166282395) (lf 105014166282395)) (node (lf 138551150198964) (lf 7896134307331279798330) (lf 138551150198964) (lf 138551150198964)) (node (lf 1099008067021611172) (lf 6789122476433113088020) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3211577))) (node (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 15637815465) (lf 98966650126366) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 9372081008709192351820) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 7231979445490303877146) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 1134993976576671774) (lf 14026940557) (lf 14026940557)) (node (lf 26941189365801) (lf 15435874348) (lf 26941189365801) (lf 26941189365801)) (node (lf 101553310987325458780586000) (lf 78074720927756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980582645) (lf 8560118009296671146032) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563942553) (lf 16912539772) (lf 14563942553) (lf 14563942553)) (node (lf 101167016493206) (lf 9371783757939645825076) (lf 101167016493206) (lf 101167016493206)) (node (lf 103971162662587912732344344) (lf 5903651735997144842254) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3195149)) (node (node (lf 53328528793629) (lf 963872580610506780) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819226783) (lf 9372026955618059157562) (lf 12819226783) (lf 12819226783)) (node (lf 130857387475110) (lf 6936804515414115024916) (lf 130857387475110) (lf 130857387475110)) (lf 3195205))))) (node (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 10625756950164884619280) (lf 13825064988) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4765294659) (lf 117661435084876) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243881) (lf 103364025614356) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403029131) (lf 3359091) (lf 10403029131) (lf 10403029131)) (node (lf 3959791659) (lf 9371756724247253647390) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 1135020364117213262) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 107762474844186) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 125353251864620) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 112155823800364) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595533) (lf 6936642381429482881036) (lf 132505178595533) (lf 132505178595533)) (node (lf 16443547829) (lf 104465416306736) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946378259) (lf 1117005966212005966) (lf 1946378259) (lf 1946378259)) (node (lf 1405189058262794264) (lf 123157382692916) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123709622509769) (lf 84671925010446) (lf 123709622509769) (lf 123709622509769)) (lf 3244303))) (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 1135019264605519900) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 139651802185806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388489) (lf 84672461881366) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81000834017453136398098436) (lf 3416479) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 139648580960286) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386380) (lf 9372081009808703979598) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9372026984762097385646) (lf 7674638256163890004000) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1220629) (lf 1116991672560844852) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 9150422825756193669166) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906966672) (lf 84671790792716) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 136905641238713) (lf 8560172059089269456956) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944730714125) (lf 1144040758115811430) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584834533905444192282) (lf 1144013269855010868) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 190221015138330) (lf 7969849201842958352398) (lf 190221015138330) (lf 190221015138330)) (lf 3490077))) (node (node (node (lf 319495) (lf 3473755) (lf 319495) (lf 319495)) (node (lf 11745435815) (lf 1035945568885194780) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821732469624815622) (lf 125359358771296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 114359276273686) (lf 909355) (lf 909355))) (node (node (lf 113810124972175) (lf 229381) (lf 113810124972175) (lf 113810124972175)) (node (lf 61027123601455) (lf 8855401012569777553438) (lf 61027123601455) (lf 61027123601455)) (node (lf 12322920481182758551622) (lf 1144046255204073556) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1085498367919587504) (lf 114359947362336) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671562903) (lf 13825064965) (lf 10671562903) (lf 10671562903)) (node (lf 33538661720085) (lf 927837186387722286) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 96766418878476) (lf 1761367) (lf 1761367)) (node (lf 16980484285) (lf 8560181070686570725444) (lf 16980484285) (lf 16980484285))) (node (node (lf 18144022421519) (lf 963857187447488540) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064504349) (lf 125356808634426) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709622460577) (lf 82473304375316) (lf 123709622460577) (lf 123709622460577)) (lf 3375405))) (node (node (node (lf 1187973) (lf 3408231) (lf 1187973) (lf 1187973)) (node (lf 3825606697) (lf 1135043453861691420) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 138554572243056) (lf 7047028807) (lf 7047028807)) (node (lf 7315693645) (lf 7969786158045244817434) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 810734803405406238) (lf 3288473613) (lf 3288473613)) (node (lf 105015105872015) (lf 1080962874132037676) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071970524325265550) (lf 9298240002412830916708) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007157) (lf 6789194543922755797030) (lf 2007157) (lf 2007157))) (node (node (lf 3825475609) (lf 15435874309) (lf 3825475609) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 9150611976940543574062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 6936642382528994508814) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 127556637229126) (lf 3293443) (lf 3293443))) (node (node (lf 105014032031895) (lf 1116988373152940060) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216705583) (lf 963872580610719802) (lf 69823216705583) (lf 69823216705583)) (node (lf 13208400242012188368966) (lf 8560009907512451268628) (lf 13208400242012188368966) (lf 13208400242012188368966)) (lf 3391803)))) (node (node (node (node (lf 286739) (lf 3490125) (lf 286739) (lf 286739)) (node (lf 88521290481808) (lf 15301640220) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161584323) (lf 131955086458956) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 104463537258516) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476787339) (lf 3506547) (lf 11476787339) (lf 11476787339)) (node (lf 3959775267) (lf 9297996769550045495326) (lf 3959775267) (lf 3959775267)) (node (lf 647243) (lf 9150548944137946316878) (lf 647243) (lf 647243)) (node (lf 8523735087) (lf 118757591285786) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 11678048302) (lf 1812127763) (lf 1812127763)) (node (lf 97318457376912) (lf 138546787287084) (lf 97318457376912) (lf 97318457376912)) (node (lf 132506252353743) (lf 81373255860236) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523800679) (lf 108863462883376) (lf 8523800679) (lf 8523800679))) (node (node (lf 3959676955) (lf 1144027563506122759) (lf 3959676955) (lf 3959676955)) (node (lf 16711622825) (lf 136351522422836) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043033) (lf 7674566188674247294990) (lf 136903762043033) (lf 136903762043033)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 1080977167783411740) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840344261) (lf 15435874388) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803273) (lf 7969714098252183502870) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112159649513604) (lf 3539325) (lf 112159649513604) (lf 112159649513604)) (node (lf 90671650296583557193433100) (lf 927828390294700062) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980293) (lf 1135024762163740756) (lf 13758980293) (lf 13758980293)) (node (lf 62129722695761) (lf 7010609512704666730528) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83418980732527781374738436) (lf 12482723845) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466531) (lf 113261375242286) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 7969714092754625363980) (lf 5839167571) (lf 5839167571)) (node (lf 136905574121656) (lf 114361826410556) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 33537319477269) (lf 1144046255204073479) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399648939) (lf 9150611980239078457396) (lf 103916399648939) (lf 103916399648939)) (node (lf 1835212) (lf 107761669537806) (lf 1835212) (lf 1835212)) (lf 3178785))) (node (node (node (lf 1368199) (lf 3375457) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 1144031961552699420) (lf 127005338427555) (lf 127005338427555)) (node (lf 118211393151171) (lf 138553498501216) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941707) (lf 6493974574551758274586) (lf 1941707) (lf 1941707))) (node (node (lf 113811198828687) (lf 113258757996572) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122169870) (lf 8855464062964560855070) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300615) (lf 8486511197877514797142) (lf 114912858300615) (lf 114912858300615)) (node (lf 1085497268139327664) (lf 127554087092256) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 118208171532435) (lf 688133) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996995749) (lf 9150512897748741242926) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419557713788950) (lf 7231970430594467725324) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1720444884563640382) (lf 8560226106682844512324) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 34636696870935) (lf 1116979577059786780) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570860061) (lf 138550948364346) (lf 68723570860061) (lf 68723570860061)) (node (lf 13134604257418583777348) (lf 6936669407425293664276) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3408175))) (node (node (node (lf 1253521) (lf 3309929) (lf 1253521) (lf 1253521)) (node (lf 11879653543) (lf 927828389891768350) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 139654889193596) (lf 5973352521) (lf 5973352521)) (node (lf 7315497005) (lf 101165404979226) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 10604306462) (lf 5436219409) (lf 5436219409)) (node (lf 7010555477762724118670) (lf 1144016568389681196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434569) (lf 9372081023002843512934) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121131061) (lf 103365233573926) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780631) (lf 16107217008) (lf 10805780631) (lf 10805780631)) (node (lf 12416606359) (lf 9298239972726016966702) (lf 12416606359) (lf 12416606359)) (node (lf 66526426882073) (lf 5903633721598635327502) (lf 66526426882073) (lf 66526426882073)) (node (lf 3383707) (lf 1704016) (lf 3383707) (lf 3383707))) (node (node (lf 720663361889681550) (lf 1026919677798285340) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11732696719070832476190) (lf 8412679170193105797178) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 131407277777095) (lf 90169885884436) (lf 131407277777095) (lf 131407277777095)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 123156108083344) (lf 16912449564) (lf 123156108083344) (lf 123156108083344)) (node (lf 945866985711370435) (lf 13825114190) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 132506789404901) (lf 114359142055956) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 10603888670) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 9150621001731984375886) (lf 13758980291) (lf 13758980291)) (node (lf 16175194319) (lf 90170691190816) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 1135002772669693998) (lf 12013707411) (lf 12013707411)) (node (lf 131953274978448) (lf 1080990361923141676) (lf 131953274978448) (lf 131953274978448)) (node (lf 132506252353741) (lf 82472767504396) (lf 132506252353741) (lf 132506252353741)) (node (lf 66528440164409) (lf 127555160834096) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 837756402512576650) (lf 1135024762902249558) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1116994424494424216) (lf 9371864822732938641460) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1008925627905540248) (lf 7305658328797149446158) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227927))) (node (node (node (lf 303109) (lf 3178841) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 117653516222492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 17046683732) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8855486620552901755048) (lf 96767089967126) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43433863667727) (lf 3441023) (lf 43433863667727) (lf 43433863667727)) (node (lf 90673421238057828838834188) (lf 8855364983772758523934) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027432077) (lf 1144037459110920276) (lf 14027432077) (lf 14027432077)) (node (lf 13577312605488510992432) (lf 103364830920736) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 98966046916740) (lf 927843786745823290) (lf 98966046916740) (lf 98966046916740)) (node (lf 1482805) (lf 125356003328046) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 90169349013516) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 1540156) (lf 2072701) (lf 2072701))) (node (node (lf 10478020867438799962132) (lf 1144052852273938439) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 105015911211163) (lf 9372026952319524274228) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 118756785979406) (lf 1843297) (lf 1843297)) (lf 3326241))) (node (node (node (lf 204817) (lf 3490145) (lf 204817) (lf 204817)) (node (lf 1384489) (lf 1144039658134208540) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 136354743648356) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1663147) (lf 7674566195271317061658) (lf 1663147) (lf 1663147))) (node (node (lf 7600842271574581174406) (lf 125353251864604) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155303) (lf 9150620975343705309214) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405666967695) (lf 9150666042126304673878) (lf 131405666967695) (lf 131405666967695)) (node (lf 974931) (lf 101166076067876) (lf 974931) (lf 974931))) (node (node (lf 1253401) (lf 14362386518) (lf 1253401) (lf 1253401)) (node (lf 134702591025301) (lf 1080959575597416494) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 104463000387596) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089198) (lf 1605700) (lf 2089198) (lf 2089198))) (node (node (lf 10551816850933027127310) (lf 113254932512796) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 68723570745373) (lf 7896125300132025040954) (lf 68723570745373) (lf 68723570745373)) (node (lf 134705812644005) (lf 8559982885914686996500) (lf 134705812644005) (lf 134705812644005)) (lf 3375413))) (node (node (node (lf 1646745) (lf 3506539) (lf 1646745) (lf 1646745)) (node (lf 12416524453) (lf 95668115193886) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 9371981929517390020684) (lf 14027399367) (lf 14027399367)) (node (lf 16980484325) (lf 103364428267546) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940559) (lf 1026907585385365534) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959783715618958) (lf 14362001452) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 6493893502061884063756) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852564565) (lf 114360350015526) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 16912449541) (lf 12416393365) (lf 12416393365)) (node (lf 12819161239) (lf 102266661453876) (lf 12819161239) (lf 12819161239)) (node (lf 66526963769417) (lf 7305586271203111387150) (lf 66526963769417) (lf 66526963769417)) (lf 3260681)) (node (node (lf 855771350710796430) (lf 918836583665713180) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015911243935) (lf 9371909862027747311674) (lf 105015911243935) (lf 105015911243935)) (node (lf 130857454854342) (lf 6936768486617095995412) (lf 130857454854342) (lf 130857454854342)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 1138823) (lf 1138823)) (node (lf 11476967587) (lf 963882476215304220) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 126457662455886) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789404841) (lf 127553281785876) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 126454441230366) (lf 26941055131685) (lf 26941055131685)) (node (lf 927853687049044106) (lf 9298239990318203011150) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911023) (lf 91270202834976) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 98964972666932) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 102266258800686) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353681) (lf 7010456379322219577356) (lf 132506252353681) (lf 132506252353681)) (node (lf 13872496543863466033208) (lf 1507384) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102264984453258) (lf 1144039658738401380) (lf 102264984453258) (lf 102264984453258)) (node (lf 11584834534455804051498) (lf 9371873829932193398836) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1117015867454455960) (lf 7674638246268285353998) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3162395))) (node (node (node (lf 1351813) (lf 3342681) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 136347495596060) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630687899719) (lf 131955757547606) (lf 56630687899719) (lf 56630687899719)) (node (lf 909421) (lf 104463671476246) (lf 909421) (lf 909421))) (node (node (lf 87420906365067) (lf 86863432089607) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189349391) (lf 1008893184392724510) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707800064226900869260) (lf 1117019159478976596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057856721) (lf 104464342564896) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84023517438318590189256710) (lf 13690830853) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661834773) (lf 138550143057966) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972254741) (lf 6936768482219049484300) (lf 48933972254741) (lf 48933972254741)) (node (lf 208915598770236) (lf 118760007204926) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 1302559) (lf 10603446300) (lf 1302559) (lf 1302559)) (node (lf 846779546229620890) (lf 113262180548666) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 193520556703776) (lf 5903633724897170210836) (lf 193520556703776) (lf 193520556703776)) (lf 3162407))) (node (node (node (lf 1187975) (lf 3424613) (lf 1187975) (lf 1187975)) (node (lf 7046766631) (lf 1144040757645852700) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 136354877866086) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 87971265249306) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731791) (lf 138547391594524) (lf 2214731791) (lf 2214731791)) (node (lf 131404458762415) (lf 11677319212) (lf 131404458762415) (lf 131404458762415)) (node (lf 936862535504150670) (lf 9372062999808240975958) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007251) (lf 114360215797796) (lf 2007251) (lf 2007251))) (node (node (lf 5972893719) (lf 15033171975) (lf 5972893719) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 9150548926545760272430) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118761685926038) (lf 118756651761676) (lf 118761685926038) (lf 118761685926038)) (node (lf 17114710206) (lf 114362497499206) (lf 17114710206) (lf 17114710206))) (node (node (lf 88521357582479) (lf 131948911886364) (lf 88521357582479) (lf 88521357582479)) (node (lf 16912982202) (lf 8855364999165921312826) (lf 16912982202) (lf 16912982202)) (node (lf 1062977070777794724) (lf 6936696429023057936404) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3227961))) (node (node (node (lf 1812045835) (lf 3408241) (lf 1812045835) (lf 1812045835)) (node (lf 15637881001) (lf 7600869293167915466782) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 963883575726997582) (lf 14564270277) (lf 14564270277)) (node (lf 7584211047) (lf 7674701303260138422298) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 1144001175226662919) (lf 11879587985) (lf 11879587985)) (node (lf 26941189365777) (lf 16107044908) (lf 26941189365777) (lf 26941189365777)) (node (lf 101553901283135817486237712) (lf 5682263784414951669772) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712114405) (lf 101166881374256) (lf 16712114405) (lf 16712114405))) (node (node (lf 14564139161) (lf 17046741118) (lf 14564139161) (lf 14564139161)) (node (lf 104465954029718) (lf 112162266251316) (lf 104465954029718) (lf 104465954029718)) (node (lf 103972048137830297584173080) (lf 6936669404126758780942) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 3244301)) (node (node (lf 53328528793625) (lf 1080966172666970140) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325167) (lf 9372062984415078187066) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 101165002326036) (lf 1908841) (lf 1908841)) (lf 3260741))))) (node (node (node (node (node (lf 155659) (lf 3375437) (lf 155659) (lf 155659)) (node (lf 10625756950164750401552) (lf 688156) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 11880072519325024026691) (lf 123158993305676) (lf 11880072519325024026691) (lf 11880072519325024026691)) (node (lf 66528037642341) (lf 8560136008302017871892) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3391859) (lf 11476770955) (lf 11476770955)) (node (lf 3020251147) (lf 102265185058846) (lf 3020251147) (lf 3020251147)) (node (lf 1663051) (lf 1144027563506171982) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 8560172040397571784730) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 138547391594540) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795094032) (lf 1080977167783411756) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912858316945) (lf 7231790286609372577804) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523817079) (lf 104465416306736) (lf 8523817079) (lf 8523817079))) (node (node (lf 3959660571) (lf 1135020364855738446) (lf 3959660571) (lf 3959660571)) (node (lf 12416622761) (lf 125356405981236) (lf 12416622761) (lf 12416622761)) (node (lf 136904298930391) (lf 6493974567954688507918) (lf 136904298930391) (lf 136904298930391)) (lf 3260687))) (node (node (node (lf 1597579) (lf 3490133) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 1144026463994478620) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 14362001492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789388457) (lf 6789122477532624715798) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112709673787531) (lf 3441021) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538393350157) (lf 7600977379558972555294) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124496039062568972) (lf 1008923970718318676) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1974385) (lf 96767761055776) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 1135006071070359604) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 9297996778346138517550) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906933904) (lf 6493974566855176880140) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 136905641107641) (lf 107764756545596) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537051025429) (lf 1144040757645852679) (lf 33537051025429) (lf 33537051025429)) (node (lf 105016045559987) (lf 9150548929844295155764) (lf 105016045559987) (lf 105016045559987)) (node (lf 190221015138330) (lf 104463134605326) (lf 190221015138330) (lf 190221015138330)) (lf 3522845))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 1080981565829988380) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211393167559) (lf 126458870415456) (lf 118211393167559) (lf 118211393167559)) (node (lf 614443) (lf 114359276273686) (lf 614443) (lf 614443))) (node (node (lf 113811198713999) (lf 1089564) (lf 113811198713999) (lf 113811198713999)) (node (lf 25841409253391) (lf 9150548917749667250206) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364581849158054887438) (lf 1135043453861691476) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8892402629997261095088) (lf 118757993938976) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118208171548823) (lf 13825515598) (lf 118208171548823) (lf 118208171548823)) (node (lf 93091568025198314593337364) (lf 7896134300734210031662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 96766418878476) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104597409980) (lf 108864805060676) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 34636831121431) (lf 1008893184392282140) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570860085) (lf 126456320278586) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709555343520) (lf 5903651739295679725588) (lf 123709555343520) (lf 123709555343520)) (lf 3440941))) (node (node (node (lf 1253509) (lf 3424615) (lf 1253509) (lf 1253509)) (node (lf 7046832169) (lf 1144050653250650140) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 139654083887216) (lf 5436416069) (lf 5436416069)) (node (lf 7315693613) (lf 96767358402586) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 10603446277) (lf 5435957261) (lf 5435957261)) (node (lf 131404458746023) (lf 1144013269854748716) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712209) (lf 9372026978707803340900) (lf 1712209) (lf 1712209)) (node (lf 8389599349) (lf 8560081975002093977638) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972959257) (lf 15436128358) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 9150620984139798331438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 81373390077966) (lf 53332287348821) (lf 53332287348821)) (node (lf 3416479) (lf 118761215164496) (lf 3416479) (lf 3416479))) (node (node (lf 105014032031887) (lf 1135002771930857500) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705567) (lf 1080966172667183162) (lf 69823216705567) (lf 69823216705567)) (node (lf 13208400242012188368934) (lf 87970862596116) (lf 13208400242012188368934) (lf 13208400242012188368934)) (lf 3440955)))) (node (node (node (node (lf 548883) (lf 3440975) (lf 548883) (lf 548883)) (node (lf 123156108132504) (lf 15435874332) (lf 123156108132504) (lf 123156108132504)) (node (lf 13624729795) (lf 136353133035596) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738601) (lf 107762072190996) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 3959775243) (lf 9371783745845017919518) (lf 3959775243) (lf 3959775243)) (node (lf 614467) (lf 9298122896727891165262) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 118757591285786) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422740499) (lf 95666437783598) (lf 3422740499) (lf 3422740499)) (node (lf 131953275027624) (lf 139646433132588) (lf 131953275027624) (lf 131953275027624)) (node (lf 123709085573265) (lf 81373255860236) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523800663) (lf 114361021104176) (lf 8523800663) (lf 8523800663))) (node (node (lf 85231410240267290920763402) (lf 125353251864660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622809) (lf 138550545711156) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 7969714093854136991758) (lf 136904298930377) (lf 136904298930377)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 1117005965339246620) (lf 125906229469349) (lf 125906229469349)) (node (lf 918844288368394372) (lf 16107044948) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136905372803241) (lf 87970996813846) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112159850864772) (lf 3359103) (lf 112159850864772) (lf 112159850864772)) (node (lf 90673421238059478307651620) (lf 8265069173412979130398) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980237) (lf 1144031961552699476) (lf 13758980237) (lf 13758980237)) (node (lf 62129722499121) (lf 7231970441589584003104) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 810731505810817156) (lf 12483338298) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466515) (lf 11677630510) (lf 1466515) (lf 1466515)) (node (lf 696403) (lf 87970325725196) (lf 696403) (lf 696403)) (node (lf 136905573990584) (lf 114361826410556) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 33537319477261) (lf 1135043454465704056) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399648923) (lf 9371972909123995729972) (lf 103916399648923) (lf 103916399648923)) (node (lf 2064608) (lf 108861181181966) (lf 2064608) (lf 2064608)) (lf 3211553))) (node (node (node (lf 1630343) (lf 3408225) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 1035953265466703900) (lf 15503515811) (lf 15503515811)) (node (lf 127007486173379) (lf 139653010145376) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941675) (lf 6789122479731647971354) (lf 1941675) (lf 1941675))) (node (node (lf 6420178585566483398790) (lf 8926167068) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 9150611968144450551838) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 9150621006130030886998) (lf 114912858300559) (lf 114912858300559)) (node (lf 974965) (lf 6789194542823244169252) (lf 974965) (lf 974965))) (node (node (lf 14429642899) (lf 1089620) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 9298086850338686091310) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511405016791359471638) (lf 7969840193544191967244) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 210015244697662) (lf 114362363281476) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 34636696870927) (lf 1134993975837704220) (lf 34636696870927) (lf 34636696870927)) (node (lf 33538661785629) (lf 139650460008506) (lf 33538661785629) (lf 33538661785629)) (node (lf 13134604257418583777316) (lf 7674539170375017906196) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3457327))) (node (node (node (lf 1384593) (lf 3359083) (lf 1384593) (lf 1384593)) (node (lf 12416524455) (lf 86867056099358) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 927853679062138956) (lf 7047094345) (lf 7047094345)) (node (lf 16175177957) (lf 101165404979226) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956877) (lf 927828393717252126) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 13690830892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192783) (lf 9372081028500401651824) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566565) (lf 104464745218086) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 16107044871) (lf 12416393367) (lf 12416393367)) (node (lf 12819308711) (lf 9372026949020989390894) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769429) (lf 6124994650483552600078) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 127557308317776) (lf 3178761) (lf 3178761))) (node (node (lf 855771900802187414) (lf 1080962874132037660) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819325103) (lf 8855401027962940342330) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777063) (lf 6494001592850987663380) (lf 131407277777063) (lf 131407277777063)) (lf 3162431)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 17046683676) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 117661569302606) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 114359142055956) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 12550758563) (lf 117658348077086) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 9298194954321929224270) (lf 13758980235) (lf 13758980235)) (node (lf 16175194287) (lf 90170691190816) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 12080021509) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1144046255204073516) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 5903651734897633214476) (lf 123709085556881) (lf 123709085556881)) (node (lf 66527500640313) (lf 103366441533496) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86871821664394) (lf 1144031961552699399) (lf 86871821664394) (lf 86871821664394)) (node (lf 1531963) (lf 927840484922605620) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570648) (lf 7674593210272011567118) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3277079))) (node (node (node (lf 565253) (lf 3211609) (lf 565253) (lf 565253)) (node (lf 1026919682161262724) (lf 125351037141020) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878649892996) (lf 123159664394326) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9150634525732254580904) (lf 7010609507207108591638) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81604190059559036492267526) (lf 3473791) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 90673421238059478307602444) (lf 9298086841542593069086) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15906480325) (lf 1080989262411497556) (lf 15906480325) (lf 15906480325)) (node (lf 13577312605488510795824) (lf 8560136014899087638560) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 98966248267908) (lf 102263507550266) (lf 98966248267908) (lf 98966248267908)) (node (lf 33538930286643) (lf 126455514972206) (lf 33538930286643) (lf 33538930286643)) (node (lf 117661905731730) (lf 90169349013516) (lf 117661905731730) (lf 117661905731730)) (node (lf 208915598835820) (lf 107764890763326) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10478020867438799962124) (lf 86864371630108) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 855787295844221098) (lf 9372062981116543303732) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287299617) (lf 127552879132686) (lf 53332287299617) (lf 53332287299617)) (lf 3195173))) (node (node (node (lf 598033) (lf 3514795) (lf 598033) (lf 598033)) (node (lf 2751782949) (lf 1080990361923141660) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 138553766936676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857723052202) (lf 7969714100451206758426) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 7600842271574514024582) (lf 125353386082332) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524477583) (lf 9372026940224896368670) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 9298239994716249522262) (lf 113813078204559) (lf 113813078204559)) (node (lf 974899) (lf 7010609514903689986084) (lf 974899) (lf 974899))) (node (node (lf 1677910037) (lf 14362402902) (lf 1677910037) (lf 1677910037)) (node (lf 103915996881045) (lf 1116988373153251374) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 107761535320076) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114710206) (lf 127556503011396) (lf 17114710206) (lf 17114710206))) (node (node (lf 88521357615255) (lf 5637505052) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021045) (lf 9371864826031473524794) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108474179749) (lf 84672327663636) (lf 128108474179749) (lf 128108474179749)) (lf 3424565))) (node (node (node (lf 1646761) (lf 3539307) (lf 1646761) (lf 1646761)) (node (lf 15637749925) (lf 783713202218582046) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 9298239989218691383372) (lf 14564270279) (lf 14564270279)) (node (lf 15906676941) (lf 8560136011600552755226) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 1035914782559158279) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 15033172012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 7674485122781442850828) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852564533) (lf 114360350015526) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877013) (lf 16912523388) (lf 14563877013) (lf 14563877013)) (node (lf 104465954128038) (lf 7600896326860307644468) (lf 104465954128038) (lf 104465954128038)) (node (lf 66526963769369) (lf 82472901722126) (lf 66526963769369) (lf 66526963769369)) (lf 3293449)) (node (node (lf 1318945) (lf 927843783054671900) (lf 1318945) (lf 1318945)) (node (lf 140200551866543) (lf 9371972912422530613306) (lf 140200551866543) (lf 140200551866543)) (node (lf 130857454854310) (lf 7010555462912068419604) (lf 130857454854310) (lf 130857454854310)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 1026932871938015260) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 131955220676686) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835915977) (lf 5903651740395191353366) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 131951999451166) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 9372026966613175435342) (lf 1679437) (lf 1679437)) (node (lf 17114718415) (lf 6936768493214165762080) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013756563) (lf 963869285229969460) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 7600896323561772761134) (lf 3959840787) (lf 3959840787)) (node (lf 8855446076609906966728) (lf 7674539165976971395084) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 113643491687329514818043960) (lf 7231979464182001549372) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 18143888236565) (lf 1080990363332509798) (lf 18143888236565) (lf 18143888236565)) (node (lf 11584834534455804051482) (lf 1026919677798547508) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 23220338762) (lf 96766553096206) (lf 23220338762) (lf 23220338762)) (lf 3277083))) (node (node (node (lf 1613957) (lf 3359067) (lf 1613957) (lf 1613957)) (node (lf 10846892702916925472774) (lf 138546787287068) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630687948871) (lf 136353804124246) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 107762206408726) (lf 893003) (lf 893003))) (node (node (lf 96216999387275) (lf 86870478536732) (lf 96216999387275) (lf 96216999387275)) (node (lf 34637904994343) (lf 1035914782559600670) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695823) (lf 1135033558256894036) (lf 1695823) (lf 1695823)) (node (lf 132507057856689) (lf 104464342564896) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10256777027746147745798) (lf 13691297868) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 29140480991253) (lf 139649654702126) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308436063486623812) (lf 7231916387398939181068) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1711436585663037500) (lf 1556542) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 18144022454295) (lf 918821190502694940) (lf 18144022454295) (lf 18144022454295)) (node (lf 855786745484361882) (lf 12482936890) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272273) (lf 6789077440436839301140) (lf 15101272273) (lf 15101272273)) (lf 3227943))) (node (node (node (lf 1253511) (lf 3457381) (lf 1253511) (lf 1253511)) (node (lf 3288670245) (lf 1117024657037197340) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 138553901154406) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 90170288537626) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473615) (lf 138547525812252) (lf 3288473615) (lf 3288473615)) (node (lf 131403519221903) (lf 1080959575597105196) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 9372081014206750490710) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007219) (lf 118758262374436) (lf 2007219) (lf 2007219))) (node (node (lf 2214797333) (lf 15033491552) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 9298122879135705120814) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 972895731106496662) (lf 1146892) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3195139) (lf 118760544075846) (lf 3195139) (lf 3195139))) (node (node (lf 105014166282391) (lf 139646432804892) (lf 105014166282391) (lf 105014166282391)) (node (lf 16912982196) (lf 9150512904345811009594) (lf 16912982196) (lf 16912982196)) (node (lf 1099005867796758692) (lf 7674566191972782178324) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3277113))) (node (node (node (lf 1812062219) (lf 3441009) (lf 1812062219) (lf 1812062219)) (node (lf 1400875) (lf 8264952079822667284510) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 1008919572671791182) (lf 15638012101) (lf 15638012101)) (node (lf 8523751535) (lf 7969849208440028119066) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027071633) (lf 360453) (lf 14027071633) (lf 14027071633)) (node (lf 62125695688749) (lf 16643981356) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461298454544) (lf 5903624713299868942348) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712114357) (lf 7010609521500759752752) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269787) (lf 17046757502) (lf 1269787) (lf 1269787)) (node (lf 104465551376534) (lf 113261777895476) (lf 104465551376534) (lf 104465551376534)) (node (lf 103972048106303450790821912) (lf 7010456380421731205134) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3260685)) (node (node (lf 53328528777241) (lf 1135009369000722460) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325151) (lf 9372080998813587701818) (lf 17114325151) (lf 17114325151)) (node (lf 62129454243941) (lf 7231970434992514236436) (lf 62129454243941) (lf 62129454243941)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p33425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161c39550f98dfa188c2ec485f9106217a87bc3fb061943d634285e48ee7223c3b9805a8f6b207410187f50f6913fe27f90c9a192016a879ca7507ca2a1a878c85d112e229a16ac2d504a520e610288390b0120d641a8791913a1e42877c59100f143b621f8c0aa1a305e48684887914a221c36d50eba1d62ba41e38ae2a1d70f2c1e88b74a1d3080c86dd0db0f291e2e44f878aa1cf1dec3b842078f62081a7f7c1651fdd4396083813ca1c71644870c51d00f1437e025804d06fd222644b88890db543763d68781913a1e0241cc83921b7223c3d850058e22152c80285e4a1b320543bdc89f0ef5435e07984e0a1ab05441bd50d382f6434607e8078a19f03fc03c50cd8ef6227c3c950cb903e15022c1c5830eeb016c3ba883aa1931dcc44788168f73223c3dc50c781ea01e2862c17d00f1211e38785310b42211c42b87eb11720e840cdc6450ea506660cd80230331430e34b82f2a183056c0b4854ca17f3dec37890bd8c7e1cda85dc3a10fda169a85cc37f06ee04640b78152a16f0ccc198902e8fdb1fb43fb88488eaf1a643ab50b58b7a3ec67d8883ea16703f4109482f912e20ba409c857102542c608080789f97061c7e550af8fee1fb2434c88310d142b622985f4a15722bc3f190a98e9a429e36b839ca14b213c2dd50a39f662282850c6b505f20bba84fc5310b3d42760808529213701dc18a5099914a213a84bc70d0d0a1d2a84ac0f301a1424e21f85e4a0cb2154832509184f20e52847c09d0842129a846c50509bd422e23f80788f3b063c3d6889d0f3942263d990878eea016a3eec88f0fb91f8642587e0a10b14c42a650838be218da840c14500f141fe33986c2a0d319fc834476d8eda1d2a83ec67f0e9541ee34b86c890e721cc32450798d261d5283bc43f1b5d41d621f8f628ecf1d9c4514fff865640323b6c8af11661db43b388a110823ffc839c63f0e7940562458669202941c61498656a0df40bc32b43f787ee41b6350875ca0d70334270506990aa419441f874b0eda1b3c4508736a0cf22c441f50658b4616843219024a0c7114c10850618d161d423adc6930eb5215645788b30eda1d9c450884120c11dae3b58854a0c3168c2d0863f0da21cda82fc299032641761f89022a0030cac800505b8ace153282cc32b07e20ee22cbc66b20861d2a2c9c59300ea165a82bc3f90eb941560a881eea0a70314186431184f60c32187c31100de0c3a828c3f30eb9413e0a8837ea09b05442b0504b8936126401750498e6e402c82342e588a617ec27284db05ca03d406750478e1a1a143a650458d36114c2fd47418de21d02821d00b0e794106138826b0bb521be3b6886f0c9140fe39f8649114222c4437503d8ed6211a81dc669207340d439b903791421db441f88af1f4140d6246868b0d9e1b443a590338a4a167a818c8a5108140be24b8495005d40b63a585258a4a2102815c02b032d40a60498413024200ba813c5ff0bcd409636a874aa0470cac1df50218e1e1d2a405c8831015407e33084eb0912407604e84a4a0371ad480cc8a3114a21f280bcf7510f540564598767108222bc3b688a10e6e1b442cf50138cfe1d32808c7010cea176a807c0cd05260fd4179500d82a20de2805cff3115d4026370856290cf225c433487190e21922803c43f0bd54016434888310613fc63a98ff10595400e3248845110621ca800c3f1076d3eb67d687529fff167c368873a9ffb14b42a54ffb8c961c042ed4ff98b3e12947fbc83f1162201a7fac83f1fe722c445047cf91061f3a7f8c7cf110622da7f7c38500b61f7c3bac8790ee93fb619786e3023a0de27f5c40908ad0d9e01e826b043608d21aec35d0dbe0d9a7f4c0fd0429045e0718200822b045c08a86e29fcf0c941db40a98d2e02bc054867301120a5432b4fe586460de27f1c03b0dfe04da7f0c47509a2148a7efc21b04653f7634d84930cad3f6e026826f00f104be089812e9fb3044c0ba812e9faf05e41064fd5809e11e403c4fd39d9a1ac476247b7807202a2005c89f0f6d000600580030002016c220876f0fff22743ff4fd19f9a168c1cf883f0da63f3e3b688a10e7d3f363f187eb0eda1dac45088470b42168c368863f0e7d3f2e1d18fc98db216923b4c227079e1da27e3c6750e021d1a7e2c48300f13f0e45088858eda221436d4fc19112225c3f34fbf9f1a1d4a3b4c4210dea02742e8885d0ed21f1c4048fbd856a191c2534fbb80da16527dcc80d0c921dac43a4fb78a5a159c2a54fb58d4613927d9c8b10fc53e567ca85b89f6322c442645258ece22ca28fc51f00e214927d7c15103e90ad633682b49f5b3e341d04f858dee199c7c24fab82a215727d4c32506c93e9e41f852f08421db440f853e9f4b07bc16d81ec9f47159c2dc4fa18d1612343a586d50b3d3e7e1f381811f3b0f2414283a09f3711f43954f99831a0e927cbc32b0dc53e567ba884c9f2710ac0174f918de619ac1e887389f1f0cac1db4f8d91661f9645287e4856b027415a4f8b86320e727c4c32b1f0f0a4c1db4f85844e17427c1c6410e713e0623f86389eff20fc420876d0ece228445987370c7a1d2a7bec18d0516168436c83a490e322944384f7b8a5e167a7bcc40908e61bf42194f77831a0e827bac8b1115d084634e82510bf5083e107806d042118ce0368073062918c631880770c65) (ReplayFast.packedGroup 6 0x171a8dec17d0b3946ee37486010e3546e613e8638a14b159c85f90a490d720f44214813891a14c4432886b2062204c41985a70996072c2a851b78a9620bc42151b582ea04ca8d9c3e71f7e45d23e8c08b01ad0c1e3b887d1060d46c630090938cca424a8d7d0e3112946b645990311129227e44f8f72a3573fd439c51a98cd61ce28ccc1fb0306466285fd0310ece42fa8d3c6ff06c1469609f91a38f221d8a8d0c7010bb1467e04580d0a33b1704399519b8d421d528ccc5a1232f3ec42dd51958a7e209c43051938cd21cda8c8cff50e7546261459188a31b1b9c8c6518f8ad23dc28c6c66922f6462e7fa8736a3130f3439c9187a1460e828c2c8111089460e33c8746a30315ac7b8517f8ade16e28bec76b0b7145ee29891798916167a81fc28b079a40fa8bbcd93038e35e28b6c2730471450e37d872ca26709ec31a50e5891a167a871c53f21a3208c42150b98dd615bc38c5093884217327e5c28b07493df634f8754901f203c68dc82f0a9522c607980d4914b0a0442e44dd8ca2137244fcf1d0e2e3dc244ec40908b1225e2b48718912b122c7bd42e58d360b92447c3e31ef92236024916c9117017c8a14883865e44ca440c51b21c521e62458fca90ef437c85c40a9807202a243ac711212521ce0d68d1a90db010c87242d5809a0b52431c27921a1216e07c8314825700cc0954229806a08a2212c0370849108e01b8422884f00dc21340a38062028a04fc031013d028601880a0814b00c4052413f808604fa09ec0430279050602181408277010c09d40b7808202da05dc041017502e602080b8848301141204243808a090a11fc045047d04b6019812c8887011c2214445808e1112220c04708812086452882090af229442d482b9162218a40cc8b11055004e43c80128ffb21e43fe47c190f21f023bfc8790efd1e1e43c8786900721e440c47f790f2200a3b0c88f0ec11efe44787be8f2b223c3ca478d911e1e323e5c7f70f951eae3fb87aa8f4f1fdc3d3483390ae20ca413c857104d203642b880c8f53215c3d447a590ae1e9242ec88310e5212e4418880880f225c203483d912e22523ebc8970fad208e44b8822903b225c42e47f58fea20f2402c7f510391fee3fa88048643212c19047f9909621b23f9c84b0fe51f4642587d08f87212c3e147bb90961eea3afc89f0ebd1fbe44f87fa8fa722743f747bd913a1ef236dc88d0db51de644586da8c9321dc324477790ea1922203c7f9080d0c863e9832080b71de402d47718eee016a3b7c77100b51d8e3b7805a80271d8c00947658eca004a3b0c76100251d7e3af80129f5b0f94346818705163eb2813c67d204d45d61f3818d073e1b641d086470dae19143a988b31083229442085a68ed319b43b451598092456284ac049212944de2829136a25f19cc897517381f21eda7f5c04f1fd5403e351900ea2e31a2c8104fdf84d63f7a7ecc03b1fb104be01d812e84a701341294459809e116222bc04f08ad1156027845488b7013c22d4233807a08ca056c039015902ae01c80aa826b00ec09a4131807604c2069c04901a5035e02480d682a7012c0a940d580920352067c049019d034602480d0815f00e40574133807604ca09bc03b026d08c601e8230847300f411c4235807a08d211bc03d046d10c601f8430885f00fc2174435807e10d2219c03f086510de01f8436a1f319bc87c4f79807e3de28b7c18d1f9a3dda69bc2a7054634da8b6c0cf22d702348b4c08f0cad459e02d812b0f161dc28b2cc65167a0bfc580516388b210443714d119a2236f40d28e1ea2c30a6414b86e322bf14cc29a802ea2bb104c24e80230a6d456e34285e6a2b3023c068515785260fbc179515584a2445a8a9c6fd0c461caa8a8c3b50cad453e3338227055d453619583f1209d452e34a861b215945068a08f3b809e1582668c70d0e1e3342778cda905823bc21c7c38f1e753e6e37e8f9b0bb145260a49134a28f06846a351458dba1cba8a1c1470b1a450a5b4c68d0d0a2da28a0c561228215728a1c5610aba11d48a0c41108ad44fe24d80c9012944f60bd8214a1df163c877513b82e205bc39751398b22171a89bc6950926138289ac58d0ac144ce86f80290232094c1bf4f3b871a01e270ac62f071a1cb2708ce151ace130c7084f399b4e3cec2618f3899f3360c6b381a519f144c600e801f032d44be34a85050d9144b634a85110d9144ae1c7814506f144a634a862d0a161b0a84cc28b07ca44a2451d099114544a63468f1ea24f1b742aa872ea23b1bbc3318738a22b445488e47c991061f22892cedb1c120d0c78b5123891a3dea890c38106b9447e7268dd9034a349a88ed1031231446e34a850d09c53e2e1458f8aa233379c0d28d30a22f186c87e511592ee00fc87c89631202089c1e88335007a0f7c76d5113a0f225f2888cde7221f34c40d28e5ca21b089c76d50ab8d2a14343644ff38c361a443624fcf87e61d6a791c5310b413c7e39c88af9fe642aa2e5c5cb1e45204644188108b97172c78f473f8e7e228445888af0ea534a668d8d29034a394268dc19f0356346a3f1cfcf0fc5442e2a986e2a21317047f451038dfe440a883c6530d9144163e787e89f833f0436d5103807600f4191838b06c5439e873805aa2031a5428686c2a1ff0194034830ca1fb1a442fb483f907e22c442685b8a1f7)) (q (ReplayFast.packedGroup 6 0x1c8c37141438052008c0a19306a70b04549ba5383823a046c37147fb810603bc3db47898ff61e229c0c24d0d3a0bba9bfc0f103b208329bec64b0ca212f29bdc5fb0c694de625d84af0cad1ed607587b509f54dde198829707794dd60b98130814b06ac0525373890614a49b8c6bd0d72195a9b7c1ab02594db639484850c6e1784394934726d719bc31b53698b7e1b229b3c7050bc1138e3fd879a89bb137427145b78b6e3dc29b2d19b06254d8e1ff8758a6c30404294535f896a14a29aec07700e61652969c07325a54d6e09d800d047d4d668cd830ea6af0c4c13c827b0e654d560bc8214a6a711e422d535180e20852200c6a108021d729a7c17b0b354d363588f72a69701dc0378526a69317fc21253478e5218e29a2c11102614d0e07b913ca6834bcc098859d0dfe045299fc3ff041d4c7632e931ca67b0c8c1bb500982a24024827533b8d3a09442fb533982c6041c2a4813ea66f134c069477990d21de208fc11f0dc54cd634d85f6a6670c8c37145d58baa08d2998c11302614cbe1b686e2a65b175c219532b810a02aa994c091032d1e0e03d80b901421dec3c1532782564b9c09e432f865e00ba992c4530a0a18e205dc07b01754c3e9878784a647020c07780d0a1533dd47d990a8a64321743f488b721514c7e7c6839ca63b406c39b531b84ea08ca98cc1c502b201fc08687850f2a04f2845c03f21154c5e41e871a97471bd437b86e917454c564428890a627037c06e8ea480ff01fc05c531181d603846c3530f8f2a04ea986c033006e00d46f5481b8ff2206a3ddc7bb0ee14c2e2b3856b18614c269848bb70df23322984c6eb0dda2e92983d15f0ab947e637991f8a60b1b842ae489d88e62272981c83d11694c061e489e8a5ff4bfc1e183c513a54bfe57483cf13e5435e24985050d2a435a97ec2db01e60c3297dc3d313a54be601f803909794bde21c8550a5eb19ac39e52f382ee04da673ccc518f22ed46738769162d06ee04e81baa5a30cac96852f18ace04a4977c52d0a814bb607b80aea5d71a6c12785faa5d304ac973c78b0f254b960428196a5c7089415a52e18d1a1d4a6c5c1cb1b154b7e38183d7064a1d1c32783bca4cb04a41a3505b8ace14b482d86f90252499296ec263210d4b6e373873aa5b30f5496bc6f123514abe19583f3255e414293ec66524f94b563bf878ea5a701b418952d187de0a4c1df52cf8916129a966c1290a8515fe41a857e96c71a345b152cba0ce1e82964c7070e9d4b1e0908537004e065a962c6fb0e554b0e8b083b6a5831c3c3a752bf84a20dfa95ec6690e794aee08c81529107220c1298025032d4ae636a92b78c86167a95ac2812495469e1c591a6a56722e445587510e9e18f4958c6cf0e6d4abe32983bea55b0a2c7bb52ab87ce2f22954c3c1044a0d2a902c56524094a2e37f928aa54f1c1c937529f909240f485788b9253d4a9604e812903713fc63468ff0a15b1a6c85652a3844e1bdc2e752a187d21d3a94fc3e70ea24a763a786450dae0e9294dc3e925313e2e1e38f8aa5331a343a851a78646469a94bd06117b94a56378873aa5271c0c3a352918df61cba947c70911114a3619682529f330f8c1458f98a5170e2c397528987c60a2c42490af1f314a1e191838b06bd4a1638286e2a50706341d15281830649fe29785a0a4fb10842e8527b864a45847f35279891a1a3c2655277875e1b8a93ac1fb142149ce29285a2a4e3412c32b526f8e6e402c3a7526d904222ca935d161077949a628192678926486634d9218a4cb1504931c821105949863358736a4bf20f492ec56b0e39211e0c38846a3bb1bcc8ee525b879a3f348ba52598d1a2d2a92bc5690a9949562b4853ea4a71bcc7bf9064a4a30c941dc524f90aa1d3a452c68f114931c6246848b18e112de25b8656a49b0f4c379873aa49702d434782cca4931b9c3788cc2a1134224100524780ee01cc2ce505b8a5a416a922c5310a5e32a2264c48d016a1a3c264524383f63972920c0f709792ece9208bb3078a2fe2920c3d3079a2de291fcff50b4548f60368528a4770c941b052399d6a3af472c9237875606628ebc52d23ad48d63c5876ea4670c641d152318d46195a917c823107a22242a0833b0e3948b623782692457432427e5229a07a22e43a752278e0e1b9c90852258ece1cda911c6630dde1cda910c08d01ad487e04387b6a40f14bc903521d82f201e290dc7a5036d486622984daa42f1b8c90ac40d085d484e34c8754a4233dfc2cf863f0c861cdc907d00b0e95483637c8888a40f1bc485f8f7f0b3e22cc903520b9eea48262cf92078c861d2a902c5fd0e55480e2fe84390be9480681e85a0a3ff17f42b28718a3fb402c39c51fb8d3a17d210fc21f046147e609483d30a8647de39c8827115547d62048454a2fb45f445551f3901620928f8c181231147be37485310ad2471a8f6c5fb0bea09c431d51eb8b1e187c39551e98cc640e28f3c1bf1c7902fe14a80bf05e547963f69174a3c722ac39b51e18a7a386a8efc43909b547761e98738a3b71bc48c951d983f63b2a8ebc5690a95475637485cca3a721d438c91d1905622427b0c4851ec13e6e3148f9a885b19dc21685d8a39f221c45951cd85260bda8e5c38106bd472681e86daa34319d48d051c7884246ba8e2c08b019d470e3b38892a38305f42cc51bf8a1e) (ReplayFast.packedGroup 6 0x1c4189550f808605743b9550d80ee01c418686970629542e37e85daaa130a541749168aa0f17c422b55058d2a1b1ca81c64d09c154062c38560a9ff03e4a6454fd81e64712a7dc6530caa1392a7cc0ff042953de07d84b5265553d63d78200a97f05dca5f8130a9e708cc016932ca9e303fc89e4fc584f63f12a77c0930122195aa76c49f295553ae2f684d108ad0c9e193802ea9d317b432b54e781ea1482a72c695092619cc32b54e38cd2122c25150cf82da433aa70c3270652412aa6fc673092644dca6ec2d329b703cc44654d98912128aa6bc47508ad53563508656a61f05cc10642f5a8f6043498742ed85ea194c17654d38cfa21baa68c6172675533e37d87031719533605a8d771b6a15246d747a983aa1ea445c54cb81ee532604287b6a3a71c442b491d29ecf1b9c3664f5f9b6a3d9c2618f5e907710fc3009004825b041c0964581a10e20ec2c041218cde176a08fc121023d531e03d94c6a84701cca1154c781b60282a62c6770bb5530e2359086a98300dc2339086a97f007c00b8177090201e2a5ec1bd0419529e84387b30405439e0d2807d01ce439ca5346bd8d7a18eaa34c34328d14ce62e0817b0b39109e29e840526721ff421354bb82f61362a5cc5ef04a61a5c31c54b780461edaa08d411040552d60be9490a9670694a5254b188fe10caa57c47908b1503e0be8729090a1662400d40f100152b607b87b6a50b0c8c94254ab881211cc21754a988fa1652a53c0e709420282a52c07d0141528e2308440a1d305640df90e90279528613e8078842703c4109545d8fc21e62096c157025a5172a4fc1d72575527603d80db0171526e311866f0d8952669c18152a92f0dcc3715495810603bc055549386d21b8aa48c27d0729523e0899466a91b005c00f8078a917005400e80789fc73f8c0985489822a04c2a43c06d00e21672a42c0070141520e0998fe39fc60452a40c4b9085d51fe1a88fd8a8fb021c0448656a65b11fc996540b84d6502aa3dc1cb00fd1e3e019816308da1e3aa3cc1e7238951de0b892ba89b300e407b8078899f133c26a865689af103421a42df89ae136432b42d385a60b7c32b547582120d0c09542b7854a028a156c2ad0c820adaa39c04528e31dc4a37c7e1070551b6038806f086651ae0168234a8d309841c1546782ee04c27ddc0711f754b9e13e82750bb504b6973812ca8cb12cc35e85229f8b04047e2435586aa50aa439c87319fa068c68249bb93a226ec1f289b8814b038c052531981ba4c628bfc52f22fd518e024805d05ee0c4aa30c34102c204aaa2fc15728bb041c09d478fa10e1e3c096545b81de020c067543ba8760802a2cc1770b39515e0988360a6a301d49a8545586c20de49a2c16b2689514e0ba9330a8a3008c098544f81e60b6c189544d8106034aa25c17d08ee1672a24c06f00da0e52a23c07500ee0e52102c0e9040951163018c50a727196c9c9544382e604da41ac13d106a15eaa20c5ff18b9293e3018607149d50fe0898134a87b2e045c3842116f950ee3d68791027550e67d987d4a86f056409e47fd8ffa1e5aa1ac4850c6d50ce52b860114a150c606284e0a4eb49d454f542f8746191c2d2542da1a215023fcc7f90ee1230e3bd809e91832304461807894bf09c41bb4a5994a6297c2ff8a58a85705d409b542983f62a52a13c47d08654d7e07d935e840b1dcc10254258c5a1b0aa11c06f0429508642490af073d507e24685a2a83b040429350838cfe1c1c3a6457f88f2420a09fc3950e2615fc09f47758eea15eaa0dc64b0c9e0bcaa0cc1710aae505e23b8598a10709c48415415881210caa09c5590dc550463d7940f8f1604aa102c7b1040950362f8872aa817086c118540986560de2a03c331052e0edaa02c5e104ee1762a01c177025d4e7e374939ea803354476c82a51e014ffe07c81010979490607f9240a7fb03c48e253fb809601240fa53f981fa44f29fbc4930a0a48629cbd39711214f2e88b8ff327ea09b49e553f58d22186c36153f38ce24fc61eb9292a7df224438e53ed8e1e14c490853eb8b4e47f681e88b922e11b368fe874a8d971b3432586caa7d319cc28a86c2a7cf05b40a953e59fea16929f1cff521c9415e34f9056a2ff20fc8724fb19f6245fa8e1c73723861c629f0c5e50e3210e42b2855aa3a71a0430191d2a7bf1a7c3ae482b905622829eec8a910961aca9edc4530ab5081e3b98206a7b3181c38c53d787e61d5a9eacf5523c23dc29ced39d0b9d4f4e139830ca7a34e7438c53cf8e324f368e885e4a797040418653c98e3620f443f53c7824214da9e2c6150d221b0a9e1c2090b12171a9e0c86f0f894efe981874ca37f082c8df53bda42a10bc204855aa777217c422480d901a21829dcc27704714ede23f8436a36b46d439753b58c2e1cc29d9c81109894ec61c085650e5d4ebe33f865f09ea1aca9d6c28507394eae2fe82f90d694e4e33f87070c0e4e4c3a651cb916e22d442f883d0b9e1c6c11291caa7374e6c45b53a9864a3ea41af817502614e9e32e873d07aa2b7243ec85710f94e9698b88b4a747181c2e793a1a73a1c6a9cfc6070b994e7642b8892a737212c35a539987163f929cbcf750e954e5637983c70e714e4e80b86b2a7231bc439b538fa71205c40a9855506e64e1a9c6c3ff02a54e2e317911500f14e2608d811d270f))) (q (q (ReplayFast.packedGroup 6 0x58a610d8252ac4f19f430187090bcd589628184daac47437410156218cee1762974d2e902755046084815f2821587e01980370a85587630187090e35177633b85dcac3705fc9575619881a4cb2b0bc18d2b89585608a8134aab70cb4aad561389d65362b08c11f03291aa621086f50916197c42f880b10ba424c35484a2a50f1bfc943463186464034827834f04a2297c318560f87f64afa216c705085958360a881eca10307c40f780c32101582e40692ceac13209c36d56078d0e2172b02c7ed0741580e016842b2add225e3758896ac0340c43f285a50c8e0e82accc6eb2b3149562969254abff10849cf55fd810a0672afdc25106ed57e60c395b8aacb09441bd4eafa67655941084dff9d5e06ac6ff542fa0ce3ecca1755f78f4e06d2afac1db041957ce35184da912f1c2c44b55f1823e0672af7c0752bdb01cc31d52cbab724b2c0dc47f38fe61e6243ec87d0d6557ae13782ecabd31c4444450a18cfa181c32d91bb2aee226411d884b2141579e11d838106ed5746341828b0cbe5742af2c6990bed578e11d83812aed57862b48540ab7b1a7cade55df88fa10ba409c43f102621d2aeec18d2ba3122cae855bd892656f223fd36708fe176aaedc40d08fd495e385925688ff11fc2174f8987be3e22aecc6950d8d575ea248fd6abab027433682b2aba701cc036830caba3400cadc55cfa496571481887ccab9b19b442e55cb84f20c32205c40b0939572671c81c51b45571e69781b11bc5393e0d38e4eab8b14bcae1c48d0b4d570630186b4ab7f198445255bd8a0613827c9c7051f2556ee34f9050ab671bd421095b32b7314bcadb53a38cb64e8aadbc48b0b4902aea3e80aaab6b221442c55b3a7761742ad8c49320d556be05881f2ab5b03e405755ab8dea196c303852f0842122c2e693bb0b4956a630392a2ab4f1a0c35a4f938cee17647c985daab4b08b401755a387de3e22402c8051d3d5686ab79579085d40ae013902aab3f0fd4aaf4e639c9a06a469348059a7a0684731405b80b6201427d559d8bb6177c23984090cee10baacdc07100ea0832accc70b0ad21c72acbc5fd044a176aacac04f08a200baac9c26f04a5564680185a4a79b4f3438d558f82e2054aac6c6332b1703f410653b98d3a093411193b90bed5626038909aab0f14bc2d25585809601240f9558382020c5230cc61904e6176a84ac4130a6d08ae82e819303220cac1eb86750e02437c7cb8ffb005a14dc827824f04550bbe177909505ed56061989541077d55fe31c85daa973092c1765405a80a18e42ec4ffb8cea1c04ab7803f2af21b8c08f9029081a195c29b957f06ee502ca5c8ffaaaff1c0433a957925ce08c41ca8ffb029252e41bf557d8b3205c40be837caaf355bc03b847f2af155ee8208252aaf308c42ed55778e1219f430185e723a21c6aabac661056508ae19590df1f2e297c299803d281600bc1bb837f045605bc1ca5573804e14da443c52f110d46e68208f818bb63e042f04a5f8bb6178423f8f812372297aab8c07304de04c41b151d38dd6474a7c9c22d1f2555be2f09405046155b643485eaaad71c1c3878caaaad319cc34a8493226e136c3fd9415097941ae351906aaacf0a4c1fa83be8c93122c324885d215e211443c5033a04214c48195457a07a168a98dc08501593ea6192945702263ea498d8360a8af0c949d4823300e609d4a2b556584fa11e431d556384a24cec1bb85fd07021c6a9d5c69d05de4eac2fb55618bfa1ad2aafc2931fcd557606284dc822304440a9555b8522092c111555985f21b2aaabc6630dde173aaaac24f044548fe245923f2445554e0c19064aaa355049bb554f8c0e55369d29082998f1ba43778cc6a73719fc32d90830c0e4e6aaa5c281229d5526332822705020f3c43787c5056954ae82886532a55551e34e933b04a217f48505545831a1d443a786450c861b5485d554384224cec22ac47908a91ea634680b50f521d4aaa0c0250052065a9e0c2ff05024f0415953c9a7921ad2a9fc3d105020bfc7c8914f0f971f2c45650e18a364382a9ed39521463e2a9d6c31907864eb29c5c62d271554ee130946ea8c70184a31532588f24c928b1c04f22c53fe62458ff8aa4b19dca9242f583960bd2874c10d21d1109e23184269ecf1c1c7b3414380ce050a9b6c27d26d946be29791aea38f1bd48e350cf8096433aa3ac16128e90ade07282b6a97309c4a5c5465890651929b7c15f26dd1e0e06d8782a68f09f49a3530187864c0297dc3d125f546ee38491baaa7311f42cc551d81f25472a83c4792a0d53ae23c94ea8bab09dc2ea548188fa52029cfc65b273d4cf61c5933c90eb1a1c43a53c58cde4f1205dc0db017554de1398232a6270384989531181da4c428adc70d22b521b60ab886ca1eb1c3487a42d584da0b52a9ac27910b554560779514aa6705cc9985531808236e2a0ac47328295136077944caa5f0ffc9ef51f588e647d27f5c4731fd53f7e01e8fdeaa5b1a8c06682f6aa570fcc7c7432786520c9a216c625085954a60c385a2aa4f52ac2fa55258c2a4f1425885d8aa471fb41d155218a4a1d4aa8fc4850b39431613c90c4aa3b09cc18a551b84e608c21aac17506a915f621794c5086515e62bc80590af9546623680ed0ec5545e07d80ae86ab0d54a44551581064c8c35180ceaa271a8c8e2551180ee) (ReplayFast.packedGroup 6 0x61c61b87030a5e311433a8e65189e3c8c422884310921f24411882f215e150429f90850a96105c22f84050bc2089457b83c9050a3e7c15a945f0ffa1092732c703072e1d6c0b58c4915ee55348cd8b33061e0bfc732554d823e14dc013819ca7271414ab440bf817e55341f095cf189e4e4c62487071416061c2d78703064614bc37596a915320fec599868d0e9a22cc81896012b8a57e42d283c11832301c31f93f72396180462355cf8b5e282caa683e107fa2ccc1ff8a992b9e0e5c0cc9706aa9b02fc2e483230a5e16bc37587132a9a313cb7e8c4927265aa41f28a9916660544b3795e3188d5bf63388c4f1416061c4af895b06465aa454c8151201a413c1c0823b085a311c34892bf049e05ac599915f07ca53bc741554d9416061c3ad93df1892306432d95c50d021234422885d05164a168cd8b32817f1bac2d797050e0e14bc5058c45030e2bdc1e480bf07c258044599083189259643a640bf86462bdc33a8a0b0e0e1c0c05f8c492dfa3f1c54c8151201a578c1c0834f188e176c95f85fd16660f94aa640bf94160c8c57b83c9250a14cc33a818712b61c0cb2c91b315324034827823b2e120d3c2ed847f0bfa185405f8c471666456c1f2960110c95c261aa8a0b06462bdc1e492850cea257c4ad870306ca16b411680bf22be55ec599869107ca53bc7385705872e282c627970507c20ff41ff8b3315320664ae7970798922ccc0c38af7061e0bfc7345705830e1d6c9ef8c4918325714340848d108a2bdcb81c2850cc22172b80c3e121054c56375852d26295bfe19c874aadfb0f9c7cf96fb9f1a420ab20c52d2c815be64108864aab3457c2af543986320a1411383a328720d22254c09d0842199c42f880b0f92424c25495d50bfa139caac52038d22480ab7bcc49189e3f3c5e156f587021c7a865c70b219558c6abd837aa1971bac2968569110a432a19cc6070cb61c1c37588b7116a58c442f883d0b9e0ce438d56f38a4a16829cdc68d2d5d4e4e30387070dd6420caa7939b272622dc45a88b32c620994076885f107a40c418c939f2bfe1c6423481690706448c3ef880309f55bc644496ef9086167a868c54121a2167ab18c6070e0e1bac45b88b510be20f4b188888addb033435196eba0d6195417956e9829e00bab2cc68d0d0a2cccb2c8c46abc70c8c7f295e306fd3f067e08f98ab9f063414586930ce23df460c96172b9e211417c88110d92139c26456e7abce5872437c68f091221bab72c3f317855b860c68f770fd642bc81e88ad2dc158d62469634adc7060c0dc56e18e7218fcac356df8a5e04a43758319030e0f14b5f85a50c8e3f041d14d1b9a3622d2b6ec66f0bb15b6e45388230a815b669a2837c885756542158414adaf0f7cad156d58d161d2ab69c60122b547fe85691ff27b55b4630092a2ad9f1a142f550bda0621d9c85e9586ad9b0f9497056cbab46501c12956c9816a359ab63c3f30eb15b16455924cad87461c39d544b8aba512c2b156c185160e8ab56c7052d5a0d8ab5fc3190dd6210c81e88230fae15041a387150db55af61e6873aa4071c2c2b4852d105e20f42a59203112d4e5618c8fc3272955fe7fa927eaaf308c4abc957ead7755e4b338078ad7303c406852ad87c64ab2197c32d065d5adea8b95ad0d915696b3395a4ad6b0d3437156b3807a00ec1b2416b8e064cca088c16b02215ac6056931b05324172a93c6912a4d5abe8168894ad5b08bc11682529f5f0fec7d755278c2a549c2ec56ab819a0bb2b54c18d253e16829dbd3b7086e11ec36156a7a07a2252914d2291e455a960669136ad471c047cb56a187f63f92b4fc1f3019a45028e8c52521c910b630091bb23a2456a05fc69704960e2419190df085a4a147ed915f061602fab4ec52524fd5a6e0f981ef0116034a837c04d0ce61a5c96882930496064483756998d2e41c2b4bc07b01b6028ab4ac4790ac15a4ea2681ecad2309b418654dfa9be44bab08d4ef2c215a3e29e8f18ad1b419cb0d518ba316448a85dc18721755a2e1ff875aad130ec432b56878c2a1b1ab42c7ed24fd5a0e2829681892612f2b3fc3ff0eb959f60c695b8a5d3041c0ab92e8acf70f5ca95567986be0d541b25677a9de57c268bc1b11a2d59d61ff900cace7521c89e5197a32e49fab38c1390a990b96172808d09c93ec62778fb1224559be75795faabdb547c24295ecacdb1a642fa53158e164c5444b51218a821c840929120acd711f421b4fb99f725362429c84b10a559a638086750bc1599e01f803d0bc15696ad2847ea32b1bac21091952bfd59961ff8756a38f14bc8e3566382a207ca8ded447237959861c09598abc314b4af05411833e504292bc52d24ad597e40584a2acbb1a1c246885cacb7053c29a8122acb3185499d56418ad2225cb20853e82df05bc8485657a8fa02b2b2ac3df20b1594e0c385a4aca31a6c2fa564f8bfa592ab26d34527314eae12693aaac971bfc1c5873087770efc1dd832507bd592637e956eac8f11bc3b9564588425362b21c6a309c159062fe84170bb158fe2348580ab63140cad8563d85260fd41dd563b82c21502167c04500820b3ab1cc6772a1558de244885cac6b1a3c42e5633830e5712b18c7190a724e7ab17c19f0a8158b6026804f0bf51f0611f87c10f2d570633e95c0ac37586cae2562b887217aa86cd0d909f5)) (q (ReplayFast.packedGroup 6 0x1a7c6298c1b0c06474c61c882b0ab615948e1482b8cba10e441585e4aeeb16ec2dc816501d651c2bb9c705166a466cbb6976eaee319ccb4c576d8e0e481cbaf576baed65db4bb7c70518b15db6baf8709240d5dae3828c50a3871c2432e860323855da632e9627105720ac39b5767a30a1322bb2c0f1019d5486a908f22aec71234ba5576187f21d62bafc7030e0a315a9d2c707274a08aabaec6810d062d42badcbc5177e471c5dd47f98c461b2a150c2a1094d18463fc861086730ce41155759912a4eec93e575788ee1162959d01525661d3c81e86d522f15d5607e8314a3c72154832924f0ea240f4367863d23c55d4e37397518e0e1974937574f83063962a50c48329415d366dc81c51c915d2e3459032ae9319fc81957478cda02747fc57458e0e1d2a9add123025214bca1650098ea242fc459422184420dea7d7c1510d4603341fd8faf03e64d6c804824b048a5d14983904d0aba024422386e105e6218c1bc574582f601e423b96eb89021372804c3fb2012413ca96844d052a0cba9adc0cd0d4603fc07e96eaa3630094014819c8f7f1bac32e91b1112d1e563ca87bf26b55d0e03d80b6ae831c9c2aa86e2ae7f122c336809d094a119c967412f82e604bab9ec027004a56823cfd0930842582a0c7c0ad26360a641de401380261e7c0c7573b8ce6559c85b9698ae73141434a907ea4630a4c91857378a624392b9ad4e518495cceaab90f124455c8e3399722ae63122c42e45f7a022502c2fb4f8d87ce3e32b68c6672da15af637896bcac0719dcb015581852e56020a1c05f02855a1e3379686a4fb1bd493e56cf8e1a5b3ab41c6732d05424e37a9092998f1bd46635555865a5552951c66725454d1e2429346ae5f3f5403c804909b904fe0ae813ea3971ba48e5522f8dda48baa39c03528e55cb6037863aae5719cc3625729878a0f24573572787922c0ab92c52f1f861ce431f888910863deab91c5150d915c8628284daae2701d4b89571f83561e0ab8ec18724fd5c6e818909eae33011c021854eab9b1c0433a95ccae2f19d4b3354d988425362b8ac0cd1f693ee62448fb8a9b313a4a6c571380da148ab88c68109de1acab87c4170bfa4682b86cb8b16360bfc571570b98b2181c6335327820e4c9a218c3cd13a510262048430ae13031408157078d2a137ab82c4ef0d6d5bfe27a865f0d6d5a1e3489686a4e31a54938483582ba20d2b30c4f1098958de3349636a7b31ba49ec51ada35a1d4a8e8d1d12cc15bf6025814721c12776b7e8ae5078a2772b7ec3c3079227bab7cc187142955162b585b89f1b45d47c69544917742bc45d87eb207a14c43a986430b4d5bde04e866d09495b9633890aaad7f061cadb569d872e0f62b37c4530ac52e6e3458b9aacc31a2c3a9561b8d1a586ab2cce091bce068c0d78dd72656343a90dd21b0fd559060d48d30ac371a2c5a755198d6a1acca8c8718ac031454365442ba2be40bc215802ea56b0bfc95a55e386ba4d142ae55e18e0a5732ae7c0b51b4d57363759640ab530f3cad2c28105fe57528c3c3cd2d7a06048c3556d8e0a5692ab4c12506b955368059222868f04a41e28346a9bf1a54a6f5527ab2a17eaa51c1832d3a1d2a9e8d2d9030655fa9d5c6eb2bc14ea632e8736a73f0c941b28113275149ee7e19222a453113420a52258ffe528a904c6710e02549a418d56d1061473e14893aa874b3efc1d24f838fca1d9c7c1839ca3634894449501f8c0e4f449cf4ffb87ae3f9c32793f09d1b0a1424495cc9ccb1bac8d8495d85fe37e2155c2a105562172115c70720f902fe50580bf0a5e2f0c11583e107de0fc4b728b331532313c34681830e0e5bcc3a9422b817e2f0c505852f0dd608ac61b85690e1625745c281290a82207c8338f75224630647329209189d3996732905703062a624aec22b186e02fc5e1832b0b5e0f5caaf83b9166605fcb3d8c4f0d1a256e79187fd8a4a4082115c0bf178616bc57b895f12b6282c297875f170a04a41e787fd0e0e08ac6228667044e1da4603895d224630649c98c490cfe5bfa4aec6eb108a210c42f88230fae173c4acc5410bb71c5c1a5422b8ffa1c1c50585af12b6257c05f8bc30ebe2e14094832b0a5e1bac38987010cea458496183bf1ff656048a6822b0476502c12796590bb6178462385fd082e179cb7c85428ffb282c2d7895b12be02fc5e1875f170a04a457b852f0dd61c4c62796f71f9e4f7c3308c192c362114421885f1016208c80f8543180e105c33c87fd2b5231123fec75f06561c048b0956f258608acac0475f8e060f5c93d471f8cfe40821cdd4ef03390b968e7874a817f02fc29785af12be282c5c2818702520f14b6f96bf0e0e1c2438595c52bf216946278c47186e306460384871cca1a64229952f0cf20b9432b40bf8e2602fc2c98a0b186e061c2b4870b07360f8438f9229189d1c7e5058187072e0ffc0cc8e8c873702fc61b870b0ad2282c0c3895d12b21c4c2c983230a5e16bc37587fd0e3e313c791884510862124411882f107a222485785410a7e421418f831d024a106c09c954d0782211c7d6917515ee0e6c599945f0cce4afc3c98c470ebe1a14248885caa9b1c0cb3083608e3f16bc38183230a5e1bac3ad8c490cb6181c73288451086217c411883d0b9e150438f8225024a0e041b14e65ab8a4f7c60c47fd9416) (q (ReplayFast.packedGroup 6 0x15de303868305fe4c722bac00527ae304a27ed33b178d10c66ff8d4c884724bc48488af118d0e0e36e97810a1a5e521a9c601279d0166008838280a743c48ed40518d2a136a002c82b193610c41a9857f241600143838be90d161a3460a95b1165d001664d857f10561c1c002868b17d1001664d857f10560014aa6822a800b15fc415922319361c1c2bf88a11eea1d2c34686450e9e22ac3b588a7107a22a43e4885f24160d4c24f8431037a20ac38183350dca01440028cb316a65dfc63f4005800a4972028cc9b0e0e1d2c346920b08622cbc60a894f12a63ebc61340058022001402c805100a615dcbba40118c1e0984aab40058cc60e0c3ec87db0fbe1f843e9800b0fde200c1f584fd0e32555c2e68575006a108c00280110ee208a41e5923f0b7a03a407182b2a47f03b407382b289fb183438b85b90b7603ac27e520b99361c1c903857e8f3351bc3cc483ba0ce482a2bfc70319360d4c619857f188220ac2b4930318ca1c1441d9393184520ee2b4930318ca14b4383868b2daa20ecb6988b4a31b1c149c94b0d8b263dc22bfc70318660d4c2188c9b0e0e20ac58695e7260631942bf8c232077448c29296d48aff054438286ff0dbe1b7428284930d2a5ce426d944b0afe0dea586c43106a6326c41587050e061b747d58565260631949c9870319361b742188fab02a25e1c21c858908ee30cc29789770e0e1b7c611848d0d1605448e8859f07c22114806904f10223f6c265820b2b5d0d4e2188c9b10561c0c36e8353182230cc8e391ef0aca3eac62043998aca3eaa1a9cc9b1056198c21887070dca0d4cab18c03129e254c5df903b247e463460a926f0732309c7d797a286a7326c3839207193610c43838c0307e2405458683530e961a3459755e78ade02fa53bc667114910c6af3870308622a8a190c3210ec910c653b8431116640c493f87032bce060c50a44318862579c64d87070e06425c3a5868d18be5db459e56d3a406317a218d5e708621c0c5e64b0da12e2c3445a4b1f8d161a3458f55e794ee558e64d90998e0e481a5f4d54d0e9510c664d870710561b9436f843117d2198c88e90991ece229c4508685107a3dd43a783e107ce29d4ab18a9c97d31c0c64d843117d21c1c3a788b30fca45d45514b0d907a219c64d882b0dbe5b4caf391ba88632c341e5843097d30f9c5514b0d8e062c041e48a1494ef326c383882b161a29dc5f48b0d2f3e29dabd1c66321322cbabcfc3cd140d29de53b8bbe97d344744508f750e9e0f9c54a4b0d94ee1c0c5608be90e06326c1f38b0d0e0e1d3c45987e51f3e28fa53bc7031866326c383882b2f3e488c4508f75212e1d2c3468a76af4319fc3468b54af3f326c383882b0dca198c911926f11420f841f48f75212e2cbc1a9c6df1f0e0d4c61653038e0e08ac98193d8af3b1c0c6194abfa6762d7a53bcabf2eda29dabcdc18720c95e6684b8c5caf2f16d4bc8c7030b5d5dfe066977eaefb1c3c52454d9a0161d42406c80d29b14bbe2b392eea4fb0f8c1d04c9b8dfe5e446358c9b24f95dde1f2875099375ddc64d87050dfe4e4c6105777905647a4bbe527d8dfe30c4415977d2eee1bfc60786ff10be20ac93e842110165df43318c9b0dca2bfc150979714250a8632382a0af2f0f54254579588a659bc90c92eb029e412a853c7510e9e19148534fb988423ee2bc9c28b2c695e4683c8c9aaf1f46ac8914fd1879a3f42bc6c821109d184621086650c215e2e31b86caaef3105c2969778af1314bc21085428b97172c76b57878dba158abbfd1370b655de62b3853eaee71a2c24493208c2313a47dc44a7891614bc33284212eb222548e388451086217c405885d1046424c25384a30d0a150c131846f01ce058c308560b8842582c93e4831827208ec418855099ab17fc56a4cc3a44620aa64dd77910561c1437f86dd2efa198cbb98cc32f06481c81c8cd50e1a326cbbf8c5aaee75df4415978724465dcc4545787aef21bfcbbe882b0cc61c1437286dd27da32ac91190391142320c7ba9097197a5dfe34d90ad08a647b424293daaee71bfcbbe882b0cc61b9442587032efe5dcc273977d2ef21bfc41592231142419c7bd8487240e1c34bc18c3f24323172bc2d29b15415dfebbc86ff2efa19fc903870d1056198cbc186b30bfa5dfc61f90ad18b95e0e3879206af031a6c38286ff0dba4f6c229858523d95dfebbe882b0cc65de437f903918415dee33f8750aef35dec37f8c211efa5de2bbdc82b2efa198c372918b2ef53e8e2ff8874914713bc9c888a31f455df637f870318d1204e3888812aecf5d9c44a577b8dfe30c2abfd57f27215de637f8c6aaeef22a49115773986231a48c58c20aedf4e4c2d8482b8dfe1c144158c54911f419c7d9888e90571c144158c2aa3ff1b9436e91feaedb0fbcad1835386a657ea415d76d10555d7e32e939090575dcc3828bc50e0a5d7cbb7882b0eae5ddc1f086e51536466c59a828b230e2832bbbc82b2cca5dbabb9d76f27ae20aabb5d5b91fea476aafdc6df2bf5546635f8656915f1a3414583e5079a22bcb5e52258dba3eaa415c82b2ed51efe02380452d9d08f634487090a5e1974301976923861cdc98e87bf008a08f42b988a9114e0aec434884b2c6a2174411883d0bca1acc247961f244a5462415d7732ebe1c1437286dd18a21c2434487550d26) (ReplayFast.packedGroup 6 0x33bc32d89b3136a15fc37286dd194a4f6c2ad8ced08721c2433e85e510ca219c434885710fe2264aff85cf0d6a1acc8dd826101da016a0c4c12b0b6a001400887030a5e0e6456d89b3136a021c677857f193620ac19a86e514d2060c8ca8c7b0312329414e81b31132225c9ec8cdf0e1249a467641b38cb6217c2e685cf083e06ca14ec52f0c8619f42d28ced108649a441e889719bd06ce42581830a5e1ad4359825f01da13ec40b88150f721dcc3bd824303f2049c42e8541092220a415b87a703650626297865b136626d419a8681091a448c0c4884510861c8442f884b10ba208c2e685cf0d6a1acc1218539083e09840fec4f10f7506264499031224504ae00280110e060d6a02cc52f2332196c44c88931136217c425903110421dac2e685cf0b3e16842a085b90b76107c321810909f207f435a812b04be48d2008c82b244620ac33180870afe001464d83350dca22a445388a11156217c41e90670ed6555c2e68897006a107c0c48059135a15d467095e70e420044bba40599142419c02c86431ef5016687880588487097c14e82170451016664d82430daa06242bf88a7107a225c41188a91096217c043800510560cd4372853900a6269c4cb898d06b25e04af340538cc61ad435980ed2aae097c2e6841f006a014c3b9881709f615bc02c87208a7315ccb1d872086b3001438286ff008e269c4cb898d08a642b434d8f6123d9016633186b50d6603b4aab825f00b21732121c18906b220ac331857f0dca22a442f85cd083e555c01a8c9b114e20f444b884b1142014c00287190e3642e4af38573002214e4121931d0d6603b46ff84fb0f7a205c4cb877280b353043ef80588f7b13ec3de881724d2269c3b947bd89f6263486445399936229c41e857f0312225c4509067010e001466c8ce923fe200a121c0871152217c41586630afe1b942e681891936229c41e871b0e3215cc29c927b04860e0429e95e70aca0d64aab8225112e228483385750d06021c1cc80050dbe1ef46698b612aca09440888df28f7b1a0c340867b073200143e987bd15711f4e00286dd2f02124c28189a9134a2dac26d84e10aba556c22680cb2dd11ef63408643000a5d74659976d0b4a06345f14575800a336467497811005090e415857f2aae086464d8011066a090c3de87d900b1062641586630afe1b94454885f0b9a106caab80351936229c41e88a120ce021c1cc8005066a1c2438c853924f608642ba86430cfa26b456b85a5031606340c483208aeb1b944158c9b114e20f42bf88a910be198c38485cd0e3215cc2b2841f112e212c4348087000a1b742f284390fa61acc2ba47d399361c242bf88a910d2179421c85e7114e20f437287190aca20ac42f91bb0022555c00283350dba51cc076931d0aeb156c66c43599056198c2bf86e51152217c2e6841f2aae229c41e884b10d2014c043800519360cd463c857518ea1c2433e902723761c6435a86b304ae15cc0769472810f1f4c5f4800510561b9404383c106b21f4c331978f1849021e8c6808706b314141ac86550ce615fc41586e50fa6198c91188a910be173420b84bd1a9b1fec89b435b87322b6c297835b1935262e331918a810f14bc1ac86550ce60e642bf8005193620ac38186e5194a2ae43318d4d2446145445488a71156217c411883d0f4a555c2e68897044a105c64884bd012e021c519818323ae1c2464c91211466262c36e85650a7a15742ad81b9029e56541e6955117c5475e64d86e50dba1c6438d85650702578a1acc673073215fc0028c9b10561b9436f86dd29ca0d643e9918d1572488c45488a7114221a441e9067112e32448eb9587090e190c32b8691196647c638493e0a3af05fc0c683bd17c5463641587d3244643c64508dffa0ce448a6a6d5e7017e198c9c888a9114e217c411883d2aae42e439082250daa0e04ab4854086b702fcaf3919914d10d66381800518da0f04a728673073215fc0028c9b10561b94331911d1152229c45088ab10be20f483387a50b9a105cbc8851506b60d6432b84bd0d22025c65987090e3214f46a68ab92dc628ca1add78f13150d66372882b193615fc33183c1223a22a442f85cd29ca0d64453883d0e3214e424388a120ce167a1acc651193615fc41583c1223a229c41e88971142419c331835b06b2001436f86d50e1232ccb168d4d090e3244aaa85a5205e05fcb2d4d4d8dca462a661c19907565022659d12319310e663e98be9073200148c68cb3184a448c81e88ab25b22c0a659c005142d31fe04b937c97d30014609857f1056014e029909287332fa40028c4302a21b7464d83990afe00143728c7f114e20f439083811fca32cc1fd8b3e996731fc4538151000a3f941f88bcf051615fc0a88fe507c2326c3e986dd07320014372883d0e321b5c63f88a11f660e7464fc3cd142d31fe66187d297d320ac3818c9b000a15fc44b88930ece2fa432d939118d92fa69118cee8fc30f8c8f845218d861b1408085208aff20ac3e985fd000a1f8461a92230afe22846219067215a448c6124803a246327a3f0c82b193618040028c608fb71c2c8eb47d38e060014636460f81e60b5cb48457f800a326c41587052446229c41e889724065c2a2bac005182615d434c967f152115d6415857f0cc615d4372875707c22eec8cd8b2b23e2280a2bfc7031821))))) (q (q (q (ReplayFast.packedGroup 6 0x93c0948b3f18c21a2492690bd114e219441187d70a8249942b286d72c5615824c2c3d116050e660a895010b0e3eac36e85330e563f548df950685b30e64421401b99d205441f8832b0b2e4afcad18065007200f401f806b229a3ffc137801b05b20c541ef80050b5e16c49f4968326da450200dcdff02a20fc41958597257e01ac8078ce900ca00e401f801b130a16c200dcdff02a20fc41958597257e31e40358fff22ae006c0ec93472d3d26169be85270b7e170cb4f401b9bfe05441f8832b0b2e4afc00d806b201e115c67482932b46100401e803f1ffe0e048a6823b0ac61b742ef83df220626644b18cc70cb6267c4d789b1207226124cfd0a112cd266663189ab133e10b44cc4dff82a20fc41958597257e006c035900f08ae33a463c803d007e3ffc34b915703b25a7c2b186dd26da5cac2d84ce9918e165cad183d712320cac1f890df229a3ffc13785972b460f5c03383950df637fc67489009bff019c03280190cea5aea674c94f007600f40948ded044e258a670c8dd079e249a659c46b234531ee53b88448b2f0fc400c914d1ffe09bc129875700ce0cac63d8395000a5acc1eb83c1120224244b9897d12ee1a34383859699371c9c2ae4c7b87e205449cc914d1ffe32cc01d803f129e231c48c812912020f3c48480652b9600641378253007a326c63d896d05fe37d46f48745044e59244b14cb387e205449cc8019229a3ffc137825300ca0f7c2d785b1200249a432786552d36170c97c4c7b8c3631ea64dc6fb26aa161ca06950098f742b4b4d4c7980ca00648a683f11ffe09bc19581512ace0efc12981ef0caa4d540f78065002a07d40698453243217142b04c758bfa53125f4c7070dd6579c41d93ee968b0cbc37149b58a62489a4d9c62d0c5e01e24d6c5bf09b926a637391c2934f3db47b184c31b71269624984e4932f018c02f859493171a540278049092642324c1c617178d2606adf884492f3356c74581a51c2d25a63459744917712348194871a0d6414a37fd06b0dfe5c522fac61b0be9215e1e9841e90571bec7cb48298096013c2b148219306260401747a987d21ea240cc5491c9120564a7895300f1133623a8fe10a46133432b480d8532408a401c3c9013a486c7ce4801a8924d523f1c3c51f191f7e24585a288871a3422147d98e1e22ea3e9c66b07aa1ce23dec37703ca0dea3ddd04f05dd1ee62469737230a132a3b2c1c11b4d1c8629895c28e07124cb2146ff88ea1162306c70f0ea515fe369873886b31c441ac45758a5e48322b9c49b0192139229cc187246513ee145924b220a3dda271c7e30745123e145927c88873c7c22186d3263d110e3a686cf1e3d107e32e873888370f2c33582850fd622ac0c387390da60e8a198c331052e0efa1ccc7d706950e0e24a977086b7419c7ba85a30b42190c36a875286b31a1c80343538e1a1b32190c66923b90c7e36c86d507ca3efc7e5410f83de022c0f9410b800a00f401d836280b3141ca184053800a59e2008c26b2ae1001619a86e51056001464d805300220c74385852d0ad20164331922324f622a445388a110be208c417883d20ce0d6429f85410e3a1c649ec841b02160584300810f043341e454f418b8a96421422184e30275043e891852d0a9649fc22181831001016664d882b0e060c7c02c860718c9016618f8c9b0022014c18e800510561c0c37283350a5a15a4385871911222064b8c889910be424c4499031262a25d45518c1118ca196c80f8059210a152c2e7841b017e043c21c8219031657142d38c23090e1a7cb12418b83160634190431fa0f2001218ed363000908f624997208367181c3008c5a80a7014c18e801110561b944c5405390560c74331800503660ff41ff83f319360044bcb80bf0dca014c5e08a9716621f8450440539936004441583350dca0c7c303823d12922cb4341852f244622a4453885f1096208c41e853900a508f64158c9b0022001483c83350dca5e04303852f244622a4453885f1096208c41e8539047a2cdc485867d00a508f63039223114e20f429788230a7222a4425885f0d0608f44b48052863f001483c8f7d183d0c7600281b307fa0ffc1f98c9b00225e5c05f882b0e060c744bd8bcd12ee31045518b3d18be41e41c18c651846196c0fe431d9056326c00281b307fa0ffc1f980112f2e02fc38183350dca2f345518b3d20f2319432d8689051625d44bc86010e12577460881fd18461a7c281849309b610e41a985e50ae621944348857110e21c444c85cf063a0c7c2478491237654ec3b24359883e18342e6429d8d2641fa12fc1fb140d06ce3ac80048023097c415979d0cc606cc3728bbf053a2cbc0088a06853b06cc5df800508022a540c6882b2f3a097c350848d0cc61d741f08fd1140d097e12f8005182a54bc54a425f84be001414e919b16890a767be800484bf20acbce86630dca097c1f1818d2312281a12fc1b3177d090e851911c83fb063424697930fd221147e48f9883675b1c00241899f9e30ba008c68f091a40fa002c005002230d2095c665101a424a043c28103020f2493e40118afe001464d882b0e060cd43728087002233bc4da89b30cb606242b8857302561a042469123108a217c425885d0b9e1ad4359824304be07f2095c7030022001464d81890ad2337c2b985710aca04ac2da882b010e) (ReplayFast.packedGroup 6 0x13402486550ca20bda86cd4c7098643628ebc0f523ad470e07a91c288e709c423c85f10c6910262398408866706441999566a3af11d48e1c4d30a450c1e358846f060d468e59f919987ce2c7286dcf7d2426116a7a5d2f3000a52227a1c1bf02b250ea65ad0db0401015e7a584c31e85015602a8057196a04f2220c40508811f063e0813a996b1e5c3fb84408f171dec3c58cb5014146562309086a31b119484350c981e643228c5c1a121d146260d094a4906b043441a516782ae4c9a8abc05f042945362e294f0a24305b4a4f455f8096013c2af5109896a545a882d4510f6d43c60b994f884270774109407d80fa039404f47dd8f621f740b09468a1930b6ca3c50c782f257d2851c0f11fad42860bc958aa11b041c8b34b158cfe1a1458a507f8092013417b50198d6a406420f505780e60832829c0f1261d40fe0c6818713a140b60bd91089bff37fc63350239f96313a80fc5490b01401e1a8942a993f2f3c64f8c6c9fff03e47f0d48b0f6d3f2e0fd8aa4814b1dec0524fc984e2094a7dfc16d04193dde33e868119313836038806f0c6937fe59f82ff160533962e0820e996b001c9b74c79a90e31de240852698d30b7c6254c5782522e42628c5872589297e32786530d892576071815f03560802198c69722ad0b7e05f8cb485b3417c16c801b229a0fc47ff826f0656437c16f824f0662457c1ca80051f2d0e667068df9058635a2198c01b06560fc486f8fff229a05440be8c79032606444ae42df85b245341f88fff04de0cac0a896cb06620ec41cc83d7072a05f40bc8a5f03e615843a282de94bf01d4628439987e21d641cc442d89161234600439994be10b41cc832b07e245347ff826f066205fcb6583b107820e0411d8c6118da55dc39d8c671142419c61a976b2b8a5cd46094a5f85b2297c6344c5182fa450252fc42d073245341f88fff04de5b2c1e082d9186231ac39d905711425a34610442d85b210b452f86f11861297e634842d8dd61b9c619439986560fc48a68fff04de0cc40c996cb0782006c1c0823b21be0544628870d1eee10b462b8151229a08ec1f88fff070231447bb83992aee10b46ff832b04de0cc40c9817f2d960f0416c801b21be2264449886920625b3c21c85630dba14ac8af821b0e763394adb8a5f0cee31da1ccc70d1152229c434883d0e3a15941cc4f7798a21c34342914d07e23ffc13796cb07820b643b68c689bff31446ff870d05b230c49038c689bff3144386832b07e245347ff826f0662064cb6583c100360e0411d90df02a210b46ff8c578e3a1c6c2fe856504760e6443293070aba15843b3821b0dba567439d8c569bff314419583f1229a3ffc137833103260b6400d823b21be054444c88692d9e456c1cc84390bfa05f42b1915f049637fc365860f03e63d8607e95ca9bff1204870859c998f12048634c5198be314419583f1229a3ffc137833102fe5b2c1d883c105b20e040a88c5d0e0e1cec45388a1107a419c38e941f0aca30742ae94e50a5656dc6054c51a29a0fc47ff826f2d960f0416c838102a2331c1a78c5d18be316c3838dff18a1331e62d8cc706560fc48a68fff04de0cc40c996cb07820b6400d838121be054462e8c5f072a37fc0be821b260d37fe383841f114e20f438e871b0aca17f42ae85610dba5672663c2d918b631741f88fff229a09bcb6583c107021c1c628cc5f18a2326e20f8607262e229a63dc65d207131e61f88fff02ea05f400d914d04de0cac86f8151077e0cc4b2d829912b9267e74b8d31054a3a9a4c2c0bf1895257612795952ab10e66b6784390ac10b668a6832b07e2437c00d8c9b0df63e5c299916120ba064c29a802f049e092c0bf852b02a24e6489594831ffe09bc1cc940b133e0f044c28381047616b44ae8c7929ca31ec16c8dff183630545788cc7140937fe24690e5108a40f46ff88b914ee3c7e84b8afa98f72dfc5c08b8715c631ec58d4dff9086208c422886918a22834615915b02521be42fe85410aca1caa16cc9e1166a2cb456e8b2f0252571437a822705b1257664d83f10656437c8a6823b003626140a89399281644aca4186fb1f2e458482e8533032614d4017824b049e05fc6ff830f1e3e283c57d8c2d166e25745c44f1fa12e1c3445b88b310d240c48ad90270bfa404493f8c2a9bff0fc419590df229a006c4c28c9b0df645847cb905d02fe14cc0c98535005e093c62d86850e1a40b493f8c2e99d311e48264c9b933e0fc40a8939907bd267e00d832b07e2437c7ff815120b24004961899f0dba1c9c2af49b187be40024c2d761186a45341f88fff04de006c195912b0732437c4c286fb1f2e14cc8b0905d032614d4017824b02a24e64a41940b2ec226c42d694e518f2326c62c8b911606331e09482271bd9326e4ef8a3313c2295463dc48d18f6448a63cc623202126c61f8815127325d844c2801b065644aca41914d21be1bec7cb853322c241740c98535005e092c633830f16062e4450b8b3f12bb04a44ae4985930a5d846364985aec22612198d5670662094a4d7c3df077126ae016824f08ad267e0c88193003645341f88fff04de0ec414b95952d9526663259502930b0fc47ff815127322e4461a89850dba326a4c2c32b07e214bc4c286f300363ffc1c0914d0476437c0a891611f2e4174299853502fe064c0178a170496)) (q (ReplayFast.packedGroup 6 0x19649b3890480cb358c6f782c91bed00668818015821625dc00a893f1202005c4848919003217f42ee88152a7e258a00cc66712da243c48c810b0d0625dc379865d12020f4417f9018802b1cfc4a3890f102a177c32f89190de61cdc275865f0d1e1224032806b0cce1cfc24f85230682005400b80d3003201a445488a11022212c35b86b30bfa0af4263843910de59b415d82531b2d0af632f82bd10dd233e32a84bc918f0bfcaa548c18de64ea239fc73f06812056333896c8e7f199c4b685df27be246400b89090cba0f84a9e83f3125d199e00d91128bbf25dc085c5df0216480a2efc73f1231042e08585df06824834034806b220641e431d410b8bbe440c1a085df002e43fc0858667241a25cc4848963036625b448082ff1e291b960d5819f1a31199e3ab95e506de48d22efc3d90b9b0d041f9875906810d4e195837e8683006c4be405780ae36aa190c0052665042e33886930d8900e61f2828b2175006e487803906a6006c4b6890105fe440c9068963002e01940348313007a1b9448c401b92e61c1c00d88b7109600e41a9920d121e1a344b689630cb6181c35a82ff1201006e487868d25424b8447483e5125e006c810895480cf0694734403b909600f401f96670bbe1964ab04039864225dc2e6890100ce00ec01c803d00d2042c1e082a3054e480c2cb8d0112320e541a08d328217240490689630cce19c448782810d1a005c00a80190e7e246490183d7053624bc1f290a92642224424391030646195c4b9810b0d220e048dd89668e7f483446a89628b9b24042e683c10e7e48349018597102a005c033803b007a01a487f8963072a089c76783411bd120562e683c111811cfe2e683c106421cfc90189268e7f0c842e68901066a33822e6c32112ee1734480920d002e00f487f891912c61b961138ed28b9b243c48082810d1a019c032806900d60d4c906920307ae258c463892f07ca42a43e2889122060c8caea8973021624fc38386e9070216a438e95e71029165e33884238df61d1a1a9c32112ed0cfe1a18df88643243c211832b0642480c881810b07820e0439f894e8643108c19086e506a619fc48082ff263a17f42cb953f119e177419f88f52f0617322eec03d007e1772467c32106a61b94490929a8b2f24741a983210dca248421180172f06247c2cb929b11c51b9637286f10dde246c4c7433f923a54fc4c74321921e0c841f488e9067e48fc00d893a86430d4c19088cf12665d444c84933927e0d4c8ed88a11eea5dea467c6e70de22642190c93f220624cc459876723b6247419088ce92675dec1a9490f802e242219fc01712120d4c32e890f067e0f944c9433f92660cfa49ac129275524ce49b91db11423ecc49a890f86a6197490183c1125e110e1f28442867f0d4c32e893307ca110ca9e83c1067d108e21183530cba005c487893707ca110ca9e83c1240624724c9d53d123117d634885f488870a2c221435386a648fa49cc6f12f1d0d4e4b68353084524d649789351231108e00b842286a70d4c19589392406042c1e083810e7f1bc400b897312122404383868d0cd64b5c39f88a707d220f447495990b2e255249cc973123224e47c8890092731c1c00b890911423dd495088e90b2e24ea1a9c01706a622847ba893912110d4e8ed8353127d24e649c893baf06255249cc0170b2e4a6c474493587ca3e2a1a9c73506a52496378866923562252491d07d1243402c9d443538ce6445200bc01722060d4a48dc03d007e19dc2f049078cfe1ad21a9d23f002e47fc01e803f12321be448088d512c6483487c86fd0bbe178430b897712da19644b383d10cfe0d4a46ac8d512012376336908e91b70be480745438c361caa00bd23f23fe005c84c8972802f24044bb801724ba150c46ac22700ce019401d803d00d201ac40a88c7025237b22a1c9730a86230690189188a8724fc46088d512320f5c37491ff0e0e00e401f83230a86042c981838112761c74b418891126a3dd44b448d5923a0f5c49b48c180ce0194034806b2d3a2054191810b07021ba48ff8707007200fc2a193030e3a25b444896831eea25a44a345438b52579a19fd2031235005e46e806b002e019c03480651029005e90691ff120e236c38386eb067e241c46d91ff0e0e483400b8015112a210c411854312425b7c09489392756482c2e6c01b1325150e44a88431046211442f86eb0842199473285cd2f1217f4094933b12450cfe033806500d201ac46a88c1084214bc44a97591086208c444833f0a85236e906899b124a1bd4210852f112a210c41185430252236a483d20307ae005c00a819d241a231c4b18421007600e401f8e0f1aae069474448dda61e2374483530f8072357a46ec09d11b94be62459032a34b010c8d252d9844e5cca962c29325a20cac83182512a5a21da93ec66f0bc13b461538ed09a5b378469681a51cad38be32e873c9c57072c7174d8b9ca6362c715527ba8421682451c65d114537361e78187287134166828ddd03423732937c0cd29f654b2932c43f1ff949769068962a47f019c032806900d6205291ac32302152416331866b120948ce06686a307f60bcc176865504a21bfa90dc1510aba4504370960e9f0b10847c250498cba4122906c7012e2d482e0cb92d0a407001419196b2a3ff466c4be51ed809a012c370837ea3bb) (q (ReplayFast.packedGroup 6 0x244c2cb8b4197e2418c5ef491397ba418c5f744a78cf61a3432285b50b5e568c2538b4b0b2e2d32253d62d094e19e47ee82970b2e4fdc5ae4297852e0a646318b5b0df6444c7cb44a78b6a129c24d8b5a894f165c90489131682129c5b24b7199b62dc48318ca0a43322e482391db0b6a48643a8867f18b6165c2d7521991724a648fbd047178e568c5b351db91721fac94e88b90ea1066e1d086d703351f5640f87d50df204a41a393b10a8117461a2833d2b6a1742204c40909ae59ac2ad51abac0a57128c9d213153945260b49470928f061c4a350fd89164f948c95043a25e16b2135c26b2c513ef633893ca9e971a4433886568d7b1444a18461d8492187487e457384f609b487e449b8d3658b48228453215a093c13885731bd6444c24d921909ca120c07a808d00f222349b991490cee1af26f5d0ad208a09c412784530d3658b48d5855b2cde053c0b8902f002a13922b9c1510ae6444c2b148538b72214c3594d01a2f6061ca914cc789264ffc079889d09bd25d633687c9101602747de497185fe569a01ac031006a00dc0198d01097237aa4b2c65d20861c7a496c6230d85201e496880692c3161c8a9492d925a25844a686f123ee476a4b0c66b11fd24b646283d511fd245e01a8033198d201e4b2897512e223fc4a6892d0b5225ac49e8661006200d401b8f4b09164b3c4b08809100e3f1c41194d323b60a1448b492d8b5200c401985970782253449e88c50cda4b2c8f98187122f1be449683d7122d483633692cea3e700c401b92cf23e6476a905d34506c5480e104820b00f14016342843f20093a5e2eb8e96a3ff1b641d151db8a5e587a8e6c70f23a1472e39e8ff52e6d331e41187d72c3e1b641a4480f8e2210fc343848d0a62203c2624015802a331a4d9c01513652d1600a8b44a3570054bca5199802a5cea8cac0152e5d464600a9270885700542155189802a5bf28c3c0152a4d0cbe00a832e8ebf00543af506f802a41ba7c9c0151f25420600a9080a1c3005487050cf802a433a8bbc01529c10c9e00a8326a18b00548625161802a49aa8afc015260d445600a92c2a22700548af50ef802a4582814c01520510e3e00a838ea1a7005487750b7802a434a431c01510c5220600a8880a097005485b502f802a412a7edc015205d3f5600a8fda93b700547ea402f802a00ba03cc01500f127563469070936f27544ed8813136d440e4ca89871026268a87fcd53054a3b6a85ec3ab07b542ee049849c9f5f00547d750b1a3221682854c20922711a86350869904a5426600a84812161423e8bb81d1039238c25f4c5b517d13f460c38fd0a0ef1bc48c34d33800a34ca64dc6831935258e02389628f17038c3c54f43821a3d0a6e6c6f71b9913ee1f184fa8aef1b9c2bb50738cca5912150c641054141c638795208fc31bc43f04011800a00421c2c4eb07093f161f4919890af1bcc42b431f8d1a0c7a7d4c6eb24a9016624980589f171bd4bc448138d0e204a3cfc6650f3d3d2e332960a9e8b1b9cbb443478df20d1a767c6f12179391633295b292ef1ba44bb490182122402068c0f501a1110622f84409c830fbc9624df78a6648a26f7c67f2eb937a606d97429b57001491d435f800a0d7a1b2c00506c90d8600283609b2f010c724463183b24ff22eac0050ba905d60ba81770e6512a637a84a8863b0c743184d63800a472a699c32328a933860028fa8993719849e0499b8de25b824c9c291277126463409660931f00149cf497d87d2573a1a3c319068d1c1637493a288ff1c1423f49778e0e553a4b9c04d28c525b632f9612840b09941024967881a52c24b1c0eb232925564aa8aa2929f253c7654955950e0f2c535494f9e7e07246dc43d187aa0f444f848e391c60f541e98ae2928f0f34b6140bf989602fc614493fa5164b7c1eb948f234d24ee1eb95a2926f19e47ee49338c8e14bc2ba96ee925f1be4978448f8302123a493c64b0c9a137a48fc16702ca1c7248ece410986391248dc0b520ed246644a93bb2125243ebaf8909a0161c7a482c177268124060d3946091eb0f741ef83af06c700141b142a78a62474203ec2a7035201f2474c0152941238e97d89e891ab00c406d876281a3134c068413b82761fcc1f548ad80e201bc31c486f802a1cac8a2827d243920561be928d06f11cfe06686a307ea4732126c0150d46114c2fd97150ae60934825915f029a158a333c0e32311177e233846f1e891776019803119fd17360bb8f4a89130e2c002832b1fbe0d8a1c2c4890d0213120a0c25b070a51740a044c78cc20a0417f82ae8133026418282ac881f005485b9070868300542c38c511f5e0544b4a921a85ab009c015819c857b03d499b42bb806a4b72121c7eb215e40f445690730b49042e00a8079218a09ec396406b802a04047e290c50e5901a616c8536807f19bc311950a807b103ca57403b86f20b541bd401b834a51d200cc6f12356561a00bc4c9230a571200ac015246a006c4be801912e600ec36b8709002e259c1f0875680770e0400c801524060f044b985df00761bbc3338c9b12d9005e00a920307821734497801712120a2c2ef803b04860e7201dc5cd125e005401e803f00764d9c4b1403b920201a400a91030bbe0f2c48785df002a00144b189730cde1b9c4b687390d060bfc01d88a880d3177c00a803d007e) (ReplayFast.packedGroup 6 0x4b5a94ec0052d6900560248014a533087411852978046052c067528f89724caa715c17b0b2927660e08e2a936f26dc4ec526d89d65d1a499c70f063224cc1d14f958e3e49b497749ed8ace3e5438f46f58dea1be44f643a3830e0e8c3f68f22a51b067c70d4e7d8916066a736c18715152a3e81f8a8e9cbf39b46e983431cbd34061458d009cf713d4ba34d1d9cf639f42508d1ca50755748ca528181e601e25afcde71bae343c5af8dc4a4e3043c0ce4b9b8cfe2e6a935c70d23654976025804d06f949669fd81f503de03c403c5255909a16ea91fcd0f2a2e385a91ec09d0cc20a1424595f90d57211440587c9094a57543559702a4770634b429282a46b01341388078a45b386c0cf8ecaa45307ec94081832bee21228dac3190a5e061ca1787d49f4f465c4599096840b05941024ed1a5e646d20cdc187078a515c0cd4d458dea3e9cadc4d358df6143e8c185ac8a1306c40d78de289cb143c2848078855319343258049009e1392151d4011a6a0a8c1548d449a6b3b4469a45b78b6e3db290ecd511c0a06ac75a521988422114421880b10464b3c0d88f8aa41340f493f4e939cd23a2c3588e92a3c70f248f15205ad2a1caa83fc64f0c9641fa900c18712b5221644287d4a3ff061c56a51f7a91652340ce51e3850a19b432451db83064b2a6e6c1291b99465e3f29031030e54a42d0864723fd435e37c935aa16b4cf47ef8cb8a1630f9c0c691e2a14f00141c5872ca09713acbb34fbd8a1a171a675c28b07ca0e8266dc16b07b1335e21f93b31089333e37d9182997b014c002807304ea52241b04cb986460e2c1b145478e16219c41e928f0bca151c38c4cab835a34c2654c113032d3286374881d107a173c38d822507020d7a64ed5e7232d32560c181fb216a168a641c3cf025202749654c81825250b2177c69d05260fbc12892d11c820bbc04582f697bb01d491e4bad9c8e128468a4ba39a1e128470b4927924e1b225b8d0f918b11bfe37f83fb0caa40bc125952c96db20ec45046158c2a5b722fdc2510bf52d9e5d18bad0df232e25b2c34f04611e763ce820096bf06847a14b5d806203948434b5781ce52ca430c6070cb62cbc4308b332bce4c0c59f8f7d10a62cb2430c5c910c216a45954861966a2cbc30395ab21261e7c43088271f1606944f04b4b89165d2248fc0eb0e3a1c6448f922c90a71a0427788529693190cb784b41981a0bfc5954b258dfa1b8a590c70d16420b6454e4b218e1e1c3461d4ad5a4020a5a55fd6a7052d1b3e36786d5216128be14b874f0ea240f495c47c1923248148e34795ae062112183c267060d002612c87950f0a02dc00380090f81279606d96231bd117ee34d85fb089e03341fd82f7052a0a44197802f0296583a410c27306bd129e30b839f8dfa1cb21adc47509a6539a0cdc18703350a5e1ad84a710421d141cf82970d22244a14bc297134322e48238c2c92271bec30d8ff327ea58b48a1872b090205f4035439f91720a5c1cf4821894e0d6c14b88b90b2e0e7e823977b18b641843a7875119021c3cbd090631951066e45c87eb03360e7a253c9a1052e22e49649047195632f4830875119061a348318b5686b722e496088b925920d6c455904720c21d3c3a886cf0c7a1a3439b891286b722e4bbd88ab094e2684830874f0ea21b3c31e868d0e6e20841ad8c9d20c6335a4d0c8b9258120865b68b4f22962d7a253c8b90ea222e4455863d094e4ac43a744a79172411c65f82978b6a0a5c2d7435b8d1a186c55f914b22aa586a14bc52f11721d3c36787510c86167c42188232c3e1a34387906110420a5c1ad977b2592165c25392c9208e47dc64a8b671342333c0c68faf15a9129e2538b4b030e28bc524906313c9244e5b88cea904322e43a788b90e1e5dec8238c5b20c21d443468c1f187a418c59c4297968222ac1e0929506b605fc45c977b2592411c3f590a70e9e1d44387829710422f1c5909155164920862da92d116b616b214bc68d0cf612fcbbd92c9208e16d462d962d122616b441085af09261d1414b86569227244c5914b4191560f0494a88b92ef61fac5a08b49214e4a5a5a4d0472ef6316c4108bdc968322ac1e0929506b605fc45c92c9208e1fac85390610ea21a344c98b4116ba4b445a44b5da59220847de8b4c96832f1c5ef9155163d264e2da85ae86b716d42d788b906b622ac1e0929523b62d044c985b50b5a1d145ae8b651fba0ea41d88e8296cb22e41ad88ab07824a548ed8b4113265dec5b28bdda0c249643a84b6586b6476c5a085b50b5a22e445583c1252a264c5ae92c91f7a41846104b5d91725dec8238c5b20c230745add739225e09ec86b830c932716d42d6977b208e0a4c4108c5b29ca20848239061183920865ad915516b65dec2da869d2c5a0a4c830874f0e1e16bc3a1874507ae195ca6885ad092e412c24a8fdd0dc6264c410853519152d6ebbd92c918c64b242da869d05260ae4830874f0e1e58b45b8874307ae3d2c2d6849720961254a7295250dc6264c017853519192d0645c92c9208e2f1cbbd90610e9e1d443878b21122645545a04b25a0c62fc2590c68d163e2c84592914b16450d6e8ed88b925920d6c90c4b278dae0d221adc35b103e14bc964977b20c21d3c3a886cf0e1e18f4346961f2afe129c5a58bf3164e418c5f04b4b96962c942cb8b229697)))) (q (q (ReplayFast.packedGroup 6 0x38f43588e4a9c0f068c0cf8e069d073a0c72e8e31039a3afa8f3cd471ac21ac46ad4e83a3ce3a0c0e38e24a3cf070c8f353fba33603529fbd3f71bf14d969b992d326c9166e5ee859aa7ef38743588e16937f27044df89c5101e27229f7ca95124a2a8a9f2c00506a21cb287fce9f1d2607046d949d99d2607046d041c593b243fc6c281c51c494f862408528974700dc0df8ba31b8a34547738e3ea7b7361469280bb1c4943fe0e090fea7af03cc08553cf9bf21ac470e4e3d9c7a39a29e0c38f065e1cb491a837aa7773a4c74f819f1c2d4ee6310807887770eec1ee4fd39bf2067c7344e9f9fa63a9a1a6c2d706f9087e1a6821e85c30b844464cd5aa8244c40cb902f19a937d62f8837a9a7b1b841bd4d039d3e34f468181af1be93a7e74f8d27036237628e9c9c9138a270c4e091d31399056e0ad80089a7b06ac0d68d3ca7670794a3b48cf8c9e233a6e4c325031d1b966e486e50342340a780cf0113c14ec61ef952a9e030f7c50a89d311c60bfc78049bf938213ac4df4d1f833e06ac68f53a3941e28144078a08a73f282c2778a04a73b0eac1ee539193a60bfc4f04d8d86460d82555cd8d155613ac5574d75808635d296ec20325ba529a969c07725a54dce038806d0b314dbe242863925a701cc2cc4dc7aa224b4c2cc4d1788fa10342be46a184361a82682cc77097933fe0b8949890e721cc6828cff1a2e371a6e4c6e51b914db654383cd154535ae13d8d6a9ce72a742ff8a9a9c030f141e98bcc9b7f047c1d5839a94b338040cf8e72949f0fe40f944778d4e11da0b0cdbf02c111de5278a5888b711dc22d4d2b834a34aa9b3c3ff03314d6e081948aa68f196c374939d27b14d064308b34921b243457f4f778cfe3dda99fd0eb07862c02988cb2d05fe2bc296ec46b08ca3d026cac047008a01046ca4f5b84e6087c3714d078cea55ba01bc033006e00c46834cf399e64b7222fcf5b08be3d326bac0471ae905860b08dbd02b6376a555cd8d15553946728944518a94c1e81784da99e703a467952dd99e603b40728d2aa503071c7054d6d94ea0bfc535496389ba11dc4b14cd581161382567c4ef09ea3002565ccd5159e180c56545df88c2177a6a1cd431ad933563038cd49d33099412c8e989ca3181ca204e1fa336362ca97945a9b3b07347284d8b81de020c96e93229adf010c6b749638d3e1ec6270845989ba126422c420381d6080c3d887b30ee6258c2ef48d5806e03ac46a4d7b81d236726b6cd8b1ada35ec0e88e1ea1bb0b4c18748c3918636726dfc15f1b7d423e1d386e2918703b498340bb80f6071408b90dd0f5e0bfc461409f80f600c43b980bb0efa0bfc04f4f6f81b214a467948d588ce081a05dc8d50f0202ea6b7c045008235ba7aec04d04da01e2752cea71b42071471a4e3d9d4e06fc71a4e27a11e36a66d48ebf038a38f2096c12d1c9135ce075931082c305840af81571c4d35ae024928093cb279427784f50f05350e6b68d730392071c6b54cf799ee3dbc2328f5c99ef11bc2308f6499eb36843c18d4686bb09cc13c835c99e733cc07180eb1a8533ce69380e71d49036e67a8d8701b6349a06ec0dd19e633da6c6c4f509de2a9a679c0e701c233ca67bcd2b01b6363206ec0e301d6037467b53379b6607147234dbf82ca05646df5313809203bc03c531181ba36ca6ced31326223672999c27304f20d8a67ac0e301ba33d2993caa10c0e2a6a881d10311f54c7e1bd8fdf0c2e5ab280cc65d0dce406298ecb4115dd243617f8b3a818f031c0814903921a0bfc48153178d3a58b298ace8b1d8a06fc7234e2d82be38b28b4c29522d20bc2987c4eb18314c1e06f8d8ca607057c1004ee3854a3b8a97dc2a515f135d60208d74a5e3037c0728cf2a5bb100406943018602422296bce4b038a36ea939c1c51b8538b60b181571c5937060ac81671b814636023918ca1cf2bdc17f8b328bb31bf42ec4efb808600cc3b187910b2a15144364eeb82f652a2773c46721cd3b967738ee504ce09647754ee59dce3b9412e8efa9dcf096c13482651dcd437610090dd016d394e134964680ab101402a479982ae1e64a2f4e23865643ba5f4c52f17d12b562978ad490e734140d788729aff49ccba24d29813a4b3a67fc1a7035233fa682cd291a0935ce7118e53038a35fa6b6cd73039e070c0e68d6c9ae7362c0e081bf1ae500261608008a59b1cb41bd8e0d04361782962c555292d44f60d0819f1a1d43fe0df8d769ea727cc0c689bc9b230a2c8d549d99cb227646c84e3394f62e140fd89e88283056c0a04bad9f7644f25d1c25904ca38ca213d5db0dc50bd69b190ff0b523df437d85c30b8241e43aa875924261cbc395864b1fae0d543a3807101b203dc07883691c1a0dc491b91410dc6458c2e49215134e30049628f5305ea2eb45d184a1084e3562962cf4f1ed6385c72384271eb90bd66d68e891c1e38fc0b182f49ea735742508f528447088c88950ffa67e1d6269bcd3721fd019e0338d46907f15ac41f973696932d2417252c3890e13128dbc531236e5cda2bfc3cb050a19ac2bf839ca583161c2e352b98cbe212c40584a32e1e1aca95bc6f925994ac60bc80ff11d14196832852f217e4a5445988a10ea2419c95b506587ce0fa49039783252a1c3445090672aa64194891817f13c24b445e38bbd20c62f027fad27f1fea) (ReplayFast.packedGroup 6 0x5aba19fced31b8e0cfc77e4fc5a3463f141f18bcea0db012c2aa8b44a02f1b841bc5013a8fa1eda7bcc55502d53c6e0f8837103d93b7627690889d4b3a940f647dd9c2e3c6c76e87dd26053d3e9a281ec9e8f1cf437896da8e5b1bf4315872c9c7b43343334de99bd21cb431589671c793c06a1394150a66158a775d2152956158a772c0ff0a4d088626984cf0ac60ea4370822099b70e9c66d43439c360d0c78e4ea5828e155cb75859c9c7b50542b1422383260ec41d78223270d37a636e8f790ac5371e71a91671bf136561fd8323263e32e268fc6172c06115a682c0f518ed0ba617486a499ef442c26e49e593ca21b2567c86d0f221eb498149e58f261e5c3bd87872d2e0bfc6f449d99eae3d3c784407fa7b601fc10047839b261e0c698434386863b824b1cf6d269a3c4a43ecdb90f06357a257c87d0b9d11f60af89e4873f0feca0d4375a026405c483429b959e4c3a110c2210535080e76580d79d2206fc724405b8b9a3df48cd86a7095e371c353921301ae016c0b8847d0eb24e34257936f005652049d9919b289a38f422d815b12c64fdc74f839f0066057c1b883751dca365410185b50b25258e257805b01ae11f43ac93b30d4e38f4909936f25e112be06b805b02e211f43ac938d00464ecc8cd944d0d4e38f4909845b27124d8c8b98cf1073f3a7c74990ff13b21ac468f405b9dd61a9c06b839f1d4a12ec2578d05242612d49b1945b12c6116c24f80f908fa5474189803504aa09ec13c816126ba16d46ba92dd19ee016a775c0d71d4a12ec1cf84af1a0a484c25a936328b6258c7754ea581ae56b41cf4d05a0da0b44a6a439f88fa4d8c06b86a71a0a3c041cf92130d4e3a94991951501de516c9ef82e326f24cac9b793fc9d4b484c353936f1d493c0668280d724261a9c78087fb12c60e7e25a839e9e031a9c06b8e3d26c64c8c9098eeb88b633c2682cf7d01ae362c23e93630d4e38f46828f011d4a3baa780c0850e463bde08f81969dd7035c9b186a71efa38f49098f7d08b6362c6784e3d896a3a22682cf7d01ae362c23e921308b64d8c0e28cf1934e2a4a2cdcfd31d4d11f606b80f702f64d8c106445d8dbe0dea1d9d40d01bd016e4d3805b01d603846c9420781c203b46d0411da65607b206bc6a701ae081c08e81710eaa3df42cc847d0765047635380d726ca166c9b186a701ae484c9b7859326e604742df845d1efa474c8cf93fc88bb035c2c985bf26c61a9c909820726de56f4678411d8b7e0472103c6a701ae4d947be86a701ae081c24093730a45081e7be9363040e035c9b993fa840f166c67980d724261a9c4b1845b1a0a05c4a9c875906e200dc1ba8d950b264dbc2cc85b51d3e4fdc08e8ee508ba057c1034d05a426035c353936f2426258c2cd936301ae33c608e8ea523a5166e9b180d702f64dcc106439f890216fc2cd411da5ae3a7a06bc0d7234e1d5406b8f7d0d4e0e7c1d9838b19724a74206811c8fa314bc93d46a19a2a06ac6e2439fa3361a9c1878759073e4d8c91b439f8eb2035c00285ad0b221f44b6386a707ba0bd47be8e8919e616d419a839f0d411f469c1938c8d430014396875519720c8c1bd82770d410e7e39493fd2775035e06b86a726b10476a13932d073d046e0f387d081af035c3aa811b023a333c3538f7d1a0a466c9b187d110e63c0208dce3d01ae1d5408e8ccf0eb21a9c7be83b30236105c682919b0aca4d8c678819921c538f606b811d199e4ec2678cd0319e235b208ec6a71efa1d5406b811d0767194432584bd0b7e0eca06dcef701b50ece7dd8c76823b0ecc775411b82e24e34015811d02364f3a1d9c75907560f6c37d83b305aa38f4a134eeba55e0f62682c6510c9617047dd8eeb1a0933c667895c71d69035e06b93632d8e0662678d21d035e06b49398cf09d3306b46874e898b7e147a71ec11f164a55ccaf84db782be05646e24d2b88d611947a34d1f838236da684c15f02ca37f206bc0d70df616c2555c1c5137926fe50a89e913c254f44f940d7955617048cd8f7d242615943538d1f01ae3424079936319fe07144df48d589d6281206bd19b1556347c2df85c124261c4c40385b51efa1594679936319fe26fc9fe81c51c7a1ca406b8027004a23249d195df1f92235268fcaab0b822e8e8888b5fa27a348c0d58dd691ab05845af8e99174639bc744826511a934262c8858f28412aae7be86a70a3e3eec8cd85b305ea4d8c67f80d5038a2aac4de8d091b9e347c72a4d099a56347c0d08d089a5734ac6ef43b387664d9aa17c3c9079a2c02a08d5c91d714b5e8f381ab27ed3a9674f92d71d4a1ac496e53cf964a509a99fd2371f8d43ae875933f171d4cde0d58d469d3b3a9c6c98e3100123a7296ed3371d89117e6ad81ab1c2d080e10194a725ba117a7a7c6b11e9d4eee7498e9f28224fda871c1c5139e270c4e086f10f03448c29790e280ff1eb43d787810ef601fc3338cfaa23f067c0d68e788dcb1b9488f52f19d3e3a4c9dd819f279d443e37897249d333b046988ea71cba3a647734ef781d24bc26bdcb5f1af6443a6d9c1a5034e354a6bdcb5f033e06ac69248c39c9638d43588e4682b735ec46140df9e223bdc78d8e471b66037c0ad530fa61e301aa16d4930e5950860858061062550366d98e8b0396391a16dc2db1161500607c810aa7fb3a7c74981bf262a)) (q (ReplayFast.packedGroup 6 0x3bda06fc035000205dc39482710bfa15943fd80bb81be05840ad8e9d137a3f4c35780bb1532214c54940bb8e0635b201ac0010e4605dc3948277006a09c412a801b093e041405d8ef71e02024c25e87450b5d02ee67981611af602ea018cd7b0061041600d806f01a2035e2d78f010e8a12f2068c49322b1031e6f38d311cba23dc71840bb9ade071467983b31d3a3b7400140a79dee021405d409f831a1f4200dc0010e4603040008723013e18ac242858d0cee12e42f08fe1014e3bdc25a9313038a031c00d8cf0818f17344de87031ada166a04fc0010e46027c060c5550b5e3de47cb83d8813f0004315858d018200548d180010c561634060801501b61c8c27384850c2e027c2e687290aca031c6bd8ef7004e115c2d78563267e405a063c9c3138e45fc4e040c18002121404f85cd0c56127c39187290b1a151467980bb01824c546bd939e818302e401840bb9dee022c9ad403182c233cc4e389c109de3b1470b8d5b0062391a04fc0010c561634242809f002a141c03c91a311d9027e000862b0e52163424280bb0b9a080c24f800d092619dc25e85d7006a18ac2a280b9013d02ee391858d090a465408f81030182065a05cccf31af5027e0b08cf3117a22fc4e3833f0fba01e427b80c7060226e203fcea71bce34c471889e51b25006e39184850aa64a7468f400f81b63c4c6af8e49017636e2006c1610bba3b147538de71d5634c472e8e3116ae0994021877d1dce1e34760801b1d2d001e0b08e1b1b2e00346af4003838a01fa000c00312c61204a2c86a726be1514a438c792672167429484bf02e212cc2588007037a027c75280db03e60eac00785af0e860004050c4d12ced027e0018963000e1a9c63c81bd0902521c29484b1096616740b890ad097e4ce4a2c935f0a8a135426997872c42027c05084cf07620e6c082800f0d420154a1b87970fee386c22081ab1aad003e0078e3081432d7c0078d10813f11dc04f400792c61a9c2408003290e14a4258849f0b3a05c402f8c79215a12fc99c945926be001c05c85af234248dc71380a081731a9c4b1848126be000c99c9459290e31e42ce805f02e2001c29484b1093e42b425f85af23420714050cacb01423b32003c4810a52001c052c4d5096237dc2598493099e223404692310522444c01783d90652048a03fc0db19ea01fc3c1409f9e2a392c7668e1d01d22b3a03dc1a51d2500c6939895c8007000c8a689628007000c765400d8356257406887af06060292001c00300620032000c09f0002351c7868f0900f6368204fcd611eca3d5c03d8dba800300dc6958267013e00040af8d0f1c1e35a403dc44100f61e2405c4001aa621dcc00087630f0a1ffc05c84411b59027ea988e131ab201546d8815f013d02866b08e1d2e3e36ea018c6a70b16258c9af80030aae43342a2849f09623d8c0188f731e2634ac13380e9008e00dc3b1876f0ffe1fbc0508f5481a303a484440a38ef61ebc4ae40a1880a4d2422240559c2606ac6ac40318aaa3424393932e801b16cc87f9142800743342c586a70a8a01540018e9f1c624d7c2d684b1001a003e2ee80431a62379c7668ea71d82055c436826701ca32ca001c0550d4e258c2d68003001b06f48d180078966341426a808b099e03441d885630dba5842001c9630d4e16b425984b10bb2162c9af90cd0b1a1514001800702b2010c6fc8d471e2a3c2443680e3035611ac3cb8dc705763bec19a8ed304ba0d9c7744007896612c42ec858b219a16342a280e902b2127c353935f000e358470e81ab24f5001e074815900861a9c9af84b1006e127c13380310142343c707846b0ee21dbc3b187c30ef61fbc3c8813d000e003400780a3056e109417f8ded0bfe3f7c1208df281430564021886d03561e5ca618d56806303a40ac86a726be127c258803124f6343a018c26701d205644368efb0f2211ac3d681171aad000e8668db71a2a38d407190cd0d4e392c350826700061ecc08b400380621e1c8c68e430006147c1ad84bf293a35e2001c77f0062127c25880a11c7e000ca614055a19a16342c5854500aa38c410186a71d3e4d7c06b8d271c9a376443687930f2e1dec3c387f70cce036406d8f6f18ee12c425f84d31d4211047514667a966127c9f0851f01ea12fca3d8d8681af397469880e50bba34c46f38ecd10da055c13387930f2e3bec8c6877b08d63b0ca5994ed1d81015606b86a70b16258c9af85450cce036407180e901b631dc2948d151a3212fc26984b1021a350402a8d3e8ccf4334353858b12c64d7c5af854520da199c24f91668ccf38f4333815924f70804939c7ad0f5e1e443bd94850279459e9f080f503d943369f292f2a0db2d7c4de46679c4a36dc3334e3d9a2a32d469246678cce1deca7a4cb582b2043465a813c91fb459c43684f51c7923de43690cd296517e62fc86a4882b15542ab841520d91efe47e87bf11ed474e8cf91a3ae9a3b2a8c5c11925c939862308e60a2cf038c8c551118126067235ec6950d79244e338891292e319844b849178df2245a3c5c1ab0f15436639494b49b83057c6e0423d8d2a08f25b2c27516c937de24c8df683171b640c5431d87f60c72035c48100d542061fd908082ef05dc7f14e6181ce4362183c0ed060d0a9669282a51cc13b866af82a51dc143fe1b69740a1c749dc0cc4efd8e1a) (q (ReplayFast.packedGroup 6 0x24c8998fff1a3e3b2c039805481271a7498b83d90526103c32b83bf01263bda05cc0010d4e0c3a053c0010d4e029418783f507b10296000858d0b1616bc3a180a30b9a4fe400d8545246e4b147488f6d1c92386c7658db9263235cc0cf84ef21d100360a8800d03d9028e02493d6814305ec85940959d963db46dc8d5f08fa386a041c633290e426c2ce407f8cba110a039ce1b0356357a035c65d203638ba033c65d20d101564a789a710f9006e00086a709024d84a0e84930b5e19e486e86a700021204a0e9361092616bc319810100aa120400d80310b390156030804f1f6a0c4a01ac2d105ba195a018c58d00d5006e37d859c800f1b7c1bb40039de20afc1618d9a800316b40038001000605eca8f8723042a047c10781db02ee1ca42d78745201a0ebc16a911124824cb405240078006083c2d68003000205ec10a800700de12140a89258800f000c2d7800102f6547c00382f50e8a05dc0ef80310ac614d40bd8215090a453403792830dc2077c353805d2a3e1c8c394801b095a4b347ed40318aa6336c9c3401b8dc24904b0c836307b20fd41d486a5096d001e2d6801b0002000c0bd951f093e083c0de821501e201749a1914d0c421ca42538177090a1a9c93380d70ca2125424b80310aa6444c4d3937b10fa086c0038ee115e100c63918b448037000c007c151041d001e0338df88007001c00780010006547c0b8817d1985003e2d680030d4e0004242951f00e618e40b8817d00be57b4a4380070cee16bc3a1811f001a19dc087819d08560ec47ee93812d3500366df85ed0bde0152003c5ad0d4e000400184852a3e01cc31c800d000e05c43fd935f038a521c25d90130bda1a6c678400d8002000c00785ad0d4e1214a8f817102fa0554af69459093e00341018545002a006a007c6a70002000c242951f00e618e4af69487000e31e49f090450d3619dc00782e11fb9003e00186a718f2521c9f08001090a547c03986390d364c944d240078002000c3538007090a521ca8f85ad00e605c425d863920261a7434d9692800f0544000848500065164a8f800702fa05540de86a70a8a39747538de71d5634c4718911910da099402180350f2e127c5ae8bdd09e6003a003c5ad000e03a40018001090a547c0a8817d28b2127c6bd8034800f000c3538001090a547c0be95ed02a206f4a2c85450dca38d419f8e691a8e37e42e980a311fa3c42001c00302a2001a00ad28d1d2100260c38ad4800f001c041800100061c8c00481f307560214af84009800e020c07794c8800f16b435380010006020c0038015093e523c0de8545001201fa00ac0151a09002600380010e52020ca47816100061c8c38986a70a8a00c435080951a0a07cc3538d05291e02ec25981bd1b7e00241ff82e70bde1a92004c0e90011025625987230e5216342428507002a48d40f983ab014201562b186e10f79002602a81ab1a76002467d4031893e001c00087290106523c0b08003037a1a9c2a280951a0a036c0184095893e523c0de8545097e005467a80e900610056242858d0a0e48d425987230092005426a8277044659da018c0310401001e2d68001090a163439480030106523c04a8cf302c206f42a280070bba3b147538de71d5638c4436826500861e5c84384f709da3062003c001090a1634394800301061c8c00381f302060eac2d78745023e59dc0ce937d1bd2522a02acdfd028237ca003c0010106523c05380bb08be12142c687290006025424f81bd0e461a9c045811f033a49dc05c8553006e0154230800681774cdc6fc40b98e46012493b83b103ce1d642568f012c3212dc30b82e90445029e0418003000216b4394948f0b1a121404a939f1ed902562499709232a09dc6f484bd0e8a23d2041c003012a020ca4a81ec8107000424280950e46000c2c684b90976020a04ac00102ee025439480030d4e16bc3a280b9014707bc0f68d050192033411040958b5a0004391817700061ca42c684850b5e1d1404a84b9010707bc0f6804901de020c80982eb289a37dc9e04095893e00d60b081bd0a8a00d47538d3101ca031a01ac0351c6a351c73480e3196900d60748095006a080204ac0e91b8a389468a80a3296500d63d6879110da04f4939810d19f900c63d687af0f221dec01894c724e635e2018cd0f10da345200dccf3001e031c10087ad0f5e1e443bd801b1b8a49cc687401b90da38945ab8d148007000c2d6400f99e6391c7628cb51d15000e00087230e521214353801b006212cc0018635001e3bdca7785ef0bda00d42aa90e2801f000439180c1040600c4000800302ee151424f86a7090a4d7c2c6801501b6031c00786e519f21a846af89e51c35000e000872302ee00c425986a70e5209dc9a580031dee53bc26880950aaa3e5c052ccb907b1025613880359a7a158a001c03109621a9c9a58001097e01bc030872302ee12ac259848526be127c3948035014a036c0b08d7b0005003e2c6801504061ca40b080db0a8a003c06340358aae105401a94fb012900d6267808d082900c600087230b1a121401a80a700021c8c0608203003600043538485006a18d40bb87290b1a159401893130bfa1a9c93380bb08e633c2018c01b00021a9c24280350c6a05dc3948545093e33cc9338030806b000439180c100021c8c01a81050ff6071406f4105810a) (ReplayFast.packedGroup 6 0x22427042239c36357c0d58eca84434df4b3b4201830e2f22052ce911abe069470d4095814a0f9c04a41598d220284bc541418a5e2d22091c32b02460de2095c17d2121048e0be9449288e3f541a9410b9ec63dcc2f18ef881d34a046e140a1890a120436540938ce60882018cc2f18a6108460640018062024c2c6858b0002159405085af0df60f5c9fc80e9020a312405185ad0216048c8d18abc8247468c15b40efa9ba137a074c2d9014300c4049858d0b1608040cc80a107ba0f6437d8f790146071454c40c18092013c26e4073849e00ba018c073018216bc2d680930b1a162c37d80a327f219c41eb812301d253fcaa0913124ee3bdc814951b006253bc25e86bb1a2d03a603985af0df60f5c04993f90b1a162c06080a3024604142d6810b0aca07140748073018216bc37d85ad021641e41eb809327f216342c580a3024604140e2867101de15940189401025614ac37090ef077e0f8454a82d30282105c14b84bd207a121c2cf414185a62c8414b91d1104e29f495b89c0825716bc37d8f9700e5048e13396630aaa423a074c0e911e1045e29790d0821753944c583ad21dd04162aa8f9681df16342b986912c5a42649fa40c180e616bc1eb8001022e0b64039c07320f20302074c8bf11ca435c47740df830e46aa060c07326b2024a039c201012601cc2d7902d0df606641ec8f7901821bec7bc858d0b16028c0e289bd01af061c74840c18b1a162c051893102160c2c2018d43150d029e184830b00f101ce0918105000201cc06f40a595160f9453c4073800230bc1e08001014e14bc04985650182319437880ef01ae484405280dd0e1a139c2d5807320fe03a2060c00107c2030406b80ee81830f842978cef17f247fc53040a781823192049c0a72d8e024a08bc3c10281029e0499079014e000461740a7812641e4049800126c63df41e0919b0eb20f845e48a9f183e2ce40c68d9081270b4408b858d012604ac0ac82230b5a44bc61486711fe62a544a98a07185a305405381fb03061c3434b87a9165d088e1e08c33058630548a5912f185a088c60141598b1a045c168809302560f0412683d70b5a44bc2b2852f02b20adc3388ff312be311c60c80a70e1a1a5c8e883e916650ade2978aaf14fe271c87286f919010566897856502b20adc50280b916fd0ade891903d052e0f841f482bb056d05662b28159137a435c53d424d822e0b44049812b0782093417042918d0a1c348d6424d8522419417482e7229644bc62f824d18210ba6891903d11720a5c1f48b3d05de425c62f429195460ba40aa912f05cd04ae61a83c102560f5c2d6912f189e15941698291146602e45ce42918aca0a42169c9d1150a435c55c415b882e43e2095c56518da0b4c37889390f02198c20b8b7081270b4408b80930256056c3388ff307822a545df82eb1859056e54a8bbf216230ca095c09305a2045c1e0815b0ce204ac7f98a991786311c175c68524d504ae08b82d10126056c2c6858b0a5e0f0409581590b5a44bc5de8a0507ce47fa0acc671152623b40ac412b8ce212fc8918845109240f4857829705d645d47e289310d2e029c290949b0bfa04aa175c68b150e23b41f28a750d2e029c5358e8d1521056e0ad83c105c331348328a9882b70f0417082e7225e0ba4832815b157e3042174d3ef15210b9e611906515250b86891903d11560a5c94a815b95460f9c5e64093986a0b4408b858d0b1616bc338809312fe056a16ec6970805024e3388ff307822a945e78c4f12fe3184b0b8849215e4ab459f8697014e024a169cc6d184a24948978c1285a30b6410042c382aa30ca15dc6972ee2477405342b793c2435c58d4291942e435c5c8426783e60eac0f640a78ce2029a126c6851df9090625586c88447405484b4221a6fa1b2210fc39100f104ae5dd812b178908062e680c707b1056e61281598d2a44b44d986c481271a1c6098c351606024c142861118b1055681a90370e75048e000812318cd04f60948e1a822f03bc2d780010782045c09e83d7028330bc5088c49153e02e45c5413d8002048e6178bc91422312454f83e70011045e2d782d9020b173437d80c70209043641d884c820b00041e08c2f179228448da8b8a818f054406340ef8002319a074c24d18b5037e6328c67179242c454f40c1985e14bc0608c1e81bb2f241f28b3881af42fc4598a2e818f0e2c8538d95273103069f192948177198c49c40b9825248a2053d72b0d9214644d940a5a2fa4a52049c6fd0cde024c973872c812b0fa45914093807e1bf487c821f242d006e5fd8ad707c62dba006c319221d000600085af0e8a003400d86a7061e16b4039c49305a61c0a02ac28b0c91005632d93c8801b003435380830001003600086a726b216b400690a70b5e1d0c353800127f216342c580a3001a005405287450172015408583d92b023e5c968951b2052345c9ff4055a3da20a200ac74322861d14b318371285a0dbc1fd81ed0aa617e46df400d8b5a000413d858d0b1616bc3a180a30b9a4fe400d86a70a8a127c02a83d7061e3ffc15c80dd001a02940cc8f791a86025400a80c6801b16bc00086a700aa0c3c2c6858b0e861ca4051874527f2598c16e8035001a36fc256913303da17842aa929c80ab16bc3a1849f000209ec2c6858b014617343a293f900361a9c05396630172)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f347bb870f10a5177694585cd234d16ce35b85b30bba26d463145dd9eee20c432e870f079a1e222d9c8310d6e17747bb83cd0cba110c38786af22e21b344598767274e0fec37886d10fee30b421f85b28d5f23941fd8c150de214b435788a7183a57a418c8b7f07160f7469948e5879a19742218b2c8d6f1adc4728bf5030e32442468cdf079a336432e88fd803232ba472cc4111ca2fbc64588f7879a0552472c65d11ca40e45ed48e5879a22fe0aa8c168d6f1adc45f8c6c91b70f746c648bf993e319c61288bd8cba472a35bc6b7179a1c3c632867f10a71d2c45990310e42308a35bc6b7106320c45e44741a0421d0445990312e6d20c65de8bbf22e21bc449046b78d6e0f3438785dd0cba19fc3c4cf670d9a30c436987888bbb30bc2ee8c1e903719fc90046b78d6e20c41e683e107ca214c8b888b30ece206c37886ef165e21f6a688c2a90a72cb4128933c90631c3c0c3924e90375af420f8c2e8fef1bc43798b808fdf1bc43798b968fa3229c29888888f5f14c43d787208e835e0c5ec47038252432a35bc70f030e48049298b9a8c230f4c1e68b768b671c4499e8831273107ae9b181ea89c75a0c44e823c857714c415d90e4895b05fc4d742c38e72228483381870b46168432386d909c507ae0f58a0a857740f4b6241eb83d6313a157c48d20065cda14cc623007e166c39941eb855e1f440f5829907ae165cacf8985194e2d4c346881a85330abc25686730c2207ac15d87d1064a0b0c2d982932ace53940bf82988b672ccc34687ee895b1f4415781eb0b660f5c2cb80be85771c1c3a082bb189507ae15787d10c221adc0f5829306660fd41c1977129ca121c8ee919902fe1c0c2568ca7026a4f52381c5310b4e40f445c9171212e550c6494299986e30648fe87f683d71f4415786b7170a2ccc61b868d204222cc81888b5104614c42cf895b2e6e121c0bf8c190e0653942829021116a20bc298870f05320fc40f54703ad0630a420b92b68d6f1f444298b85186e2bdc3818c070e1e14c41e786450d1620ec60c87c50d6d214e599868d0e051b9638786e511421cf431e876c83d71feca5681eb2e0e20a609c92f68dcb1c3c298883a855f1f442d782af07ae567c3728c37103741640bf895a8fff564c1bf42af986e0abc624472d892648c235bc8db2ba90abe2d787d1170a1ffc33f872d0a62408445b88b50f92212c4118af7079e198433c867f25a24174352827f0caa241c35b9575229e0abc2fe84e7012e089425e9011082e4adc65847ff82fe0c4a3fbc5310b4e121c246923118311fbe3b68c4c8fbb1bcc9f647d19786313c30880bf186e4a2c3878c29170a061c18c86f90f791bfe2fd86fe8f7b14c48e48f228f67061c1d1864512b51ebe18c86ed23911c860c387208f5b14c4b5f479984760d623c9c65d0dce19fc366479187ca5bec67547798a5a1de23c6c6f327291e26378852d1f865af23c3c6fd2769184630885928f074de40574781850a4b8a3bfc293061905660ac86c88efb1df40d181a71bc91df66ea81ad1cb51dee73b8e071d6d1dce89e91188ecb06c4655461388de184c40d85008ec7382475c819f1cf11d06387870d19991cb633f8703986e4be460346e58cfe2d8a357c3cd0cba1d02352d0e718910a6e14d8c488c23282c3088bad0b5e265c7dd935d0d4a0c54338830d0d2e3e940b8859521325092352c611175a53fc333d48f044518465058667175a1844242859502e207b42e687fb174518469ae8fbb175a1a84a5f86108d4348b474846679416523c5d68fbb2992088a284c509243918d61fd81f08c57386c0d68eca8a13142474c8d2e869b07cc04580f303c60d3406946118d96258c624445988b241aa2fcc2492669178e32686510d8517768b8900b2d79174e21f91b68adf15bc77f45cba83641ea2dbc2690f3101ee9fb807b23cd16ae6e08e2d1bc1167614d8c1f09d230320d9ce5118a606cc631459b84ea08c22c5c58b09de14a22c6c07500da149a2c5cc2f0ace30f22b9c5b71d9515be2e58ed725f6352a2b1c6270c4a01e2290c21d2a6d120624085211d7511ee23d92148a5330542b38c168a43120472b81cf1b1d01f67898d5f1c363cd478e890125aa01f222fc52108be5412290c69509c2541430d8458808f011c0208dae8a33186c7e444f789b6544c26e44f388ba1cba26ac3e71775133e26781c30ec9133e74081c91b0512ee39286e2896f193c32986c6892b39746c981cf1d7d12062408e7f03823692240c1c30392360223ecf3f038e392222fc47909b911163038d62886b10dc21a807728d511062b38a48885728f42b58a34884b46c4119441581d63d0a207c48d27d50f46a0592992a590f2e4ee8aeb079e2de21d9ca6907a2277a116c5d3045a58c21d6cbb313de29841e389fc81f703ec995439380e25cb2196c32d16490256128837c8037025400d43918de21bbc3798b9e86cf1b9c953435b8e0e4e5c38d43538c9e400219fcaf908422bba194c31902810c4e33f895a86134c2c613856f187d0c0697f930115c50bae1e28b7e85d35e342dc42e78de21b3210fc393043d0b864718a1516020f3c5c742d385a650bc57483d517990b4e4f989d307962852168c9b30e550b0e6268af707aa282a15dc61b2c950ade8b19282849b193432886c881df1a5428280ef225d02263fd80ad2a2e) (ReplayFast.packedGroup 6 0x184637c852d06321c3c442460586321c3c4a681870f7a02dc37b887d18590bae1758c1516fe24cc60b45fb982a2dfc5788c010ed2306a2a1c7950e4113c6108954308220c82265c4eb257100e601c8b3f165a1a2c2fd4039807216a426544a989523242265c28b184a1a3cb938c130c9219b458144a999460a345ce441f8e0e5b7a01cc4cb00720f041e48af1083e2bd41f28542883f30bc2cb841e807312a42788038883f0f94ab5841f030e0c7c8e8441f87ca107c63e44cb8b52132a2a1c52f2399132e6f784cb2e4e150c5a88b61168613ac298974715c1150e1458c130cbe1922265c4cb16562cb4597852f09d65d1c56e44cb9bde0f9426583c915de2bcc2a18af489970f9414584a900721c3c265865f2ee512a62548c168bf72cb43c48b308bf31c2c3d745eb85160f94990401989ba11e42f1400d803200345e645438e1e46b2006c00d2a5e150a2f2ceb91aa6068473c4551acb21d9490e421f800a087a2a1c1eb001a154400c85428b6f434c2e3454f8c4217e22a3c60306e9150eb7c8c6d18822cf41f289d4883f061c4ea4019801a54bc00c425b807a446a064c6e7187a30ec2a1841e8033096c5e7800d0032096c62181eb0b66151c635823d087214c40de8c350ad203240c3870b079a4b6c76788a7105a224c411854f2b32225c2db93aa8a8f0f3463586e7182619a439c88a120ce1eb212dc00d03d6006412d85b30a8e2f022d9c5b30b61096e12d8018888714340668999018242a422f9129014d096e00681eb04b65a942d8425b84b62cc44578c2684b7110c2d985e505160f9412d45b38d2a0164339850d018242a49c5973888870f342d984430bcb26d459d4443879a110c4578669180516ce28680c10d2a42a41ee80891aa63f8c90e8e09041606944d98e79220207644cc421f843e1cba121d0d30e55006600c82428adb1c1c3878bf084872f3c5e4867f0cba090c45987670e6e1bc45df4547936a2f2a121d0211781006600c82430a8e49249f68c3c8a8f0f342a387070f25151e40d8c3e8a8722a443482c78cfa180cb1385e5047610e493742439886319c2a38c6b114e208c41e8c352b324eac1c081250252236c5c840c98dce1c2c18c87d124990066006801903d501fe34d962d000a429c94591eb0c42164403c80590b6100661e6801900fe56c460992bd114230d483395f880ff090c00c8c4318c2319c59f8683051619741e682c70a62032412d4019879a150c03f95b1180a19a424581870032309a03fcc3d079a01fa2a1c5430aa356c42d84243879a0b9c1218c43187a01fe03f8b3084870b9c34d83cd0a86319c59f828b0a62061c12d8e2f04860f8445096c120ce0c5c18c96bf22562e446098005214e4cf402c91eb2469150e1e6881b1672080406e87d919d513b611d933c85cf4c5c2fd40c98e7a1e3432488a91722304c43483e10a0625fc9cc933d029608ec2f585e7204e10e42fe8c5909ba03247c942c78e1e1c44630425b879a14c40c382430741003612d968b04b607ac00682c705ce31b21acc21110524afa173c2e706b22f82157c43f0a6243943dc82af108a02c413f88690f320bda1acc48d0d1640cc5f942e79882308c8fe8720858f1a5c16382e717ea2f8cb9b8845207a202c4558c9f223a15b45fb8bfd0cde188c87c93e90d86105c5eb84e729c50b9e5e089b51796455412e8bc70d0a22ec38786110ed90b1e17383cd117e061c1e68f23207a106c0aa8af084bb0fec059d399214e4d1431190b4801b00345e6800d18da31043878c230e4240f445c96cd1679003600680b304ba2fd45f18bfd193e15b212ec25d17e21c1c9038be484bb2c7c4da88bb17bd02ce17383cd02aa02cc6468b470dce0a2c1f2894681670f3438789b51f5a2d32006c1eb04b61a9c389800d09da2ca45fa8be30d1e1234b9b8845207a204443488ab193e44745fb90f923ea17d45e3843f10ea0d6493c84c504ba0b1c05996370c2513b60068bc1001a2c7c3a0400d801a0b9e6218c250e4240f420d8b02801b0f34006815505cd00e65988c27091a14bc01c42e785ce2d1a006c4ed0e1e0f342d886730a2a4fd4006928b0aca13c42e98b3689e31c3c7d6400d879a3eb458d800d165d13b61e684a889973eb459544a98e1e3eb45964247884212a44128fa88187445c12391eb0a8616448698881014e030c2e544c1984a31843438e8d16050a3e60d828f16fd10ee4b4900b25b50b9e4578c7c851f19bcaf0428d86321c0a12dd36304b60a3c621423f8cba1b9c3018709083e406445488a710d2212c41e96270bca1accb0e871904b210ec27884c102d21dc442e87c305160a3411f428f84b6310412d86b7178230ec61e83cd0e1a197434282e7184d02de21f86870e2214c42468721108a210c4088869105e132c262899110ea152c2a886ad09da1814a8797932cba1e1414780b684b716cc12d8c6c8adb5cdc81e88ab25b5096e35b85b318ce2f3c1e686af117a096a2a3c3cd2d7a107c21ec6e71991096e32e8f77193226344c48ca30e221b9c30190190e7222a44538869109620f42a396270bca1accb0e87190632096c21e80ed0ada51c2357cc2518c210fc38883cd0cba30d429696bd0f1a22a44348fa310ea17f435790a70dfa2eba357d0a70e560f6c22d8f2a8b6716cc3578c648f131ff439046cd8a4a08aa357c6b70b66)) (q (ReplayFast.packedGroup 6 0xc3c6ff8f02895b31ac6218c130dce14c41f8832b095a43f2278d1370ff6138a265c3f51f11059e61e87dd1715038e32e87131706215c45587a5184e0f4c297812923f23d1c0da81b902ce11a4071883889531fdc9f6443d8dce1bcc5d3440f87a62e42205c4e5260d064e82f9651266a01cc22482490322052c92c4073aca24cd4227807281874d8c0618c6d03260374061840b081e13c4647440f864a559c0bf8531081e0c94ab3817f0ad9102e06e96d703250d6619583588327030c636819318810aee37681290941064eb0d88bb1845030e06e81eb09520aec26580c3064a559cacf83c119222c440bf848d0cd623f2061c3252ace064c0bf959f078200146129737207a22ac88e872101862c0c7fa843d0fa5030e34b83f508162be44ce866b01861904671440b8d2e19bc31190f92d324fa42054721ab3e0f0471792f5162d1c0e9268bb5176e1b9c9d444a98996310c59f8c252e6e40f44558b03091a19ac3e988a50da2211487242bb89520aea356c64f136112a635684a90d9b0554357c3d317051ab6bb187ef27d91aaeb268cb88c831a1c15744f18c825b542788cd08c8322cc8189123195915b6647895b0d0a13c464b44cb8ada2bc460b83d5099515b624681550d160f548198af48a87215483044cba5ea14c43878b6c8983130415dcc2517220aec62144c182aa12a65bf87dd182d12862b4811681bb00e4a97800d81ba2f3c06e8bc103d6003401c80dd09420334ad88ae917762efc296848b112a5d1c422884309ce202c417906b09ba237424c843929562f143ed91a11796185ca5744a183d6003406e85a9177e2ba458e82810d1a2eec336848b200622521c2c129022d096e2508f54807b00f4b7240dd807254bc01c800d03d6096c06e83851885119614295d50f8a419c7d98878870b03740f5800d2e4e16a41c244438b52304a1c2cc671606304c33082850f5a122c04e86aa81bb07ac006803904b607ac006803901ba16a41c240dd830e3c8c81e88b90e1e256c84b874f0cfe316c17380dc84b7143433896e5220200f413d818504b50e1661e8c0515ea19fc8f14247848e2ce201ed10104f61434060803c84b70c3406682e704b641aa01ed1010a1a110c89493cb215226cc941803d0d790bae16a93c685cb0bfc5984247a6822cea0c2d373237d00e69b18039001a07ac0c2824717c62fec5fa8beb091a448c4228843104620bc1728bfd27563ea43ed8129082e10fc5bd8bc7000a16a430a8bd723de2fda172c80b0b52165c5eb83c105ca2fdc87c803f082e08944ba8aec85cb237457642b3a2460a3e81e88b912d109763808fc7255249f2123c1eb001a00e45e085a904ba5d2c5de418ba14e0f620c2c039179e07ac0068039048e06f40c28bdb17ca2fc43669122830b15b433f9021116640c40c29123177d061633f9021116640c445a883d105e208c2988bd917be1bac2b495990fb6225c7918fa905ca430423284050c0606140c5425d891a122c5e842478b52091c5f18bd717ea2fac2759123108a202c408896d20e60e1420b828f17ed091e12e8246851f10fc4c191a084bb19fc2d486fb091a40cc5f28bd52246211426587c117d9091e33f85a917b64be45e840b78cc20bfc14082b280734d8c00681eb00720bac05b85a9184a091cb198845182613c42604247995e2c3c6398721091a13c4142866d108a581c66040b7816e305c34585a915ea478c60240b780720bac05b825d048e1a2c14785a92c66210c41784a923c62bfc27887db087e2bea254cc0f0fb613c4876428f8d1616a460191e315e5091e12e8005066a305460f86710b521d1c1e08af11842300414281871e46091c4218823107a0a3a12ec4a90a86190412e8c3c8c831a2c387852d030e58cc838884307c220bc302d28b27321594b38454384ba30ba254c25d183d02de1758039016e1c0c33f9201182d02de2d48543037a181405b83c9095248f460244a98a5a0f2494590a709e215942fe9005247a302a05bcaf511fe02dc254460595e219a460045438cfe3054613842d0a862bca254c4f115f50e8e303934685d700e430283a305d64c242548c91195e33745d4852f2dbe58cc094884310461f5c2a08715068d12a639b84a92c66210c4178641176e1f6c21c843f04222ec2320c28d18d50bae01c860507460bac3568c270a5e58cc81e88b90c8225a45d346418c221c1c61f461186321be48e442eb807218141d186111702061c79182eb108620bc5c687db087210fc1088b888c2300e430283a30632184437c870f030e1ef2308c70f182a1ebc61843a3874618443208bb48c230e8cb9386fb236a190466243a3874618445c186fb0c4118463088b8b0c830f642cb461187461bec30843a3984e2e041e28319182a1a2c61786971226211c1d18c2d07c2190415746058c0a1abc39c8c91195e1a04b19848d0f2a2c4239cc73709522e443409633091a1e541468b188e6f2e9466485f9190d1abe37d85a92e4e1abc65791b517511abeb9386af0e6e2e5491e8ae68e6f1becb9391b48d5f321c24687210d021e545874605807206f430286af0e07206c6139633207a22e41158c3e8d6f08ac61846af837a00e4302867f24021ab663e8b99083e3232334c3c9247918162d486fb0c0a309c5c18621878a46d2302c2eb0df60c043028b8115c648f45be46058c0a) (q (ReplayFast.packedGroup 6 0x16cc3ee97631845130620784c118d916ce60b8c430d9a310201ed52f007913c6230922a883730fc3768309070a309a1e5cc03013a2bca180d2ff06022dd205bd22f116900f605b803d0b6a164c161c3091ee1059e3418054816f0b0c34480b70aee0f2c1ec8bc11706165c875818702ce31021e5c3d90b2e0f2c5718b75171e106c81e979a87970b842d941678d9e494a05bc0b70d12124c161803d17062bd41e78167132619e49188bc11f4e0b9c61d4167816e2e0c61e8af5079e0c3c59882ff02ce1bec5c18c27025258546fc416787be3c0a05bc03d05861a240b38679092602dc918870317162f241e584f08e0719fc38f870324022dd2381c8b5104622cc97f892f232e2efa05bc70f016e2e2c298883b103e24bc61740b78e3e22dc45c87c90ed61c0c5718b1b06261cdc05b81a30e411cde0d087218b76159c5c047038e3e22d441188b710961f2433c86fb125e2bcc1e786f3965e2bcc46384c712e2565c615416785c20f7c0b38c65062605fc37981872c7a2f32379c30f22ca3c0a0b3c96502cd1abe17083df1e691ab6337892c8d1300f430cc5b50b5917c67008b75079a2e3a2d9c7dd179a13c618c87b2895f12bc5ba8b8f079a3cd2257c3db1c023cd2161cb9118862c0c1618695095e19c42cb83d909e2304c2bbc4932ee22d6a278c5312e8e45ec27388450d86217c2fe862325463162257cb0317220f7c6368f911142419c791817f030e41645e742c3807a310c2988b0317220f3c6338e7b1826124c1618679186a159c4978825103e208c3e4906710a25c7479185bb179e068491880b7167d0b0e5818c670cc22e441e783df18da38bc379856d11420b0c8338bcf1e4605fcb1e44a98cb612ba207c40f18d9113e0bf8f2288931c1cb57435987c24742157c48d0d161284224866d0952309cab5844f0a625cdc1fa8697055e210c616882f06b112a604e866d091a448c42288431016208c96788dd09511396606822b181d0aee24f85fb085a112415d926d09c714c42978c26856f00f406480dd056e07aa250cc0316fa301460786f9025210b425044cb815a02bca8b95ad2d6e009c012807100de1b2c34884adab4218da254cc55287a24d461c444995c62bfc57a8af308921be4250444f98562e04aa48b2e85772e2c61e8c2f18e20aec6314311826a2e8a15bc7430b520f04b0a831102fe4c6c15b88490f4e088c0fb81b7036a112404e8c0302522df2224cae302522bca188d61506224bb40524311ac2a5ac45d1415b984a2e446218b030b52304c61a85310916027433697370df21da4094926d108a316408b8c67101615a4967815b18d50b1e17f8b2e856f10b42d1403d819203740c2803c848b398c0d181af1a3106161f88ffa807b07ac06e803d0191038e28686710d2a5b94060c3110d8500f6071850d0ce21a54b72803d0d86061413d80c10619038e2d483f1048a0adc18784490d1a0b1c34680e305fe3c4a224cb9118262c0c63383cf00fd0b1e61e92f918190ade59f8b3916622d2c59540e396062bd497c8aee819301cca9780c280e707ac06180dd0192001403984490a1a12a407180c118da2da46208b0118222cf4298866d09160a0480191788183030416342458526403c3518973061e0ccc39f82450496560c15b444998da3104632867f25f23044ad882bfa2ca09261878f1281c710f434a850d092619cc11e84e32d06113c22484332d0e18642d9407f813a122c64d4073819207ac06180dd00fe01cc15f850d01820b1c06e80c303d612a427881bd1642038c12444a98a1a4f14bb74249967626d459840e3849219ac1ea868d0502038c97a8c052e6222a221ec6950ff644dc04442bf80fe0fc415f800504920f5497a88a11eea10f459c871f166110f61ea92f511423dd4454884b0f921a348108c3f187a15dc26395a512e230e41128c751809092657f89b515e901ce0f580dd0186032403f82490a1a030403982c785260ccc066873f049626648c8407383d6037406180c900fe092428680c100fe310c5818c6b167e19ac14086e70fa622a4453883d00e613c46308c1303271a24b98407380e617f444b8c3480e7417c1f8800500e6064c1c48fec857f0a4c199900f0e7e1a8c122824b12e618cc27282b7a05e41aa124c00507e2310c6338b0318d619741ea870b0e7a22a44348249167e39041638c6084930f5432e873d1152212c3e485772b4a131c4b88c591826089463a407f87e20c94895933d21be0014853928b00fe09c424284e5056d038e4da876d07aa2bfa064c0c903d6030c06e80e306560fc44d7817f188209241898c6481c731b4064c0e303d6030c06e84ad0192092628686950d5a4404855827b0b6619544d840c983d6037406184a9087a1abc39d88a9114e22841f8832b10d2212c41e8f75135e064482f83f1187a30fc4ab865d21061c1c2658381049230ecb1395c1057e032459842498322417c19583f100e650241bb85f1028a078c12484e509b9132e4ab871b2c3a17f40398c3a895b030c265869503d6143406e80e30d5a4404855827b0b66124c25645b390e21382265cb9101c61c0c453882318d6310c49a8c3481c707ac06185b30996059c25480dd037a0fc419589af02fe038a0dcc8a71156208c3d292b70372105c63f44cb81ba132c0f580c3081e16cc2b646419f364854592456d87be) (ReplayFast.packedGroup 6 0x79c04581e30e42043c1ef940681b700e40a187410d1100de2fc85c70b6a00e407580fb02861c4c3a0854509661bec2d48c510906054478d93bd0ac2157429994eb05b200dc23580db2cee19c43a286750602340c23985290d9e1cf421882592c7d12ce2fc803901f617d40a885c70de615842ae81f321f616c429994eb096612ac8a8967681f71d040758039288e51240a882d90ac215743be85f90b8e03ec269921b22820af4045808d011e21cc1ed87450b523d2c26640fb8bf200e407581510aba1df4a2494470e8207b40f987c30b620b648d885c702a2142407d87452282148c34887388f8716a485e85088bf300e40a8855d0de60b643be874102c217e23a0c0390e82021430fc15105b2187a3a0c03902a21fec0f6461fa3621c822fcc3db0a1116ce1ed861e883f2e2c6318c671792107c6174551974a32ec5878b592a9231ca250c697014e4da211ac5b3094103ae01c80eb046a15440ed85c10bf118ae1ec87f68aa300e40a180a501d608d43f784ae81f716a40a885c7209a46fc39080fb0a1a15440488745099908d601c82d9028608d41ec8508846b03ac11a87dd095d08d601c815101d612bc0f687db0ff903ae01c80eb046a076c2fc84af0f8659ca11ac0eb288600e425780a502a20b649a186f302c30f6428740eb807205443a0881b044600e425787c3095e1d04042803902a2206c0b082d90a8a06f48d895fd0e42047c92394870e0208d4315874301d63c5a40dc77d280615723a0c03905b21d043fec03902862e8a3fbc30103fd1fbe2d492ec8fbb16a498d47db8b5252523ecc58725211f4637d842300021cba3e1c6fb0e5e0004287429b86020a6c79741a38346590472e41a3834606bc692474187b20c043a087628f2f3aac73781a11a91115e36586c908f21a4422b40eb8a121d8c75c8e3b1c123b6ca7b928f008621b41308f2f1e4e1e5c07594c08f7b3ccc7048e3b1e4e39e429e88348f6718bc8c4461f8be21d8a257c0390c3e00e416c84ae8f5f1e9475c47ada9ee1422087d585021d069e88f81a71cb91e9670d8799835a3cd23c9c1a31bad13a62748d2c8f1344242b94785a7ee21b4461477d8dba5852164c0031e0e3ba41648da08ef7521c2b947718c9e441a3b6c69513321b223b2ce8f0342357239cc6f30e7102ae07c82e901551d0609b813500da52da39fc6910e7116ce2d981ad1c9d11a623884691e491cf669c8df103563a6a39cc2d92ced11ae6e0846a8e6f243463147319bea1cc2390c561009e457a379c6dd0ab917d6b0680388b5756140a8810e8af70214a4387b688d738b42d5815d1b7905360a686f31ed211ac7a444e989d2342c0d08dd089d306ac0cf8d2088df14f42bd446789d217d20a6c46d08cd043e087814c88cf119c2378f508e07118c2348f408de711a42388f4c8db702140ce801f029914a62948eb2829b46c48af814d0339176630b85d88d9f010c0208d708d1321cc30fc2d907b517ee30f93b88bf30544982900c8beb296475845b39b96068c6ed459d84ee08c2294ce030356353a274c4e9034606b46e744e99caa069c6ef44c18efa1dea14dc59d053512867358dfb033e3aa220dcd65033e35f20a1c137026a4bcc0a143399e62152471c42e981f2487c9bc41ff83fe39e215bc173290507fe6d98e08834b01748ab413b97ba53e2061c71124c900f641d9254807300e4b4580390276030c01e8c17188607fc61f828d18761c340d241ff8276310c01e8c170e0e069681d8c26807304ec01e8c17018600e461f86fb1706309c27190d7224615944218823256e105cb0a93d4807300f40d280392ec204ec0d28c27187a2e0c06182b718863f1c19c8c38834b1c4c01e813b182e123420d8b8282b70694747413b82b604ec0ff82e9091a5cdc422881108022c6c347968b171613bc262843f2cca2e22174c1ff02b604ec061803d05d21bec20084a10cf2333c1e084c107f21d6cb9b884510861f244258823125e1bcc61744c188025cdc4218849104642bc4978b2f09822efa250c5b509420fe43ad875d0eae167433d8531091a5cdc66b84e88943100437d85b52d161674b9b884510d214a42b2872b0bfa21d4b3284a08a53203c90984a1978e302c59b83c506323402174c1ff02b604ec98585b305d20fe43ad973721ae419c617884d09de5512174d30b0b660ffc3ad84a109de0ba429445b3a1ae30c2294c5f9177d13a66058afb09d25d1a250cbc90bf2318a0ffc13b03fe5d8c5c8435389de27b2146c691122507fe0ad813b2e6e210c81e8823117224bc8b88c34827704ec01e8b7f02b63054497881f20ce3c8cb8e817f255e2ef209dc03d02b62dfc0de8c250e1e14a460a852d0df224bc094868920b6207c41188271f2a10e47ba8851183e1d2c3a785b30b7617d434681ff18421b6c146831b0275056e157815a85773fdc46e42afaec203720adc5fb01860adc7e381eb0b52037401e815b06a6128415782ba86a7030c1a984228bf7030c15b8fc703d616a401e85fa8a7313bc41f42e98ace0ba2260c28b0a71030e9b184c1170613045c784c1007a030c5c88b7f22e222d445988b910461d9c3b59223170e1b3c5c58703171a1b9c2b5843b170216ec0d692ee8e0743e45c087f72ef11b3e4518b808d9b12346bf42e985d224ba344c92f24c63eda2d9d09722e23072260c03d0982)))) (q (q (ReplayFast.packedGroup 6 0x4f542bc878b106d0a3e51497831455079e2e385b503ce16c42818513096a0a3c2ea807318da3eac90d85ab0a56586c1f08ecb1abe1d440d096f28bab06642f28e90851f171c2d885150a26145c28181e70b6a228c25a871718da1754147822303064d148e98e908bab12d4945838f02861ccc39785d517451c5e27387dd0e2d175625a9541287e175447a85088e2f2b6c66f8ccb194a33bc0c18881002e1234340884516e6204417784c5087e33b22f2c183030e2a320f3c5c70b6a16c428185170a26145425a81e70bca1c5c01b8073043e21c238bc19917461c5c41f88788e2f1d94359c21f028517960f385c70b62145428985170a0616d445185e5107e2a8454982b31529179625a8765043e050c11141e78b8e16c425a85150a26145c28184e70b6a225c64f88bb006e01cc10f88350e7622a4425885102fe061c3b985e503ce2f8c5fd8bfd200e1a0432e87970e2e1aca428c8350e76228483388512b8a3092428cc87091a214245dcc9f03320f742f248a587b639d244bc89711470b640394897986a225c552489da9ae158236fc9090dbd2216bc192070e1a28249338a0e90ef284463d8a048ae3277c7c889f081db28a4bb18a34808b20f432e86f10cfa57047a289a92c3a180c12c80450ae203b43594699a336414495783f306561a64aa088772b26221244bc6f103064f4493f903d11564ea457e428f95b2225c1478ab6912f2b048918ab6910b3f243994881a83e49fc642487d829e1c82438c8710e0e21f40aa9207079a2efa43ecbbd182a22bc2d583fb165921e69b68155152521c661088f7179521560de8183100a21c442e88552f0a2cec1778bca90e3060c40288552f3103b6076914889db22847ba88a910d2593c276486f87f616ae2d5905480cf21740338bc889db411c8ad83e109d921b60c185a090bb060c92d48578ce64fd2429d6e71e8921462d2852b1f55211e448891e907f20140338c629073318c4da8ac4906b1b9c3788cc88fbb319403988388ecb1f74033876511423dd438f8a9680cf060c033477d906a2a7c3be81831f9a45d45f3978317dd20d641a806703062a5a41ccaa303060c4c62048358cfe019cbc1920103062a22418c74b212e1c3c5224829813a4832413c1831037061c54347ffa6361ffa37fc4990dfd204e0c19238900b1c1c3738f7f2aa50c1e18382ac88772a4c551843b15411ffea4a80ad015e0714011806d02a51ce639c8a94891f2cfc2478bce8ffb0fa459d47f7955a2ac4536876914f91fd633f94d91c5d1fbe0c18a8e8fbb2a7c0c1955310aa40f484b929b1156488c3edcc5b1672534462947d194064be450440c98b6a03223e1ca2525f2292a3dec3f713c116ce0cc85b2899f19fc267920f0ec91ebe3818a168f370f7416994108f2730c40948b8c8f0b26f40e2944f27f91df61e68bc88ecb4ea43788a9485cb0b9457a4763a7521d0637886e714791cf6383977c81d303a46f144cf8e0e1c3c56341e383c6133c75e4739954215a454b4703937a0f9c4f946f389d62a4a36fd3a911821bc44f546db8cfe1a2c51646cf8dbe1cba1e9caa307a629ea360c3e513e51afe1f38bbe8d13108402b462b9f2e1c9427945eb8d1a17aa2fcc7d90fa117d60a896a08ba31bdc2e845078a0e331a2cac5b5193914a636e886e89e3199490c42a78e220a9a269ca230842294a266d783147512ce9ae83148003161c00044af941e26f45048813140912561f489bc8907321465f8cad10262b02239c0010b2911bea29872e88cb0f242324131803e017c09842e981f20ba4057446b8ce21d1a0adcd5d02b63862234c69301f510c603b830c883f2a84af38a948837130c278429ba8120f72122c6bb2a31090633982410cad081e236870283cf1d9476440ab8ce202ac36441e3892a07240e18d84837f091440241a78cde55ba08ec7ff06f1043e087811d1b3a38a20d1c6bb0d7e53ba0b0c763034e1e4c6f3414d8836362208ec1c703863882087cead1c6e06fc73840fb8d964dac36440ef8d921b2c348863681d75a0c249889d01dd00e60d185e4806f00e401b80fb021e00e416c83d9095e03ec01c80eb006e0b649aa80f101fe1bec21185972306266414d410f8b0e082c0a881018ac21bcc2ae804f240a21ba07dc039006e03ac4008179288e51247ea942b05b203ec2e08fab0dc2413c863862a81f700dc07588010b8605e4a4885c10072511c0a880fb0b523bac0a6942b072a09d4986949504aa16d48488545037a04049fb89d911861e140ab81070f3646943fa820708de3daa080c03901d600dc40081792122170ca4886cb26c60b6420f40fb807203ac01b880102f20e5413a942b05b252441ed85f105b205442da8545037a170437985610db65674a0a8f3308d21ef206dc707277e1c7201bc03905b20f6401c80eb006e04042c380db25e616a4a24815101f61422080c03701b603ac01c810101d646f401b410180021c9c28740fba92a047206dc03905b217c41ed803725e61eba01bc0eb007200dc13c81510de6158402780fb0b8e040423a807901b61cac360863281b705442b084750202036c269921b2b95036e0a880db03e503ee2d7803902a21bcc16c816081b751241fd95ca806f03ac01c80fb0bf2171c01b804901ea036c2d48c51090623a40a8913509a6222c29194651fe5036e01b803901b6) (ReplayFast.packedGroup 6 0x15049568349259606d420e82610e2a242c04d8fee867f2e2c5bf904b163507f65de848f2ece2c72055cbbf185e3054597865f03f9021e0438aef1efa466c6008b2b16822eec54883c909f5021e7be919b064214ac0438a9f150e29ac3348a94810f122c0c195b7108a212440590af067e19b404e84a50156123c33480871671123e5de84eb179102ae04e80ab185d0cfe56e8af115e6412c57e41e78d06079a102d6c700fd02ae330877280ff005c03f820501560cfa240c9f3031a285c503852f24fe212485791750782165c7e389e90dea0c648e4870714250cfe33883cb137a0b764f9818d142e45d43f59209140d02ae2d480ab03322a4433883cb152a2a1c5358187013a478c965867b024a595c5d140ab830602ac0cc833f24fe21248578845101619c42d483cb22ea2ba45dd8183013a20a42ec82dc87970f04949830085bb3484a4a96b705ba120219fc5a903060cfc5e98b051f3e0f243f5903d10da168c36a864323650cfe0c1848b0b46212485786bf177e3e7457940ab8b52304c61a8183033256e405583c12e4e13c47e38bf68157060cadc8849215e2114405848b160602743368d292596129429e84e71a42123c34b80aa840b005c03f85a907960814156ca0714064fcc3388895108a217c156889513d2211442f89d31f0a284c50687070e020c1e25a92d127362782156d15304bb27a44e98f851419081603f801707960c1c2d48205152214bc9f9886d108a210c81e885f10461f5c45c8aef04ba2df409486f9079e1504607870725422cac1568c09044e176c95142ad8ce21c0425a92d084bb19c41468c0b0e1a411c95083e1165620acac0969920524b42102c3cb0b524fcc2da833f14d6132c274809d079e04a433686f923e61da4245852f112a5d1c08b884510862124236880b0f9221a43eb87a7105206ec20b8a9b0e0259a430a825d044a1efc10282ac89d32a0c1598fbd14f9132e5358a7b0ed22254422880b1052105c87c8a9a867f122c29793f3030621b442288431092202c41187a7067e027446e882909d2132c5c383cf0a75132e3388fc70e0212d41e084cb1a42176629e92ca89d3105c2cb90f9078214ea19fc52f10da40f445c884310462b8c95b833f082e1c0430a8f1e860f005c2d48c03002e2a5424593f30ce2060c2d18845207a217c40587c911722e041838af3013a19b41e78829094a105c2738c310e0e4a845979699049a178c17c85fd055a4a8c11284e5acd230aa183c48b0306168c81e88b910921e9c42287c91016217c3898597051a0f044038af3013a19b441484a5036e105c0fc90f912a230b4615870d2546089c9508306879716a41e58a16896b40acaa095a0884f454c3e08a548533277c4f8817f2a8256e414c884514aa217c7c243cba7e6066e5528c3518262e445818183190501fe00b807f0796066c00b85a9137a28445018a0713e619fc245967d108a5c0c4e9419b879616a40cd8a87153e2a54548866914d5066e0c185a90336300c25a8bba8337060c24585a3207a22e40cd86b7084e19f45e4442784562f2c3348afe8337122c0c185a3033621243d388431046211440585a90a5e4a2c1ec83010f163f1c29d419b977e1afc0cd928b17010f2e50b85a9182630d46338bcf0cd22c0a15aca031422281c509867f089101fe03f80170b520ad450185a9062228445038895207a22e41158a1306561bec3e0872b141a185c2138675141e55bc82383e12b010ad650b807f802e01fc2d48c130b520ad2188c3d72aa21d8a15aca911806060c93f8845108640f442f87d71172139437d8aef127e0cac4158b7d228a1cac09486f9079e0e042fe842706964a8c1129669181104d609a8d0c80ff1d9400b85a90e761d141eb874300fe0ad454a8a6b14f6027409485c709ce585491f42b58782122c0c185a3108a210c424903d1016208c3d388b90d6e14bc3c584170a7655bc01280292a8202b4188407f802e0f5c1e082b5152a2a7c5358a7b013a04a4965817f00fe4b4453a42b587ae1d141e0848b0b52060c2d188451086212481e880b0f92208c3eb87a711720f2c297878b082e14ecb3485d909d2089432282b5162914ee19f92a5287913a620b96492cd2176401280292b02550411280ad026a0f8427490470ea614ec29e8b2717111e2e2978829256e2b8a1e5c3cb15e619b43b9c4a509ce171a39dc5a92aa21d8c2e386b3287e1cea35bc6b7185d1d8e7e38762867f2b8c19f92b68ecb171c2738c35154a122c0c195b9108a202cb7b8b028ec7338496f4755882e0894b344751830639b239dd51700711ace3d681608cfb061c94f44b5a53e49fa0f3c28b2e61005e0f3936303ce41e435984b50b8e079c90984e70e76005c4e789c91396273433e8750802f1cec7be919b0eaa19ec90984e714261d8c4f38a31147e27fc0c680168ec7283c50887518cba180c9ee87628e771d648cd83e125162854508865d137d1c5e81590ba86730ce479444b58b8e1acc0cc85b1096a0f7401c46b3ad8e079a2f2c83d23e115e68e291a28a2f2e8c80380388a270e3c39941e78b8e1c5c0f385e514d2171c2da8a610cfe1cec2a285b1093e12c428185170a2612d451f8a31056615e43598a648e77292c3e197630a0628c22f2c5c70bca1c5e28a85b08bcb079c2e385b10a06175643b8a168af33b2c7b88d5f1c36)) (q (ReplayFast.packedGroup 6 0x2a9450b87e1167d010600380170e6a16fc2c3858f083616c40cc83e325e60f6c38985b5075a0d2400d8f7d0eb2484c86d83e1100e0104055c9cb13c60f144fe40418eb20f8424f8713046a21cc2338d8b0972053402080e108c213042ef82690a02184c40b86631ca605946ee8127015511869c7845d838a2a7a1a4c7490691107639a86a11d96386c3cc8347a57642f4a04422d86560014853834719725264253822c8837001c00b85910b0e10741f795a325a24aec20d833e884f1184212c73507b606642128161084e281a20ec1990e6a466c22e841d07b64bcc230c161142d117622e877d140d11768cd8735083a4bcc21285b3084f1c0c04344258e6a16cc12b441d8e6a0f8a20dc72728110f8e1ee85dc878b0a2c8b7401b97f6006c6628ad714c62dbc1e6828b13350d2600d83c5069213321e2ca47158a21745f743498ea241c44ea863d0c863f44591425794c6133452341e9aeae13da023c51d0a36144a003c0070d22186c9f481e8800f1cd42da80170b7e161c2c78591008e06f40648257014e001c12a845b03d2127c7f1834920be0fc48b983c50d5609ac99e43c58e6a0f7c4718da31aa23cb47308f2886930f741698da31e5a3ad47948e0508c2130c0af87b483d31cd42d8400781e6028c307800703d20e3c22e42578e6a005c2c38047019241e42c885bf0aca1b2c12685fd13661af415e42558d2a1ec2003c0f30146183c1c78006808f005c83c85910b1e161c2df8713100e1cd47f185b1093e19cca6f84a108b60d64458819f0656011c31186ad164a429c3298348808f1cd483c819f008e1a9c1a383df22da238caa88ed91b463cb47028eb51e5203840af841b04aa095c1298eec833f100c0cc83dd05a63c840f18e751c0a3ad40cf89ba86b33f8c36587710ff218bc391872929322054201832b068e3e5c1a4d2c707be0ef21a3c32b000a0e2c244949906f50cfe96390e2857b281c5048a0f142e2814130c52f2009081633785630d850796386939a837f3cf479b853d1c1503b6320964881572d545d0953d17cd023e047889481370fa4595408fa07a22e4bbd40878cfe402202acfc7069e59a200bc05526c6021c02a80170b52023c0df86711f7a02ac2e3851b1f56054443786dd013502ae10280ab01da3ef40f2826114460acc50c42619f7a22544228a050d163a344e941e593f65d8c4fb40ed9f7a28f4514870701da3eac2d5852b06b102ae37d80ab140e4a2c0f2872a840b3ef45008a27148228cc1028a6704c23eac0a8886f0b8e1b74299856113c2139c23d94d705161a3c30a8a550cca3ee2130c6eb1466293438591ef0ad229548d791b70e02105c21f861514b9081637d8426837f023c04381bf1422005c2d48087140619fc00b85a900aa021c245865f206628247d5815110de1b842b089e113e617ac1e085c71f8e475c18081ed00a632f421241e58a5e280c4f98a0913d222543e086f90632210c50695e90c2e283a0dfc087142d023e0438055002e16a40478a17037e280c16c83f127e61cf450389e91426282444a86f90ad247bc42191af141a20bc41e841724ae59a48d08139281617f4b7a837c837f1bec8a98a03030b281c3e08a0c81570a349608c510a3614343d99140811f021c02a80170b52023c0558a1b14460b648c78a1c8157061416c8a170e7a02ac6318a3b13de491452388950ad248bc42140ab8cfe1f42047c0170b521bec49f882b2c2a1cacaed8087011b4f54503408780aa005c2d485b5006e001404385c72426545cbb080dd20f21d647be971329122e8c16a81e51139021e02a808f0b6a003401b8005002e171c04386710119026e2b091410d221cfc0f6916b0579021e00b85a900aa023c2da800d010e304c01b8bbb181a2bbc0c383c9251621bc60787911655023e0438055006e005c2d493f307ae304c01b959f061e37246068aef168206fc0bf831305b23012043c055006e001400b85b5010e003404d86710b8e023628e851b0a1a0544437856122821a4439f861d03da0c3415e808f0d8a02349b8409b8136015404380170b5216d400685c7006e00147d5815108f614cc2b0847503fa02ac8e181ec8157139c245817f2b72211440580ab0cea4684a75967683fb197c3368afc8157128c2528421013a2be204dc055010e16d40068017013619c42e3851b0a1a21bc05581510ac207b48a082bd0d2245aa055c037000a054439f91408137026c02a80870b6a00346188bbf186a30bc0c38fab0b5614ac1f095b70a4a420a04dc055251600da043c01700aa021c04d803707ae4fcc82c803707ae567c0bf95b91086208c41e80ab108a1f244c7822505b2400457a8c3d04fe19b404e82e50561079e16c8c3e815702acacc93ab070204946d540ab98c60c4c635409b806e0f5c245842325be3f1c32c817f131e56e42e38225108a139c722880b203a2be2043c055002e00dc1eb959f27e6122c61a97a1206601fe16c8c2680ab005c03f820520f216a402a8a0300aa26f402a8a07010e2844b3e88450cbe466c0f389e0810f27f47be919b13ee412c4f040558b52021c02a8bbb18062a445be83c50632466c59583e3013d01562d480871efa466c04d8a7b153e2a1c5498a75078a197c34080548137060c055852f2b72210c42488230fae1e9c85781fd067e04a437c83c50632245c95b83470c22) (q (ReplayFast.packedGroup 6 0x1f640bc84d910c61dc4b72928b005614ac370914102720dc406485591fae03c41e08057077e1c0c53d8a870c422a5202bc48b02fe06642d288490f4e0ab40db87f7013a015c57c842114dd032624580c9077e05fc2d288490f56074c59091d10fee2702064c1991a3a032438691d11526060c24040c9978e061c0c689c88187001c2d840938042161c00b406d804218b4317861b0b0e480c7de85c711164382015c5870dc60db42ae40218b0e0af2003c10b0c5a18bc28a85a9004200ac90192c10192001c50a402ba0f20084061810b0c5a18bc2fe851510ae19cc2d4802b0b6e171c03685650b0e1c8c39485cd01d6526400384a10906205401d8a69149628c41308a5a80772e8c91b850880570084061810b0c5a18bc31185fd0a2a215c2e094df25160adc0158079071e14a40b684f30d9e1574049803b2a82029425740938a2a5c8c0498697296200b47e4402b8b824a2c15b94df0186042c31185fd0a2a215c2d480fd2e46024c34b8feb2962259ca36855b005600b481593e70a320f7c31582a305a607fc4db40218042017c02e804f009616a4106950120f203240ce88de8043017c02680210096030c08586230a2a19cc14d81f306f652c42c3872306560c8c09b82211746049a14dc51502161ca42e3412793160134025810b0c4617f428a88570b520dec18b812681870a6c28a85c7053a262c026801f0092012c14d810b0c4617f428a88570b5215942c3940f24ba0dec1f0831706560c8cafe8931024e03248818391079a3e0c0e2882d11de23e447880c311e5049e46f88d311b2235c46888cd0dde049a14ec10b0b52145414d862f0b6e171c2c3806d01f25c8c349869710ae001c1ac80c914290a6e085862d0c5e188c28a885701ee0a7414d912f289a0ba48698079071e087c15b816d09e63f2401689ab29624f544d38c14865b015c708853d1ebd0ba600e94ac853b03dc054429b82161aec17441f380960134279419f81f24f4a085c10b0a2a0f420cec8d311c25e0c46841318d8228041f28a16821717042c785910b0e159428a86730d861a5cb009739053a215c2d485b5033a513407c8f5d021628540398131218a44143db819f004a008cac7832b007504c64ca88fb122a261c1c189a2821717042c3845b0b6a001c098810b00e644c4350419d8b82145433986c30d2e58040ce800700c20174186410b821623620cec591033a429c09b419d8a2a0a742c385a90b6a285403985c10a122e8c91b94770536163c2c885872c0219cc3618697078a16a413c872701463f8c7ff937d061a01741e1832d004e00ac20686e3214e0f7c19583ad265e06743cd81f310e6273a196c57d0866429c2cd80290a6e0cb21e8d6010ce61b0c34b85c7078b3d848ce43c381fa001a1d6d4930e4e4702157c0370b6a17042b080dd055e4b7c0394383897e02d421f88b11b6a116c6d74349a496123442087cc868f161c02d4115822a3b42178d13b29310af60258f3a857314ac1904291a3be43d2147c5cd06c109a6000928a84af3f1c57c42358ace0442116c3d1281609ccb5541e98a5e00f20e0c05b0d3105861428319078648ea0a6c3e70521049e388877910e9044681e876b10663c8c2dd85b9082a4212070c281050a0faa006c037001a0c8c86a40d18e1e40842988d1a80cf378c6b381c11ba501060338f7d000e005c02d921320f2116c0208ac5156a41d45694041a3364dcc765804128ee563c7489297038236e2033c0d1002e16fc003937300ce03840208161154903869b99419022251dcac7814d0d424a5c07040679d96049c0b0806725a20fbca3b847c80cf0584765819900ce3a420b0c4cf1071019e03381c304ae5d4c50941278572049c1cb92d107de523ca3b8f3f1c36392423e83ed0fe6517a093c1991d22043e81f87ef14010346068801681ab1dc417840d1821e0cac00392d326e61cd42d894df01a2049c06a8161078210ec55240d58d2e4b44b9182e90ccd034608787350b62537c195800725a64dcc06880d502c316fc2b2830d0d961dc4b9185fd077a1a4415e948f2992142206ac5b129be4dcc06a85bf25a64dcc18683df0d960284a07859902e23f9491b81c481a31cd42d893730b7e0fbc968838301a2253a087c00725a64dcc39a85b1033207a40b086972e464fa41ee82d3090a16640b8879b25fa043a0f4c73512aa05961ee8f3482c3100c74181e3252e563a0a6d3732832563c94b84dc824f27444e689b51389034606891c5233e0bbc0f440e1934e0a3c51940ab8d3622b2020c5790405006e17380cd08b1001e39a8007002e161c00d80c926c616fc2d88a17140e22142ea401b800e005c2c885870b7e1cd420d801b06565b1c2e6804101561ca4393838d1f2e526496389af01c21e1497895350a2d038635082568157161c2c885cd00825b1c0558127142e173402096c70e6a103c0708f34824f161c2c885cd008219fc09389e10dbe12548048a34824f1734020873501c2058428492bb28b650248d183e107a61fd2070c5cd00820d1c35040abad8e107412b4041871608b200dc007002e161c39a819900820e2c1ed92f30036016c213401b800e005c020838b25e61cd41ed87270332106c2c88587075a0d2400d8f7d0eb252641f080ab10e6362c22e40418e6a001c00b841b0b0e0f8c979804100b619742128c35179e) (ReplayFast.packedGroup 6 0x24dc32b84392586305213fc6790cfe0d6460a8493126e4cd4918827f04762cbc1f482ca8607196c182887f10f620747ba977b0e3e0f84181405387ae0c94029430386060e3c61343058cfe4ebc35a9711180619e45798c1505fe124c9188b2e86072bcc9518b8082d3196c614849b18621c1c374860702d2241c43f881d0b9e0c0c5c0822715e50c0e1eb8325194105a661887070cb625344a88af306060bfc182886102d22e041eb83252abe1114b8041698c0e1ba4383867f044e4a8c38283a3095221640b4846d1eea1c7c3ba449b8cb61bec2d48c030916126cb0a84a115e6281c5c0809d006e2a5423d884510be202c95186b1094912863538f130c6656b450380372b16088a24dc5a90cfe1a9c1eb893b06221d8c7fd92df1b920c3c01483e103b605fc00b90710b0e519c1728d0314691226210848b112a246442286b12cbd0aee0c1836c827b00dc244813d17262b945408bab0a5e122c0c182bb2b6d12265858ba1196e0f3c88644859e6a386c0d88d5e89071bac37686e9173d12069799443002d11ee0c187de843f087c03a82d088eb5664435889488cf19c41c585f888c32a4c40d95c5152911765039123140911664fb912313f110ae8118e58853702fc14d842a8653284c4f989e9140e1c1c375832888a31aa44128f8a888349fc2d1848b18050a267e290f31549020629785b50e0e579c15986eb107600f408689451292211a009c08105160a24009443b82a2583a1f1c77107c6297a213c5d5142909c6229827081eb194c32780f5111910964de87f7154d1076346977688370cfc9684415ac9a469a205c3d71f8d0ba64aa92948007000c174414f8006053a02bc00300ad0fb600186fe840b000c10243eb80061282020c0030081005e0018016843f000c10f43e380064ac21e8c0030bf5090e0018242879b000c90143c78006158a168c00305a1029e00180a68683000c1a043c5800652ea1e1c00313650eb60018fae874b000cab6438f80061d7a15ec0031c450abe00190808553000c8bb41a5800643120cac00309b104ce001908a80f3000c8b0406380064452030c00321dd017e001902880bb000c1c7404f800642da026c00310c5012e001902e8093000c7ed402f800600ba00fc00300f1007679185a309163012001c04f0006012426e83ac8007017400e801f009a0124030831505da3c4c00189031221007e00f85af00ba018400e801f00c6149c0d2804b00be232c8fb82a927e200da025d1310349007e00f85b5055e069400e88cb00be0174030806323ee06541d5804b0a4616a415e80728097232c01b80050b6a013c02582a90b7e1d1c09942bd8b7e0af2157c1a500be0174afa41a5855e170c0d282ae847f1a0411f401f91da0f0c02f805d2979007600e805f00ba52f400f41338ac201ca00fc01f0b6a007483c81330e6a232c027804b078a17142b08073074a23ca1e2c01f009e012488d83ad934e252a00fc1a5003b04cc00f801d055e0eb40cb83c5131656141f092b312850f16157801d003e065cac282af07c20eb40bf81330a86252a1e1c0490096468a1d6d07912fd0abe024804b03da0eb20cac05f00ba007c00e8049009601840318197149e47da099c97b003e04cc00e82af032a017402f820d075b012402581c511d90abe02e805f00c204cc03191f7055e012c02481ec855f232c02f805d009e012c15782148267232c09993f3006d04ce9f9913100be007c465813300ba083400e87b71745043608685b8874b013c02583919ee220647b141938502064a06ac69701a90e0e6cc84c31de90db634586cc86b31a04b824271a15a4114138869b2c5a4bac6f581ff0a6a1624205432f9b3e130c7874327861e37fc78941efa4e207ba174c005064e1b8a15bc73704910ab633b9404853b044c1cd429babce11020cdc19b14290a66346860c833717c40cd85f113d1098626a8c12844303c407e85110d2a01bc03880fb08a6249a0d7c7e90fce21a42f24067838a4d1403341ad9cb239d40d681af1ba6348c9a287fb0389084e3048fee83ff418c24d414faa8e0944108869d239e0a542289187065e053c95f41f3a90e00047dd41d382da084a0cec0dd00e63fec01b419b878e27ca093c4bb2921042e13e89da8033142c00c40eb923a35da064c03713d1026e338969880db061c8ff82970daa1b6481e95290c8e190c1d240578d2e438405386c8808f00dc50b402b912a210c4119759068a3e2a010c02b0b0e008491290fa8057161c0108733012605e4015958b0d9500ae2c3802121f61b742af80468043015c036800712c218b421b80210c36161c06480c30df619c43ec801706aa218c7eb85c32dca03c4364802b22821a5c2ac837101d631bc554809b1e7103ae1968c008193001c83c8c1300af01b400389610c5a10dc010862f0c3641e42c380c30df619c43ec801702f2218c7eb85c309b21dc4b7280f10d9200ac8a0867b0d2e4a2c370855906e2015c0648ac315721a2456840c9891603ac0648551148103ae0cc8fc5021e3472064c3bf03360a6202bc62f0c5a008406186fb0fb241e42c38017005601b430d88632dca45041b881390dc214ac94586710b861b2434b877102f213640fb800712c210dc064805707d22cd43e08b2e80af001c83c89610c3618b421b806d0186165c0108587002e07dc37d85c30c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x471c609437597460cfc6df819c807f163c06185970df616fc00390f9007e1fe490a83748797008c014887c876f05447f28036876b0fdc1b443b3846a0a5a068c5670e1e3edc068882d0c865c6a138c45304e215821d7c707273500d601a830e87471da461442618e922eec6018a9104c246cc36b809e86d30c3c1288f12824f0da409342c19dde3c141608da6805b08c48b6802d085e43e210fc005043d0416720810485cb0b9461e4379875a0fb200dc3ad00350dde1e582d286eb4a747ad4359904e3d4a1a4c3ad24650c7e1d6921a86131b74a44416186460582144c74905110c1601b83d28607120c5b340ed8b7e03b213dc27b07860c5217ed21f0f050bee71c8e75039a3c82173c0010e5d04062c3810085af03c40ee8fbe858f01bc82b42c58a1e16ba15dd4ab09b90ae699483b684ef09dc2eb94f2826709ec09942aba6660c52150cda90ff6355213fc2d729f9098e0ab80330086118c80f425f989e0fa41f38b3325a22f0a0fed079250a3df40fe8c1918922bdc2468981283d07f60fe8a990306282a0feca0b006e0c8cb3a8c29071626120fcc25103f20f2457e8add03fa097a0fcc25102ce478c0fc86830cd22cba0fcc25102ce478c142809d091607f40c3896f12d62ce434682fb05fa1a3c1628dff183e0e84401952f0fd249d454f880b03f21294b9f84fe82cf07f457e816715b9097e14586830916061c1cb86492b220ae41804251a722284211bc41d063e5bca114c03717021f8c54a422191aa127c353818983123db210bd5e7140d06467d88a06831f4e4478941898a3e3a240764163868e005a0b0c3212676084421d82e7082211520a9d21f2a6a572c34b878282930f5cacf4123940a10fc50740ed8b86005a060c57707b102ee28286950ce60304897400b942e002c07685a90b92002c0739393017503b62d780e7001617249c98037186a039c2e48aa5041e03b42cb828d0782313c0c1927f10921e9c422803703f648a472c81b7025255045ce8ae7176208dc246868705563a52076c183006e083c63481fb1cb250fc62b8de2817730d42078c6d01763092073cb911606039c1e78a1681cf039c5c881231869039e00585a91606039c5c880ed081e15b2076c9e114c629a41d985710f96231a073c0ed01ce2e4461a800b0b52568c1e08123942e313c01b812924522a92082c69d05260fbc12887bb2a85025699d8eaf012a418c17395ef2bf63fb40a940e781ce2f3a076cb9101ce5b5c5fd8bff15da4b642fe85ff09f9039e61a80e7142e00dc5428dcd14e5039e61a80e713e205844ef40e7986a002cb9480e7172204a46e692290b522c4a073d729072e06f40cc818d1149021629792b680ff14bcb29400b942e002c6098c350ed22c0a005cb950cca2e94210848b125224ac44a8919238e5d644228843207a17f413184711016208c45584a3259e3e2c27380e702c61dbc005807f2e621aa433d8bb5010a488c5dc40858ce21b0a03fc217054208a203ac05327e601246174053809230bc165808500ea014c614820f0b26281ca1483091d8d014e029808500ea55ac33885a918062e046188a07152a138c579847b2e8e211481e84e710be202c45c88292542105c597869725a20bbc3619541185a1674b6884e480eb281c042805300ea30a410794290b5a03b454a8b2f00fe5d3c1f494e5076a3af2076c29329ca01fe6188a950576305203ac08501da01d404d92d10b521c5a03ac143010a03b419586710b5201fc3488075002e16fc2c28105031e56b405780ad0e861b2c0378027004a12b2082c03b0a12048c3a1810480eb19c404280ed028616a403f86910b86170403486cb0312083403a814922810626601808500a601c403793bd0c6e1c0468396a32b0214ac1f09179207a268203fd65700fe2e8c28487172d1103b619586712dca1a5428694df0112120407680e329b60884a24911b002e00ec2ab837881db568c9688743023e3352042c597051a1bec0298085000e008460180ed0836281c0c4903d117230b482383e12b020cac178811c831311ec8bc8531157503b60428007180600841468053006e275c51c8a350cda1a142989179108a5cc414089e101360ccc84a882a810b0b2c614820f152a097c765405380a630d203fc5c30d9201a6ae9958a80a70624024c0490d4e0fdc03f4049986a09fc034804918561a9c50380370cea1c04195808500a603b46188af3152a2cbc383866103060a041f486e31fe20dd4295823b0bfa0d2499a8c1481db014c6188af3152a2cbc61687070cc20fa42a3408586564b441f782ef2a8255e482092e706ed01a60248c2b00d21a9c968807e80d319d437d827f010a30a42d48fc7096a0ebc0c8882b01da00b4034408584fe50fc2da86fb140e00dc08f820f032e0214111429f908a22dc81285a084ff102c6158049809230d48cd81698d4e01fe1878f1300a70b1c579404982d20c0c579827f009222dc38f807e809305a41818af304fe17fc61685fd0cfe196c2e4884b053e300c33c8049165e0a04b1a8c15266a3f7c02982cb806e281a024c29306660fd434e91cf0092195a14fc84b1016196c14f427f8bfe30b433f865b152a0b2c45b880b0f9e212c13f8c03053f13d424597312dfe0a7c25242cb952a4a6c1778b2e84ff19e42fe867f1022212c13f82ff0d622cbc149869d23f6) (ReplayFast.packedGroup 6 0x344bb18439047a2a4a030c061154a19fc0318a97154a0d644ad406380c2011454a8aa50cfe2a1c54c852f137a0d648ff829f0b420f84144884b207a22e453590970cc2053c54e4061937a2a1c7be8a9308c21a0424688452e0629aa022c5a9008a2a940308a931546484c54e919b0eb25b1c53a907907c22a1c54f865d00c60d1c945953d14f5018e5518a8711d6239c5508955047d01860228f7d1549011654a85a915461bc429793ed152e01ac33b8045027a2a4c249850324d22a7438694df153e4ea482488a707c220f4444831710a62a842c386fd09da01840318a7b077e195c1e0817f137a04a40dc413d98f60acc09e404595461bc49f68a970a5e0114549895502a901165438aa30de2239c9348a9d0e1a057454f865d27521e3445488a714f6212c0228aa10b0e13b20aed269153a140c249867715461a540289137087205742fe90f510ca1d9c174415da9ba1b1a09eca9f000e2a82035ca950b522a8c54d86f123d22a4c9f68a9724d22a7434285030926488c4548869027a0f049c98a9f1ce601ac14886a31ad904f679a8a6b0b522a8c1ea89bc826f00b4399412f82da05e4a044127ab460c02083c29522d2542417940b5806e562cacd820f058e08340ca80ff01ce04dc35780b50b52049c7e382390726041c09e4127816a1abc09b80e7006e083407f959b058e065410780652b1633942d487430e8a03cc1c980a501d700dc25a40b58d5e04dc07580e7006e083407f80f12b360b1c107958b049a1dc47a5867101f6015c33d96e5006e02d454a8aa5152600dc1598aa0816b16a4b728127016a30945968c15075e300205acdb9016a2cfc59784491655049e6108b3b0f265b2208fc7fd18d503ae0758037058e566c10680ff2b16039c90984690c72019407940eb806e3392073c03700ca1abc37d8ce50e5d019601b959b058e0654032942b014901960758065006e40ac107959b01ce10ba032c03701d6083c1638395023e04bcac5820d01fe04e407881f719ca0194073c5a907bd01961d58759006e55041d883c102fe16c437d882b00ea341c3a2872b0a56017c32b8e0d0d361a742f785ed00ca039c3d090670b41039e0da812916350196032803701ce0cb421240e787d206fa032cdff00ca04a40738bae823f00dc0cc40eb806e066401b958b058e0e54acd8195041a03c407f80eb07c205fc107813903ee568c08f81270a56057479a803705c2108c7e385a90c96193411c84e118e2169442288490f56062c53c8a71156a29dc566418b8546075456f80b5160d05760ae84231f8e16a432c823900923c4c98e84890546095a0c4cd6d1e25047e01b820f023e05761708f34823f20ac62892c681d704bc01b820f0272566c08f813f280e568c7c7859b0c9e194ca85875d02ba10dc0838423006e0b842b780eb19ce0fa459c415d919e40ac219413f86023cd208fc725006e066408f93291f1d04e601690d90d95041e9fb91e703623cd2079c89f12c6318a075c9bd060a3cd206cc18904b6357a06ac3f11379030e23b943318c502c62b98a0a805b005c01080b10a1a00b407e80f108bd00b62868179078608342f1906b005902c600b8179000e02c42d886fb05a102c600b80fd041603c40588021002e170c365861b26a633c2058c0c3002e03f407885c30162035436587250416008417887130c36201c9a980d920f20d540798d750bfa16d47af80eb1c2205740838139027e0cbc1318259070504fe7858f591de60964236858082731a1c21f88751b5e219c0e888b50c19041e621891b167d03ce00b80fd0b861b2c392820b00420bc430d93530722305a061c01701fa03c42e180b101aa1b2c392820b00420bc4389861b100e4d4c3fc80d900de41e40bc8355000e16d406180f307223222079c0f316d6533466940f39aea1c4c7af80eb1c22041c0ae80f30716524c26b832d040e160c09f85491e16096477940f392fa2cda058c0170b8603f4365820b0042186c9a980f100de02c2061c9a7156502c6365861b06d61c94178877120f20e2c1b785cb11060efc1ec830106723c8417d8289159100fe0268f612a1a0bda016cf610d95004e2c78591000e00840618671051a0fac01f8013180a309c61d81e51661004e2c8858f018619c41f5828d0b2e1bec83c85bf0b82159400380210b6a004c3fc96e50d961b241e1867b005a0cfc98d8103023606745068a03238e281a016c5911fc600b405880ad004e008c29b882a81630f6405680270046028e29b816a805b040c5d180b1140a048c3dc4013807e1c4c061828d100e16442c7867107d6165c37d90790b7e170400380210b6a09540f686c30cf6004c0908273005a4fc40c54013ab5a004c0c586fb0aca01d41d580a3033a0cfa051ca0d238e280a009c70f0df615940c5807507ae14b4979916d174627844f486f501460f843a988b7116a1f3c411882f0a7e15047fe854d020e101409c801304ce2aaa009c2f907c20b3c05882db01e60b340de81a50026397a051c0a303e107b6ad6870f20f2159435d8d6b1fc60dd44f0868d07da07c41f08753116a0914201882f07b207b419081390a561532122c3a707524e1c8ae824483e3078c0f889bc87db53bcb3b968924ee104c24e425581860a3433885bf0b1e16440108254807f41e42b28007007e0f4a12ac2551ad644021e9cc59186a)) (q (ReplayFast.packedGroup 6 0x430c0b084b7141e17f4035403f8e0e025c5058713070200fc79a83dd142a083c4e986e705b246a4504925f114d00fe1e08801007e022204bc749005e1c4c50a8097015627840bc80d12bae0e54848965507e209bc31882c081a31d2450a809706561b9c3838381005e02ac4f092e1116a20f438d85fd11661d9c45b87cf0d1a036c0bc81f701a20fc41b789bd2b163f5c07f80e7140a1ea40bf89d323524ad41e08a11096e0ef2073d335141e46ecb0e8a0d142219bcaec40d1800a285437389d323520f047f382bd141215a450340ab8dce02ac45987672b460f048d489d281571c1c823874d141e1a2c7208a04812f1d24017870713e61d3c45987e50ece15fc4e9408d9d5e295a044c2d31e6900fe0bc820f1fd2567c789900107c60942017c03f005e01761698164805f285c01f8381005e0e2c1c387030416284c36089e102c2283c044805d1419022600281790cea170c0408f81069e1d1a040c697040901ae3428707279a1c6c21c889910d2179c11d904f24de020202ec6850dd218041ad403f805e0f84191817900ba01acaaf829307ae0d441dd937f0112562c07e82ab007e41bc2d8408980ba3c4a035cf611e2501760178a1700ba2784128849507160b649f98a15142626d4504405d85f2285c017800507c20e04aaf83d7069e01747eb82ef01e20e2c1988a11142a0bb4a0d91b91ca2284c37393a480bb00bc1f0832305260efcaaf83d705f2403c0ec90c3084d00be035808905260f840bc802f2b163f5caeb82ef01fe03c409c8a1105e6506c32886a30442281450192411fd6269a017d2d11fb20cac0bc820b20be0ccc0ec81d7012e01741bf824b005e0234214840d105616c2046c20b00ba163c0464097872a4244af5408993c2285c035849505b2282410583e906560f840bc8097142a26bc0ec8fd903ae022402e858f005a4d5c1cc97830259025e4f0849505b228241058179012e0e54a488a1304ea404450685a9140647bc503409780ba0e3437d85a90486280c314818481130e54848826f059102060918a0880d727a41ec92ff1e69010e33883d90e8d00ce02180332119018e01b803c80ab4e848ea403d807a16c4014c03d15222a540308a9900c601ac40e80291536424c2fe8c5115424c9c7328a9f153a19c434880ed0d8500a602a840b152a26f40308a9900c601540408aa10dd601ac297802910921e9c411803d152229ec09485410aca005c0fb8fc7078206ec53540818fb2161c205801700cb05e403240558052419c380867500c6018454c803d152a26f4543852f01022a843ec85871f361f549de805514f502061ac8a87007a2a4454a808120f2466c54f95d114e902060318a87152a14bc01488450f9219d44de803d15222a943838fc70c220f0453d83210a6629ac3c0847e805326f401e8a91152a00a4afc8a86805300f454889bd14d60274380806b10462a5429795b702fe4b7c53d8129010a105c6838025005202b409a406b810201ac54d4081901226f401e8a91152a10844148a6a80d7210c3e389bd007a2a4454a852f2d7e56dc543817f25be29ec035907923362a7c53a95a914d501ae54a89bd007a2a4429788432d7e2a1c0308a992b6e05fc96f8a7b0252018c45a88090f462a947d08a93090203b47e383c114d6027441481bb1a1e105c0fb843d011202bc8d092c10155018e54a806315421ce454b803d152222548e388431536208c41e95cc80c7018454c89bd0df6018c2b280170e5e05e494580e680c73dc40308a99007a2a444de86fb152a2a5c29680130b82173454f81630cbe2a943878895238e210c54d882f1f8e152c19f84391746025ca4a8ff9135a1bca030c03d0c3101162c99180807b01840228a9500c600f4040806b152a01140308063007a0204891903d11560434551975f01a1043654a80452246210c3eb8823108a12340308063007a020437d83f7199e26f41888a6b14ea0f041738a7b14ee0e0437c8129010a2a6c3aa834a81032a6455280811526448c2468843207a208c14b83e1021a2a8c1c789bd028629ec37c808523c20e12086d123207a22ac378926114d50206552852f01022a8c903870d153a418c8a58a9f061e0622040caa50df602043868a9d057a24da040c6790e5a2d6c54f8a75137a2a9441d907d0f8a21ec45990310b42167c323863f14d635b44b885fd215a39ccb1c8225098e06a4158403d952a14bc0228a9900c2127c47588e71542107c3758081154a489c383803d021a20ec551903b103e224429f891f2172105c2fe91a1264d020654c8aa1010203467e78a9e81033ec4035d5bb1525018e54a80451532018454b856700c62c3454f8a99152e159c297806b1526124c0408aa50cfe03444ad870f007a043421c84e709ba57cc3fd830f1ada451c4de408180d62a4c2498a99152e159c29783970d3e29ac330808115461bc4baf90a5217e55fc45388a1109e208c83385b90a8258bc7bd84f902be0424248879c810319e466787590752195a035ca99152e159c2778353101e464c5524063808a2a540308fcf00c50186030821900c22a7c0228a99152a2a940358081154614bc90390bf244e1c344598aa1153a28bc8aa828881032a9454c849f0a5e2a7c54389bd06b201b42d08289207a22e484b8a9d051a418c0408aa080d72a540228061153e018e54b8aa51532) (q (ReplayFast.packedGroup 6 0xe92012c0710e0203b40218fc7009226f4191801906d2004c02b93c5142e19d49f889e10d821a342d480d3004e009423f957b069e435439e8753116e22cc818845913a6280c7468a0480e3010c00c8369009226f4076870100e2023c00b8209078e1b2c090822f0619023e0218049137a00641b480710e0203b4191801300ae4f142d4808f08b602c2047d3c3064216141e392152db901c600980430cea4fc407685a90e0201c4105801726e60c84b068535242a57f4b3b91a10d76040a02bc0e3237e031467b93728033010c02489bd011e19d407683fb00ae0334835801b2dda01c403b80190629015e1fd8a110d2e1b0c31386c90c4a0f3402b82af071205141a6408f81da16a406d8a030442033426e94ab01d64682024ca170b523f1c1e080430cea4fc402480ed011e3e344fa408f837a1c0c7e383c1112a212481e90af117245d482389fd278a2f1a024ca030246285c1f3808e808716a43808fc70cea010c04d81bd07b212d402492d101b501262d486750e025cf405680431f8e0f64024809b037a12d42408127025602740708b7c8257038457141278306348a091c1bd13f228044fa8703011d019603287d881d711e400d409b808603b42d48fc707b2026c4de80db07ea280c110822d019a0aecb3440db8d4e0c3c0c7409b8b5219d43808fc707b2010c01b80eb01b63c4c9688d6c8087049c04d80431f8e0f042d48a1100c6048c5c98b7917424794afc412380c64aac5e48e7d1819010e38080430137049c076812b0136048c38086750b5203ac9e28075090200dc01e852f030621b46e98845207a04a440588b915c62e244149047082e0f84ac081a682471c0433a85a901d600dc03a848116fa00f4070c1290306374a04dc5a91406004c07693c500ea16a4380867513a6284c3838307091614bc50786850e0e19b446288c913d206f42cf91ad108a210cb9881930aea0a1c14180e113c20c6c3f8809b06660b643b0837914121064091840682573f1c03a85a914222e2c60683c101ee2bf2009c623002604da093cfc7078216a461a8c13142e2e4407b8b0282370d3c808410d875a2bc207bc037013a04a48ed803c8017002c62c4095807a14bc43696a9207a22e494d9097048e03dc159822b2592307c62d83e1012903de5e582ef18b9039e1b882f1224e525a06dc3d7006e036c03492d1006e02d491b812e81b716b41eb84812b5a088a06cc4d31479035638885d281a3089c40e87d725460d2c30582128197566c1638638818711f476540b7835607240e38d13292a35da058c9a71409007e26e800507160c8c8b18e2b0e61000e002816d03a6077c86784dd00060c8c0a5933d22c6093c2f9801e8007137422680050ab2051ca0981d70006065415484e10ca644fa057c2e51e2502ae192920a80971554190401f8a9e012c00f80f109c102861078037011b4b7c0ed8ffa80f31e245d1406b8e0e14bc05b974480ab087432b4051abce07a2016c6fb002600b4397403f815600fc03580ae8067055c019403f80aa028419280ab0ee20ef47f386cb049a0014a478361281e442c02882d9000a524cad1803f0a6a046c972810280d702ac02a83250d964a2c394828e80ab01540468325015601ac1de86530d5a14841aa835e80d7015404680790156044ca47933102ea068c035819680f30c9400280790b9a11ba046c055064a023400280b1291e0ef43bf82bd26e502c605580af802e15cc05f4055864a0d941b080af07720ef402a8293033e21cc1b881c501a902be1928365011a02ac00280af1fce557c18686530a42067c03886ad278a09ac15e957d002e142405840af864a0d84864837106ca0cd4ad1819f0a12392470d91a325d102ae00280ed0589025e01f837a811b09e4410406b802e15cc0f5405584e64bf201fc3870712007a00ac02f0e0e1c4c1c08fc7002a00143a391830c961934338803f002e03b42b2966b00aa281c1b486eb0e3a22447ba806b09c2136c6fb80cb0aa6000a035c6db0e9501560be80ed282e4dcc26d80af01b2280a01fc015000a143a00acfc7007e0054338874700aa3cd403586dd0e2605bca25406ba85609e44f487130b260a6c70c834504723b7a02ac03f005e1c4c0958016802b00fc17c89e90dda3f1c389838100d6005434686850cfe02344f04015812e16a47e387070e26005451d8a210cca108402a85fd0186122c1599033145a42b452340978b523f1c383871314a228dc50f867f0cbe08849e485fd018642b423a8a4280d700fc17c89e91f8e0e04505806b17d228da035c6ed0e0e01ac33f801480d7282c5f48a3a802b181c00a403f80d6025c5058f13007e3f1c01783810ce202ac8848d3717d2275a055c7130d921b2c348827d286a15ca04bcfc7005e1c4c0358671002e03b4365827d02b101ae79a812706d100fe7e38275047100be0bc802f1fd23c4c01f87130702083c9aa880101ee03fc078800513a601ac508836907f60584a0d94b9141e22b43a38b650c063b8c8f3406ba7e601aa017c03f02f21c4c3a48381005e025c1ca9491212209d48088a0d12ee284407686ca812f1d2401f8707005e281c29791d1140a03b42d48179070e025cb72958b01fa013418680cd003241aa04bc713056901ae10b806b0dd6281a035c08900d6036a044c68d0d0a27840b08a0e80d70c8c1f086c113c2) (ReplayFast.packedGroup 6 0x448a014c48d09de325401e4015866a00dc1fc875b0769004e19a8015006e002c5058335002a004c165952f20f200dc5028fb11421004e00a801305b21c4c19a803706520cd402380148027004c00a8335006e002c50487130089004e19a8015006e004a00ac713001602fc0308015005a00ac01486ed0016466c4f08683006207fcadd8a0f13e61c2430183191f323f0429581ae80870bfc58e403b9efa2812018c191140900b60148a09002a0cd401586ed0e1615ac0888539113628149ec87190d3e28342fe86030bee283a015c029142241e400a4029805600f200ac00b002a00c47e5820f005a00a403a4031802a285a016c015179e005450b802d0302002c017c20f0332490a016caa5002b00f4005820f23b200543898335065100ae005820f23b100a619a81292bce378c9798ec6801b06640064025a12e009200ac00b002a01d2012c9e105de283a00ac7070dda2fa4af38141067601ac32181168027002c505400d86b23972005c00b0b52003483c8f7d00490036006907900150036005801300ea0fdcb3d830f09023c4c0068e1a8027026c9b1800a80230f6409f400d82525c32005c5a90062004c008800d005a00540058b8d18621e4c62a8c0f00563812005c00b0e0e005400580110052014c1148bbe8053002c0088015006e00a4016803101da004c00694a3012a19ec33893b70d9256b49ea85c10a1100560168031001a00440098303001627a45038a03141a284c297866508421c1c00a8f35005e174419b96091f1500be79a89e9060600ec1a28ed5086a3c6406c8707005d00ee6fe9447002a10dc06c8e0e80630044240402f867a0d144438ed5112610d4b47871c805b0f040098011001a00b403a802f112a211442f825d00622be407b8b868063210c41188451016122c21088dd010a2b8a017c52f0606280c6078b7d15de302401b8129044e00a443688451086217c41187d712b24a8a016c01107b1002e008800d00150066064803c802716a400c8013140500660098a07001a004c50686fb0f81004e0168011001a1becb0a80370b521c4c01e802f006202740768019002644e43ff94991a5e00ec68680b7054100c601b803d03062df4601893d1282302460686f7079e04a41138441108a210c42487c90f4e026406881b4805f16a45778011006e00f40c185a90df6003400c80170aca0f4c02180751a8a2be200cc0b50b820062009c0652581004600685b50b5203b4009802f002e4bb4024820b0412023406e8011004231443ec81010bfa0f4408582d709ba00c457c8aef12322bca018c42d0062304c6018bbb181a19fc3ca807e806302740188f7723c6123c6ad4031985e1e7c62940118b6a0124009802f002e023406e85a925da07dc076800d06460f2c0a8832126ea00442b084090a5601dc23c844b0872111c21680572eaa06cc018817f236207640ed861f0b4a04741cf82ed020e21144248377047619ec43487a70bd206dc57d809d181500c603d820100623a1a02bc1510ac20c8c00b83cb002211e403b820b0ce21b2c02b830c809316a40178017002603b400683112b360b1c4138199009219c4038958b214201a40b686970d86020431b83232ac9020600685a901da004c01780170622209c0cc802d009101c600685a901da004c01780170622209c0cc80490ce20b1cacd802d01dd012601e82c72b3607dcac680491d264a2c31d404998ce4aac57e8c0d10062f22021c199007a209c0d683c100865d6a017c5c1002600bc2e686a0805f170400985a92636199a009c5a9001a280c5068a07002615948e340138b52280c0068a0d140e108400b80130622566c0cc8359086e3a12009c0170b52281c0068a0d1406274c076820b011a27cc142802f14220da4009845120d60494154849905560d22017c017041616a4503800d141a280c50b80ed0ce200b41918a13005e47bc504900d0bea038c0244057a7861a5c36186c919d2029a024c20b03be4c142b0832107960044208843108ad004610583cd0022025a021d1750fda1102012c013142100660bc872e80270884501400d811e03b403893c50cea010c9f88013178e1c3402480190b5200345748bbb013a066401e939b024e2c7434b96b68027023c03880ed278a01242d4801315de2bec006814d0079004e07680710cea00640128012801b03b403893c5003219d402193f10b523f1c2da80dd27860c840408533001a11fa009c285011e01c400980ed278a012400c8fc7008619d49f883c10b521c042da8c0b06461a1413080dd27860204595805707ca037c600400d869e09ac00640818cea1a5c040830b0d91023e581867500864fc4038801901da110c0128bce80e3006402180710cea4fc4047809b8332209c748407180e2012400c80430cea4fc42d4830f01363c4c98e82ff0cd22c7204dc043061e19d49f885a91e264c740fc8bc880e301c4581408f8cea4fc47e385b501ba0d042fa831d023501c657e80430cea4fc457485a915de0064024852f1f8e010c33a93f1078216d424596bf108a2124857917502ce29ac06e867f257213ac086404995e619d402193f1177e00642d48c0323c619d4076804327e2012461a867f185d01265798bbf004b11948f182f90cf61b2200cca07008600641b48013009226f42d4867500e2009410580bd002e4dcc19085350a66)))) (q (q (ReplayFast.packedGroup 6 0xd5c4cf4019801a004c5d1803906ae0a9200ac0090c6656b407c827b0cf2054c39985f9008900360058013006e083c0304009a0f2002400d800d00263a4476586a1034200546af400980121c4c005801b037a02fc0068013005a0064017822329ee1deca64402f8026006c01b800d001219c4a478351022615cc44f86b9073500b6338801300364a4c01b401b801a004c01e91d9003500563fd8f4e801b0024005801505be004c0068015030e00240fb8595186900360068bcf002b002400a801d801a07dc389800b017e1c1c0288bbe803700b400440158016002438980152ce6004c0c3800b26a2083c0fb871300ae16541b68237005e0074833884d0b7616f42b584e71662006c60b402f8016083c9a8831f165d00b63898056802b004c0c3800b041e07dc0048713017e165411b836d165e5a9460a400d8026002c05040098012003483c8c6a801b004c01780150d260bf417a800d043e165c0bb80050ce21d6c6df8ba2802b00342cb802f00760a340048015005a011c2b28c61184a03546214047a516003201dc001043d0056006802f002a001470a90f7016500be0068597001600ea00ac013001a165c1eb81990016083c004810f08550026006800b0e9200242cb8015005e00ee0f9928a805f004c2cb83d70332002c10780b308064a2c05485cd174500b60059042802b0034004800b002a00b42d686952d4a016405d402d8b2e0f5c14684670026002c0f5806d178e2ef41538bc0802b003401d80098016312c3a4800d0012004c00a83c107922f2c016820f007a07ec0c1802f07c22b5403a402faabe047c75e402d801a004c004801507922f2c0a48b3b0d1a0f040178013001200541e483f1179500560058c4b002600340168ecb03f600f400a8bcb07ae052459d83f10d1a00be928817f12b6079a016c0130016083c00a80a11795005600981871f4e08dc62e8161167500360068063002500360069079005900360098037005e002c1078671002a011c5c694cf0306165c00692430782204caa083e91f2e2c6c02f96988013002400a8ae280130024024403b87c202ca004d3f3007641e40058aff15ee165c1e0828d0a8a19c40098afb0e2200245878aed0ace465c06a882d16123edc34a8d4d09261414897973908725a04af995d30a0e04ca004c53100262bcc5748009232e0f84416860480772bfc2338af48027281c00980490cf21bec3a3805b002a282413489e88027016c504806b1426012433c8071137a004c4f493f106ee00ec16e4071809201c424983ad06d21af405d4071940a01ae5099123207a22e44b48a170016282c7d8802880d30c3c057405b801601a41f08a0b0a8a01ac3ab8a0f0e22016c509856b0ba64f7c502405b802a27a41f0875b1422016c945406b801600544f4806907c23fec50b8703026227840b080890e1e14c45058545106222d445c882f02221814035404580160112034c069002a27a4038832300ee01ec4f983d7089e0ee203dc00b141601a403880770eb6285c14b8833072e002c50b870f141645ec5018a07213e3c8cb9b8fb7090e0d6450284390a0a1a546a69683225e5ce426f95f32ba6031409940778016282c81e82970eb6285a038c06900e2274c00a89e9050a0a044f9832313c20f5c7c340718016274c508866100d2282c0388297142e4f7c502848d0d021dda038d03d0016282c0348a07224608d4502870f27be285a034ca070016282c034870f076501ae005829a80d301a450b83f307fe0d62034c069142e14c42d08849215e00544f989e913a6001414283a107820ffc1fe846b033209441878e6680d30fcc50b406585d60c82030c02f1d95015e00580be80a755040cb81190e41012600585ac808f002c00a8b84808b3eec259403182e64d14a999258805f002c00a8e32805b00545c8402b831a223c45093a90da21b4c94485a0803300541eb8018802b004c00a800b189600bc5094015806200b47e383c100160cd40158037041e00f400a819906b2490c0058335006e00f45e1825f0632027c614403180560cd401b803d03061bec0168075025249fc29788431046585495b8dd3082e5504683402f866a00dc10791d9007900b6005802b0df600b48c1802f188a2bdc1d18c06805f00b40058335005600dc10786fb2c2a00bc0948af3079e3cd2017c335006e00f40fd8de6805b0cd437d961500160cd40158037041e00f4111800b066a00dc107802d033248dc8c58075025203a2016c00b066a00dc10786a08057002c2d6802b140a1bec19a9183018219e419a80110e5a0da2015c02f091a002c00a8a170d16282c422903d10be204445c9171141200ac507828d142213bc262843904220da2015c015142e1bec386907d1422165c000872b22a617f450692a313a5005619a8015005627cc18c802d08022784145830100622124857839d07c21d62018cf7d08b900be8918a06805b00ac00a8359005a1fac81e941f007500b601580150eb20f844f993ad13a500ae01583350df6005408a8037033200f417a86fb0eb2039c0e28e1f174500ae00a8013066a002c6258a13006e209c017803c805341e450840159f9e002c00a803d005228446248afd079e02e403a4029801600540098029189607f40e0402987ee00a40158f7d262100ae1fb8248805313bc00a803d00521ef403a84c9230a) (ReplayFast.packedGroup 6 0x4a2c02440338092003401a803e803f066400ec01d003e05b49a2959b058e065405280330026285c017804107c24b444f0868d00a901061ac8e908067007c9a2803300821fec05240419d22016c01e40339e7e1d6400e801f1d2200f4019804100b500ce021803c803f007c01e8e911c92073479f401f803e011401e401f803a1fec82980a5003a0b1c97e8e91003a1fec6af801f2146414c6cb8565003203b478980631c3639240848f1d04ca03942b28f6d1c3611b43c7805f0065010e4f983e7207d007e7b8801d02f60834078959b058e013c00583c51d2200f40229345003e003c03e4041a5a2018200ec019003a005a00fc171000a012ca4c401d803200f400e8067024a078c00f8041011200ba00fc03d003a07140258048803b00749a2808e803b006400b801d003e004401e804b0405007e00e8019011e005c025832b0aae003c02183bc803b023c04880110ff600f40079377003a21cc1b9837113d20ef4327865305c6223400f806f04624492048c03d0406006400b800519fd023e101803c8087194c32a8043052603d426d408da40e281a044cecb0d4248dc3d24085818600f2041c16d0169016e79f81cf1b71009e02d802680cb019401340698d4e01a2004c6a70011020683c802680ff1a9c065407b87c6009a01fc03f004d01e63538326800f001c01340218042009a001c6a7000501de07d802680eb1a9cbaa4073aee2009a038c331004d01b6195810480d70fa414c4027985e009c2da8018804f01ac0368c672f06009a035cc3d00d628445c581290286386a035c06d18ce01ac62480270a5e41941e0922718c6161c943964b044a17f490390bf2e661c34459929b0fb501b6508919b16725b1c5e4828b0eb20f840359077004d01ae01e806b26c6319a035ca11004e1bc40358c1f224640f445587d315f901ae508803d0e9200ec0138059075a2f244578b3880cb1dc4348824080731fec1e0806520a600e2032c08b1951018e365873301e5018607881dd101a033a02fd3d504ee0d0a02ecf3f1b720744724400b8b82083c5d6967307160b64005405b81fe03f4078876c80b30b6401d405787e21052014c029141101568048a06805300bc0148a172f06281a014c029233600bc4f99363137a00ac4f04001a5160e2c1918001051d014635382b68093003c023c01f1e6901167488e49039636e2021c2932441000e00184268077000c039403580064e72018c00307b900be0018a14805b000c5a740278006319200ece83268a078c3fd8873003a007c92887591e7e06f43d7401f80060b8200ecf211cea070c75a401b800616c200cc0030b5d005600182d280275b1c006400f80060f7a006c00300b9002e001803707b6066c79a4009857e000e024800d00060f5c00291828007002c00a8003041e0ffc0074003802a002c009800f07c20024a11975500063c4c00c86a51bfe0adc036801c8007000c00cc00b002a083c1fd800e800700340028003002a002c107800f03be4e141918cb90716469c86a800104d61cc42b0400f801e000c00c800900160054a119755041e003400d96ed04e2007c0fa91b104a60c8c827401f8006002c0098015041e03c49aa83b68037002c00a820f003e1fec07881d9042a05cc00d401f80160054107800f03ea0b5400a94cb001e000c00c800b26a2083c0068005003e0c8c2d6900d2be219e48c18497097a4d541a794872cee15f42b085ed2281007e00691b10006002c00a9351000a00b42ae872b0e4234d42b0914100be02443a294e8801f000c005800f0029006e05280128007002c00a942326a2083c00f8003003605b48908195006200ba00dc01f00364e6400640038006007e00a801b0032002c9a8820f001a077c0f0801f002a003400293850016005410781db005e52b4011802701460032017c00b002a004c10781eb00324d4400489791c56162c0ad4003802a006c005820f28464d4400680032731006e005801526a24d3c10782c303d500660058015229a006405f82c300160034002800902764d4477284b101fe4d5424986792846433c878914d04e24c142b082ad06c6134402a82328033005400580ff26aa508c9a890cf21e24534107800d064632e49cc837b04363f7c1fd878704a5005600c802f002a044ca33801a805f00bc00a8065001900be00c80150332031c006402d801a001400580010589006600a8019005a002c2bd402d802a0064a478223002500660058013017e15cc8848223001200b4631800b017e006400685730b5a12c43a28015000a51fc1ab93310bc257bc44f402d801602fc00c8009005a1d1400a819902fe00bc01a8113053a4d140f786a307c20c9c56a8168806b002c00980bf0ae64424111402f8016002400980bf0ae644242c69331044500b600a93630331006600680050016143a00ac019002a00b40068009002621cc1ae885a805b002400c8633001a0c240b540158032005402b80092b12002c319847300374a2c0064015801200640058013003600540418078802b006c00c8013002a2e8a00dc00d06a2002400c9589001624143a28573213a560c255826d006a5b6200ccf130032002400982011d210066748802d0026209c00d8018805b004c0c3804315d1006e3fd86348033006406b80128033004c01c8ae90032004c00d81a11abd006e00680131746)) (q (ReplayFast.packedGroup 4 0x6c013806504a6001c01e89a7059200b442a8b508027002cb638007001201241f782ef00260b1c03a807f01da258a009c03d002e000c0614009800e00f40288009100a01e2008c0070039002e00f8007800e00649b185b500b200c2003c0370022469c009800b000e008405f4007800e004c01b832300220d849a8804d001a01ec80040218d6615ca005c00b000f001c006400b806e0c8c008836100163cd401f801480274d8c2da80590019004600c85b526c600ec2e683cb26ea005a003c03720b2567c16c96c702fe01a418980788007012ca3b4001805e00640098011000600a40008007004a22cc81890151412280c2988073090e169c0bf801c800f004400089e10042001c5048013007a000c03588b3206245ec50140218006004c01e83e913a619ac1b38a128027004c3a0800327da0044504401380222824001801100521b941e0805711c5004600c80030002008450987070119000e0008081142d000601780011412000c4878a068007000402280288003003416c8001002600642c380030d46024c00e80530b86008c66a4003ad8e000a000c02b05b2004c000801080572784017803d008600ac4f94043808a00f44f083e9008600ba022d6c7142d004e0098a17005e284c38386e71245010e0438a06804b00f494d80248083) (q (ReplayFast.packedGroup 3 0x11a001c00b000654ac00640038016001c001820f1e6a012400a95a3001200fa005c005000e000c107803d003a00d44a787fb04450016002800f06a200c400383570156000c107803d003a00d40614005800e4d14001820f007a3cd401c91a28007001c002800319ca0102002c0070006004404992c706420122001c007003a002c00183ab000a532ca998484800b000c00980328007002c1958007000a005c00c80030232003c15c4019800e0214002c00b2d8e03b40098007205600f4163959b000a017404596b921465d9403686a306fa09fc03b4005800e0b1caa0832b010644840b682d7000a0834ac580712826) (ReplayFast.packedGroup 0 0x200140058003234e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33425 : (runProg 6 (evenMask 217) (s33425,get4 s33425 0) p33425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h45 h46 h47 h64 h78 h86 h91 h96 h106 h109 h111 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u49 := (R (R (R (R Z6705 u47 47) u64 64) u111 111) u128 128)
  have u113 := (R (R (R (R Z6706 u47 47) u64 64) u111 111) u128 128)
  have u125 := (R (R (R (R Z6708 u47 47) u64 64) u111 111) u128 128)
  have u110 := (R (R (R (R (R Z7850 u46 46) u47 47) u64 64) u111 111) u128 128)
  have good : Claims4 f s33425 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z779 u32 32),(R Z4825 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1599,(R (R Z5587 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2668,Z7131,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z192 1),Z3829,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u53 Z1027 53),Z4948,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),(R Z5713 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2809 53),(R (R Z7367 u47 47) u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4138 u32 32) u86 86) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1189,(R (R (R Z5125 u32 32) u86 86) u96 96),Z1189,Z1189⟩,⟨Z2056,Z6734,Z2056,Z2056⟩,⟨(R u121 Z2977 121),(R (R Z7649 u47 47) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z602,Z4538,Z602,Z602⟩,⟨Z1394,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1394,Z1394⟩,⟨Z2267,Z6927,Z2267,Z2267⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z4845 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R (R Z5605 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2701,Z7178,Z2701,Z2701⟩⟩,⟨⟨Z250,Z3873,Z250,Z250⟩,⟨Z1082,(R (R Z4988 u32 32) u96 96),Z1082,Z1082⟩,⟨Z1937,Z5750,Z1937,Z1937⟩,⟨(R u117 Z2847 117),Z7426,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4290,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1256 u27 27),Z5226,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2078,Z6774,Z2078,Z2078⟩,⟨(R Z3078 u64 64),(R (R Z7738 u47 47) u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z654,Z4700,Z654,Z654⟩,⟨(R Z1471 u61 61),(R Z5378 u106 106),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R Z6981 u64 64) u128 128),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,Z3451⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3735,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z940,(R (R Z4867 u78 78) u106 106),Z940,Z940⟩,⟨Z1787,(R (R Z5623 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u53 Z2725 53),(R (R Z7275 u47 47) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z311,(R Z3986 u78 78),Z311,Z311⟩,⟨Z1135,(R Z5019 u106 106),Z1135,Z1135⟩,⟨Z1978,(R Z5782 u106 106),Z1978,Z1978⟩,⟨Z2904,(R (R Z7467 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4423 u32 32) u96 96),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1300,Z5255,Z1300,Z1300⟩,⟨(R Z2159 u46 46),Z6822,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7797,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z707,(R Z4740 u78 78),Z707,Z707⟩,⟨Z1500,(R (R Z5512 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u110 Z2493 110),Z7048,(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3782,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z984 4),(R Z4899 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),(R (R Z5646 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2757 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4048 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1167,(R Z5072 u86 86),Z1167,Z1167⟩,⟨(R Z2027 u111 111),Z5849,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2944 121),(R (R (R (R Z7565 u47 47) u64 64) u111 111) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4445 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1337,Z5284,Z1337,Z1337⟩,⟨(R (R Z2240 u111 111) u123 123),(R (R Z6883 u64 64) u128 128),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3321,(R (R Z7826 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z739,(R (R (R Z4771 u32 32) u78 78) u96 96),Z739,Z739⟩,⟨Z1553,Z5540,Z1553,Z1553⟩,⟨(R Z2611 u113 113),Z7077,(R Z2611 u113 113),(R Z2611 u113 113)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3674,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z791,(R (R (R Z4829 u32 32) u78 78) u96 96),Z791,Z791⟩,⟨(R u65 Z1689 65),(R (R Z5592 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,(R (R Z7136 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z208 65),Z3837,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1036 53),(R Z4969 u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1874 53),Z5720,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2819 53),(R (R Z7376 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4202 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1215,(R Z5147 u86 86),Z1215,Z1215⟩,⟨Z2061,Z6742,Z2061,Z2061⟩,⟨(R u57 Z3001 57),(R (R Z7666 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u45 Z612 45),Z4549,(R u45 Z612 45),(R u45 Z612 45)⟩,⟨(R u91 Z1423 91),(R (R Z5347 u32 32) u96 96),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2275,Z6936,Z2275,Z2275⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z885,(R (R Z4849 u78 78) u106 106),Z885,Z885⟩,⟨Z1739,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1739,Z1739⟩,⟨Z2706,Z7192,Z2706,Z2706⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3877,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1093,(R Z4992 u106 106),Z1093,Z1093⟩,⟨(R Z1950 u46 46),(R Z5757 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2865,Z7434,Z2865,Z2865⟩⟩,⟨⟨Z459,Z4309,Z459,Z459⟩,⟨(R u121 Z1271 121),Z5234,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2082,Z6783,Z2082,Z2082⟩,⟨Z3098,(R (R Z7751 u47 47) u111 111),Z3098,Z3098⟩⟩,⟨⟨Z660,Z4708,Z660,Z660⟩,⟨Z1475,Z5389,Z1475,Z1475⟩,⟨(R u110 Z2388 110),(R (R Z7008 u64 64) u128 128),(R u110 Z2388 110),(R u110 Z2388 110)⟩,Z3465⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3741,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z952 91),(R Z4873 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1797,(R (R Z5634 u32 32) u96 96),Z1797,Z1797⟩,⟨(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R (R (R Z7291 u47 47) u64 64) u111 111) u128 128),(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩⟩,⟨⟨Z322,(R (R (R Z3999 u32 32) u78 78) u96 96),Z322,Z322⟩,⟨Z1146,Z5028,Z1146,Z1146⟩,⟨(R Z2001 u47 47),(R Z5787 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2909 u128 128),(R (R Z7482 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4427 u32 32) u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1313,Z5263,Z1313,Z1313⟩,⟨Z2198,(R (R Z6838 u64 64) u128 128),Z2198,Z2198⟩,⟨Z3211,Z7803,Z3211,Z3211⟩⟩,⟨⟨Z713,(R Z4746 u78 78),Z713,Z713⟩,⟨Z1508,(R (R Z5517 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2560,Z7056,Z2560,Z2560⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3789,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z990 4),(R Z4903 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),(R (R Z5650 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2761 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4070 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1174,(R (R (R Z5102 u32 32) u86 86) u96 96),Z1174,Z1174⟩,⟨Z2032,Z5865,Z2032,Z2032⟩,⟨(R u57 Z2948 57),(R (R Z7577 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4451 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1368 91),Z5305,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2245,(R (R Z6900 u64 64) u128 128),Z2245,Z2245⟩,⟨Z3333,Z7835,Z3333,Z3333⟩⟩,⟨⟨Z748,(R (R (R Z4786 u32 32) u78 78) u96 96),Z748,Z748⟩,⟨Z1573,(R Z5549 u106 106),Z1573,Z1573⟩,⟨(R Z2636 u49 49),Z7083,(R Z2636 u49 49),(R Z2636 u49 49)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3684,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R (R Z4834 u32 32) u78 78) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u65 Z1700 65),(R (R Z5596 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2691,(R (R Z7155 u47 47) u111 111),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z218 65),Z3858,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1062 117),(R (R Z4979 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5724,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u117 Z2833 117),(R (R (R (R Z7396 u47 47) u64 64) u111 111) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4240,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5164 u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2066,Z6749,Z2066,Z2066⟩,⟨(R u57 Z3013 57),(R (R Z7677 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z637,(R Z4578 u106 106),Z637,Z637⟩,⟨Z1435,(R (R Z5351 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2287,(R (R Z6943 u47 47) u111 111),Z2287,Z2287⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3721,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z911 u86 86),(R Z4857 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1761,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1761,Z1761⟩,⟨Z2713,(R (R Z7201 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨Z281,Z3881,Z281,Z281⟩,⟨Z1099,Z5006,Z1099,Z1099⟩,⟨(R u110 Z1961 110),(R Z5768 u106 106),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2878,Z7447,Z2878,Z2878⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4372 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1279 121),(R (R Z5238 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z6792 u64 64) u128 128),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R Z3102 u123 123),(R (R Z7760 u47 47) u111 111),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z669,Z4726,Z669,Z669⟩,⟨Z1481,Z5411,Z1481,Z1481⟩,⟨(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),(R (R Z7021 u64 64) u128 128),(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3760,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u91 Z961 91),(R Z4890 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1805,(R (R Z5638 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u117 Z2744 117),Z7297,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z329,(R (R Z4012 u78 78) u106 106),Z329,Z329⟩,⟨Z1157,Z5046,Z1157,Z1157⟩,⟨Z2009,Z5809,Z2009,Z2009⟩,⟨(R u57 Z2917 57),(R (R Z7509 u47 47) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z538 91),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1326,Z5267,Z1326,Z1326⟩,⟨(R Z2215 u47 47),(R (R Z6845 u47 47) u111 111),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7810,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z722,(R Z4750 u78 78),Z722,Z722⟩,⟨Z1518,Z5521,Z1518,Z1518⟩,⟨(R Z2585 u49 49),Z7063,(R Z2585 u49 49),(R Z2585 u49 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3803,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1006 68),(R Z4917 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z5659,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2781 117),Z7353,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4084 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1178,(R (R (R Z5116 u32 32) u86 86) u96 96),Z1178,Z1178⟩,⟨Z2040,Z6713,Z2040,Z2040⟩,⟨(R u57 Z2952 57),(R (R Z7604 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4457 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1373 91),Z5310,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2256,Z6907,Z2256,Z2256⟩,⟨Z3352,(R (R (R (R Z7847 u47 47) u64 64) u111 111) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R Z755 u111 111),(R Z4798 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u91 Z1591 91),Z5556,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2649,Z7097,Z2649,Z2649⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z819 1),(R Z4838 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1717,(R (R Z5601 u32 32) u96 96),Z1717,Z1717⟩,⟨Z2696,(R (R Z7166 u64 64) u128 128),Z2696,Z2696⟩⟩,⟨⟨Z242,Z3862,Z242,Z242⟩,⟨(R u117 Z1069 117),(R (R Z4984 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z5746,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2843 117),Z7412,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4262 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z5191 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2072,Z6767,Z2072,Z2072⟩,⟨(R Z3073 u64 64),(R (R Z7711 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4678,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1450,Z5364,Z1450,Z1450⟩,⟨(R Z2292 u106 106),(R (R Z6968 u47 47) u111 111),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3727,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z916 u86 86),(R (R Z4863 u78 78) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1765,(R (R Z5619 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2717,(R (R Z7254 u47 47) u111 111),Z2717,Z2717⟩⟩,⟨⟨Z303,Z3885,Z303,Z303⟩,⟨Z1129,Z5011,Z1129,Z1129⟩,⟨(R u110 Z1968 110),(R Z5776 u106 106),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2891,(R (R Z7452 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z493,Z4398,Z493,Z493⟩,⟨Z1290,(R (R Z5243 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2138,Z6808,Z2138,Z2138⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7779 u47 47) u111 111),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4734 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1496 u125 125),Z5417,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R (R Z7035 u47 47) u64 64) u111 111) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3775,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z976 4),(R Z4895 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,(R (R Z5642 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2753,(R (R Z7304 u47 47) u111 111),Z2753,Z2753⟩⟩,⟨⟨Z334,(R Z4032 u78 78),Z334,Z334⟩,⟨Z1162,Z5054,Z1162,Z1162⟩,⟨Z2022,Z5813,Z2022,Z2022⟩,⟨(R u57 Z2928 57),(R (R Z7528 u47 47) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4441 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1332,(R Z5276 u106 106),Z1332,Z1332⟩,⟨Z2230,(R (R Z6868 u64 64) u128 128),Z2230,Z2230⟩,⟨(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R (R Z7820 u47 47) u111 111),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z733,(R (R Z4759 u78 78) u86 86),Z733,Z733⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5532 u106 106),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R Z2607 u113 113),Z7070,(R Z2607 u113 113),(R Z2607 u113 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3823,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1013 68),Z4933,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),Z5704,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2787 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4104,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1182,(R (R (R Z5121 u32 32) u86 86) u96 96),Z1182,Z1182⟩,⟨Z2050,(R (R Z6728 u47 47) u111 111),Z2050,Z2050⟩,⟨(R u57 Z2956 57),(R (R (R (R Z7631 u47 47) u64 64) u111 111) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4463 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5336,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2263,(R (R Z6916 u64 64) u128 128),Z2263,Z2263⟩,Z3359⟩,⟨⟨Z759,(R (R Z4816 u78 78) u106 106),Z759,Z759⟩,⟨Z1595,Z5582,Z1595,Z1595⟩,⟨(R (R Z2663 u113 113) u123 123),(R (R Z7117 u64 64) u128 128),(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,Z3625⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z780,(R (R (R Z4826 u32 32) u78 78) u96 96),Z780,Z780⟩,⟨(R Z1603 u96 96),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2671,Z7132,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z202 65),Z3830,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1030 53),Z4949,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1863 68),(R Z5714 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2810 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z384,(R (R (R Z4140 u32 32) u86 86) u96 96),Z384,Z384⟩,⟨Z1195,(R (R (R Z5126 u32 32) u86 86) u96 96),Z1195,Z1195⟩,⟨Z2058,Z6736,Z2058,Z2058⟩,⟨(R u121 Z2979 121),(R (R Z7651 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u45 Z603 45),Z4540,(R u45 Z603 45),(R u45 Z603 45)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5343 u32 32) u96 96),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2268,(R (R Z6929 u47 47) u111 111),Z2268,Z2268⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z859 u113 113),(R Z4846 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1734,(R (R Z5606 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2703,Z7179,Z2703,Z2703⟩⟩,⟨⟨Z251,Z3874,Z251,Z251⟩,⟨Z1087,(R (R Z4989 u32 32) u96 96),Z1087,Z1087⟩,⟨(R Z1945 u46 46),Z5751,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2848 117),Z7427,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z436,Z4294,Z436,Z436⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5231,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2079,(R (R Z6776 u47 47) u111 111),Z2079,Z2079⟩,⟨Z3092,Z7739,Z3092,Z3092⟩⟩,⟨⟨Z655,Z4704,Z655,Z655⟩,⟨(R Z1472 u61 61),(R Z5379 u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R Z6998 u47 47) u111 111),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,Z3454⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3737,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z941 u27 27),(R Z4870 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1788,(R (R Z5624 u32 32) u96 96),Z1788,Z1788⟩,⟨(R u53 Z2728 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z315,(R Z3988 u78 78),Z315,Z315⟩,⟨Z1137,(R Z5020 u106 106),Z1137,Z1137⟩,⟨Z1984,(R Z5783 u106 106),Z1984,Z1984⟩,⟨(R Z2906 u128 128),(R (R Z7473 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z523,(R (R Z4424 u32 32) u96 96),Z523,Z523⟩,⟨Z1302,Z5257,Z1302,Z1302⟩,⟨(R Z2161 u46 46),Z6823,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u110 Z3203 110),(R (R Z7800 u47 47) u111 111),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z708,(R (R Z4741 u78 78) u106 106),Z708,Z708⟩,⟨Z1505,(R (R Z5514 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u110 Z2495 110),(R (R Z7050 u47 47) u111 111),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3784,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z986 4),(R Z4900 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),(R (R Z5647 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2758 53),Z7333,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4058,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1169,(R (R (R Z5075 u32 32) u86 86) u96 96),Z1169,Z1169⟩,⟨(R Z2028 u111 111),Z5856,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125),(R (R Z7566 u64 64) u128 128),(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125),(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4446 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1338,Z5294,Z1338,Z1338⟩,⟨(R (R Z2241 u111 111) u123 123),Z6889,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3323,(R (R (R (R Z7831 u47 47) u64 64) u111 111) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z742,(R Z4780 u78 78),Z742,Z742⟩,⟨Z1567,Z5541,Z1567,Z1567⟩,⟨Z2623,(R (R Z7079 u47 47) u111 111),Z2623,Z2623⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z793,(R (R (R Z4831 u32 32) u78 78) u96 96),Z793,Z793⟩,⟨(R u65 Z1692 65),(R (R Z5593 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2679,(R (R Z7142 u47 47) u111 111),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z212 65),Z3839,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1038 53),Z4975,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5721,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u53 Z2820 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4203 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1218,(R (R Z5153 u86 86) u106 106),Z1218,Z1218⟩,⟨Z2062,Z6743,Z2062,Z2062⟩,⟨(R u57 Z3002 57),(R (R Z7670 u47 47) u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u45 Z614 45),Z4550,(R u45 Z614 45),(R u45 Z614 45)⟩,⟨(R u91 Z1424 91),(R (R Z5348 u32 32) u96 96),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2276,Z6937,Z2276,Z2276⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,(R Z4850 u78 78),Z894,Z894⟩,⟨Z1744,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1744,Z1744⟩,⟨Z2707,Z7193,Z2707,Z2707⟩⟩,⟨⟨(R Z276 u78 78),Z3878,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1095,Z4995,Z1095,Z1095⟩,⟨(R u110 Z1952 110),(R Z5758 u106 106),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2869,(R (R Z7443 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z461,Z4311,Z461,Z461⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5235 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2083,Z6787,Z2083,Z2083⟩,⟨(R (R Z3099 u123 123) u128 128),(R (R Z7753 u64 64) u128 128),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨Z663,Z4718,Z663,Z663⟩,⟨Z1476,Z5404,Z1476,Z1476⟩,⟨(R u110 (R (R Z2395 u106 106) u109 109) 110),(R (R Z7013 u47 47) u111 111),(R u110 (R (R Z2395 u106 106) u109 109) 110),(R u110 (R (R Z2395 u106 106) u109 109) 110)⟩,Z3467⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z954 91),(R Z4874 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1799,(R (R Z5635 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u117 Z2737 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z323,(R (R (R Z4000 u32 32) u78 78) u96 96),Z323,Z323⟩,⟨Z1151,Z5042,Z1151,Z1151⟩,⟨(R Z2003 u47 47),(R Z5788 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2910 u128 128),(R (R (R (R Z7487 u47 47) u64 64) u111 111) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4428 u32 32) u96 96),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1314,Z5264,Z1314,Z1314⟩,⟨(R Z2210 u47 47),Z6839,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7805 u47 47) u111 111),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z716,(R Z4747 u78 78),Z716,Z716⟩,⟨Z1509,(R (R Z5518 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2576,Z7057,Z2576,Z2576⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3791,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z999 68),(R (R (R Z4908 u32 32) u86 86) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),(R (R Z5651 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2762 53),Z7343,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4071 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1175,(R Z5111 u86 86),Z1175,Z1175⟩,⟨Z2033,Z5866,Z2033,Z2033⟩,⟨(R u57 Z2949 57),Z7586,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4453 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1369 91),Z5306,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2248,Z6901,Z2248,Z2248⟩,⟨Z3337,(R (R Z7836 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z752,(R (R Z4789 u78 78) u106 106),Z752,Z752⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5550 u106 106),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R Z2639 u49 49),Z7087,(R Z2639 u49 49),(R Z2639 u49 49)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z809 u96 96),(R (R (R Z4835 u32 32) u78 78) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1703 65),(R (R Z5597 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2692,(R (R Z7157 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z219 65),Z3859,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1064 117),(R (R Z4980 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),Z5733,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2834 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4243,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1233 u96 96),(R Z5177 u86 86),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2067,(R (R Z6761 u47 47) u111 111),Z2067,Z2067⟩,⟨Z3052,(R (R (R (R Z7686 u47 47) u64 64) u111 111) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z639,Z4598,Z639,Z639⟩,⟨Z1436,Z5359,Z1436,Z1436⟩,⟨(R Z2289 u106 106),(R (R Z6945 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3722,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z913 u86 86),(R Z4858 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1762 u106 106),(R (R (R Z5615 u32 32) u96 96) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2714,Z7216,Z2714,Z2714⟩⟩,⟨⟨Z291,Z3882,Z291,Z291⟩,⟨Z1100,Z5007,Z1100,Z1100⟩,⟨(R u110 Z1964 110),(R Z5770 u106 106),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R Z2880 u64 64),Z7448,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4374,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1280 121),(R (R Z5240 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z6795,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z7762 u64 64) u128 128),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R Z674 u46 46),Z4729,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1485,Z5413,Z1485,Z1485⟩,⟨(R u110 (R (R Z2400 u78 78) u106 106) 110),(R (R Z7026 u64 64) u128 128),(R u110 (R (R Z2400 u78 78) u106 106) 110),(R u110 (R (R Z2400 u78 78) u106 106) 110)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3761,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z966,(R Z4891 u78 78),Z966,Z966⟩,⟨Z1808,(R (R Z5639 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u117 Z2745 117),Z7298,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z330,(R Z4016 u78 78),Z330,Z330⟩,⟨Z1158,Z5047,Z1158,Z1158⟩,⟨Z2010,Z5810,Z2010,Z2010⟩,⟨(R u57 Z2918 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z541,(R (R (R Z4432 u32 32) u96 96) u106 106),Z541,Z541⟩,⟨Z1327,(R Z5270 u106 106),Z1327,Z1327⟩,⟨Z2217,(R (R Z6847 u64 64) u128 128),Z2217,Z2217⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7811 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R Z728 u47 47),(R (R (R (R Z4755 u32 32) u78 78) u86 86) u96 96),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1519,(R Z5522 u106 106),Z1519,Z1519⟩,⟨Z2599,(R (R Z7065 u47 47) u111 111),Z2599,Z2599⟩,Z3560⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3806,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1008 68),(R Z4920 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),(R Z5671 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2782 117),Z7356,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4088,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1179,(R (R (R (R Z5117 u32 32) u86 86) u96 96) u106 106),Z1179,Z1179⟩,⟨Z2042,Z6716,Z2042,Z2042⟩,⟨(R u57 Z2953 57),(R (R Z7615 u47 47) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4458 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1379 91),Z5312,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2258,Z6908,Z2258,Z2258⟩,⟨Z3353,(R (R (R (R Z7852 u47 47) u64 64) u111 111) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R Z756 u111 111),(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u91 Z1592 91),Z5557,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2658,(R (R Z7106 u64 64) u128 128),Z2658,Z2658⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R Z4839 u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1720,(R (R Z5602 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2697,(R (R (R (R Z7171 u47 47) u64 64) u111 111) u128 128),Z2697,Z2697⟩⟩,⟨⟨Z243,Z3863,Z243,Z243⟩,⟨(R Z1070 u86 86),(R (R Z4985 u32 32) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1913 117),Z5747,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2844 117),Z7413,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4266,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R (R Z5195 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2073,Z6769,Z2073,Z2073⟩,⟨(R Z3074 u64 64),(R (R Z7722 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4682,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1458,Z5369,Z1458,Z1458⟩,⟨Z2293,(R (R Z6970 u64 64) u128 128),Z2293,Z2293⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3729,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z917,(R (R Z4864 u78 78) u106 106),Z917,Z917⟩,⟨Z1771,(R (R Z5620 u32 32) u96 96),Z1771,Z1771⟩,⟨Z2718,(R (R Z7256 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨Z304,Z3886,Z304,Z304⟩,⟨Z1130,(R Z5012 u106 106),Z1130,Z1130⟩,⟨(R u110 Z1970 110),(R Z5778 u106 106),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2892,Z7456,Z2892,Z2892⟩⟩,⟨⟨(R Z514 u27 27),Z4406,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1291,(R (R Z5244 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2150,(R (R Z6817 u64 64) u128 128),Z2150,Z2150⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7784 u47 47) u111 111),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4737 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1497 u125 125),(R (R Z5509 u32 32) u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7036 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3776,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z978 4),(R Z4896 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,(R (R Z5643 u32 32) u96 96),Z1816,Z1816⟩,⟨(R u53 Z2754 53),Z7305,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4038 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1163,Z5056,Z1163,Z1163⟩,⟨(R Z2024 u111 111),Z5814,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R u57 (R Z2929 u49 49) 57) u61 61),(R (R Z7530 u64 64) u128 128),(R (R u57 (R Z2929 u49 49) 57) u61 61),(R (R u57 (R Z2929 u49 49) 57) u61 61)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4442 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1333,Z5281,Z1333,Z1333⟩,⟨(R (R Z2236 u111 111) u123 123),(R (R Z6873 u64 64) u128 128),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7821,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z734,(R (R Z4763 u78 78) u86 86),Z734,Z734⟩,⟨(R (R Z1549 u78 78) u96 96),Z5533,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2608 u113 113),Z7071,(R Z2608 u113 113),(R Z2608 u113 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3826,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1015 68),(R (R Z4939 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),Z5707,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2806,Z7362,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z373 68),Z4116,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1183,(R (R (R Z5122 u32 32) u86 86) u96 96),Z1183,Z1183⟩,⟨Z2052,(R (R Z6730 u64 64) u128 128),Z2052,Z2052⟩,⟨(R u121 Z2973 121),Z7641,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4464 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5339,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2264,Z6917,Z2264,Z2264⟩,Z3373⟩,⟨⟨Z762,(R Z4817 u78 78),Z762,Z762⟩,⟨(R u91 Z1596 91),Z5583,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7118,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z783 u32 32),(R (R (R Z4827 u32 32) u78 78) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u1 Z1663 1),(R (R Z5589 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2673,(R (R Z7134 u47 47) u111 111),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z206 65),Z3833,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1032 53),Z4951,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),(R Z5715 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),(R (R Z7374 u47 47) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z387,(R Z4166 u86 86),Z387,Z387⟩,⟨Z1198,(R (R Z5128 u86 86) u106 106),Z1198,Z1198⟩,⟨Z2059,Z6738,Z2059,Z2059⟩,⟨(R u121 Z2981 121),(R (R Z7657 u47 47) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u45 Z606 45),Z4542,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5345 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2273,(R (R Z6931 u64 64) u128 128),Z2273,Z2273⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R Z4847 u78 78),Z864,Z864⟩,⟨Z1735,(R (R Z5607 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2704,(R (R Z7187 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨Z254,Z3875,Z254,Z254⟩,⟨Z1088,(R (R Z4990 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z1948 u46 46),Z5752,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2857,Z7428,Z2857,Z2857⟩⟩,⟨⟨Z440,Z4302,Z440,Z440⟩,⟨(R u121 Z1268 121),Z5232,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2080,(R (R Z6778 u64 64) u128 128),Z2080,Z2080⟩,⟨Z3093,Z7746,Z3093,Z3093⟩⟩,⟨⟨Z657,Z4706,Z657,Z657⟩,⟨(R Z1473 u61 61),(R Z5381 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z7004,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3738,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z948 91),(R Z4871 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1789,(R (R Z5632 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u53 Z2729 53),(R (R Z7280 u47 47) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z316,(R (R (R Z3997 u32 32) u78 78) u96 96),Z316,Z316⟩,⟨Z1138,Z5025,Z1138,Z1138⟩,⟨(R Z1998 u47 47),(R Z5785 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2907 u128 128),(R (R Z7478 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4425 u32 32) u96 96),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1305,(R Z5258 u106 106),Z1305,Z1305⟩,⟨Z2189,(R (R Z6826 u47 47) u111 111),Z2189,Z2189⟩,⟨(R u110 Z3204 110),Z7801,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z710,(R Z4742 u78 78),Z710,Z710⟩,⟨Z1506,(R (R Z5515 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2498,(R (R Z7052 u64 64) u128 128),Z2498,Z2498⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3786,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z987 4),(R Z4901 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),(R (R Z5648 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2759 53),Z7338,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4060,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1172,(R Z5084 u86 86),Z1172,Z1172⟩,⟨(R Z2029 u111 111),Z5858,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2946,Z7567,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4449 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1339,Z5300,Z1339,Z1339⟩,⟨Z2242,Z6891,Z2242,Z2242⟩,⟨Z3325,(R (R Z7832 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z743,(R Z4781 u78 78),Z743,Z743⟩,⟨Z1568,(R Z5542 u106 106),Z1568,Z1568⟩,⟨(R Z2634 u49 49),Z7080,(R Z2634 u49 49),(R Z2634 u49 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4832 u32 32) u78 78) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1694 65),(R (R Z5594 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,(R (R Z7144 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z213 65),Z3840,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u53 Z1041 53),Z4977,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5722,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u53 Z2821 53),(R (R Z7389 u47 47) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4204 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5155 u86 86) u106 106),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2064,(R (R Z6745 u47 47) u111 111),Z2064,Z2064⟩,⟨(R u57 Z3010 57),(R (R Z7672 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u45 Z615 45),Z4551,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u91 Z1429 91),(R (R Z5349 u32 32) u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2278,Z6940,Z2278,Z2278⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,(R Z4855 u78 78),Z899,Z899⟩,⟨Z1750,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1750,Z1750⟩,⟨Z2709,Z7197,Z2709,Z2709⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3879,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1097,(R Z5002 u106 106),Z1097,Z1097⟩,⟨(R u110 Z1955 110),(R Z5759 u106 106),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2871,Z7444,Z2871,Z2871⟩⟩,⟨⟨Z462,(R (R Z4369 u32 32) u96 96),Z462,Z462⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5236 u32 32) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2086 57),Z6788,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z7756 u47 47) u111 111),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z664,Z4719,Z664,Z664⟩,⟨Z1478,Z5405,Z1478,Z1478⟩,⟨(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110),(R (R Z7015 u64 64) u128 128),(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3758,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z956,(R Z4875 u78 78),Z956,Z956⟩,⟨Z1802,(R (R Z5636 u32 32) u96 96),Z1802,Z1802⟩,⟨(R u117 Z2740 117),Z7295,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z327,(R Z4008 u78 78),Z327,Z327⟩,⟨Z1153,Z5043,Z1153,Z1153⟩,⟨Z2004,Z5797,Z2004,Z2004⟩,⟨(R Z2911 u128 128),(R (R Z7488 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z532,(R (R (R Z4429 u32 32) u96 96) u106 106),Z532,Z532⟩,⟨Z1319,Z5265,Z1319,Z1319⟩,⟨(R Z2212 u47 47),Z6840,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7806,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z717,(R Z4748 u78 78),Z717,Z717⟩,⟨Z1510,(R (R Z5519 u32 32) u96 96),Z1510,Z1510⟩,⟨(R Z2581 u49 49),Z7058,(R Z2581 u49 49),(R Z2581 u49 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3799,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1002 68),(R Z4910 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),(R (R Z5652 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2763 53),(R (R Z7350 u47 47) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4072 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1176,(R Z5114 u86 86),Z1176,Z1176⟩,⟨Z2036,Z5868,Z2036,Z2036⟩,⟨(R u57 Z2950 57),(R (R Z7594 u47 47) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4454 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1370 91),Z5308,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2252,Z6902,Z2252,Z2252⟩,⟨Z3341,(R (R (R (R Z7841 u47 47) u64 64) u111 111) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R Z753 u111 111),(R Z4793 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1579 u27 27),Z5553,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2645,(R (R Z7094 u64 64) u128 128),Z2645,Z2645⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4836 u32 32) u78 78) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1706 u113 113),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2693,(R (R Z7160 u47 47) u111 111),Z2693,Z2693⟩⟩,⟨⟨Z225,Z3860,Z225,Z225⟩,⟨(R u117 Z1065 117),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),Z5744,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2835 117),(R (R Z7408 u47 47) u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4248,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5183 u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2070,(R (R Z6763 u64 64) u128 128),Z2070,Z2070⟩,⟨Z3062,(R (R Z7687 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R Z646 u78 78),Z4616,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1446 u96 96),Z5362,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2290 u106 106),Z6964,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3725,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z914,(R (R Z4859 u78 78) u106 106),Z914,Z914⟩,⟨(R Z1763 u106 106),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2715,(R (R Z7237 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨Z301,Z3883,Z301,Z301⟩,⟨Z1101,Z5008,Z1101,Z1101⟩,⟨(R u110 Z1965 110),(R Z5773 u106 106),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R Z2881 u64 64),(R (R Z7450 u47 47) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4378,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1288,(R (R Z5241 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R (R Z6803 u47 47) u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3158,(R (R (R (R Z7767 u47 47) u64 64) u111 111) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z675 u46 46),Z4731,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1487,Z5414,Z1487,Z1487⟩,⟨Z2454,(R (R Z7028 u47 47) u111 111),Z2454,Z2454⟩,Z3475⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3762,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z970,(R Z4893 u78 78),Z970,Z970⟩,⟨Z1813,(R (R Z5640 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u117 Z2751 117),Z7301,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z332,(R Z4026 u78 78),Z332,Z332⟩,⟨Z1160,Z5048,Z1160,Z1160⟩,⟨Z2013,Z5811,Z2013,Z2013⟩,⟨(R u57 Z2921 57),(R (R Z7521 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z546,(R (R Z4434 u32 32) u96 96),Z546,Z546⟩,⟨Z1330,(R Z5273 u106 106),Z1330,Z1330⟩,⟨Z2219,(R (R Z6853 u47 47) u111 111),Z2219,Z2219⟩,⟨(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R (R (R (R Z7816 u47 47) u64 64) u111 111) u128 128),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4757 u78 78) u86 86),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1520,Z5523,Z1520,Z1520⟩,⟨Z2601,Z7066,Z2601,Z2601⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3808,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1010 68),(R (R Z4924 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),Z5701,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2784 117),(R (R Z7359 u47 47) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4098,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1180,(R (R (R Z5118 u32 32) u86 86) u96 96),Z1180,Z1180⟩,⟨Z2044,Z6719,Z2044,Z2044⟩,⟨(R u57 Z2954 57),(R (R Z7620 u47 47) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4461 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1384 91),(R (R Z5327 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2259,Z6910,Z2259,Z2259⟩,Z3355⟩,⟨⟨(R Z757 u111 111),(R Z4814 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1593,Z5558,Z1593,Z1593⟩,⟨(R (R Z2660 u113 113) u123 123),Z7108,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z4840 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,(R (R Z5603 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2699,(R (R Z7172 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨Z248,Z3866,Z248,Z248⟩,⟨Z1077,(R (R Z4986 u32 32) u96 96),Z1077,Z1077⟩,⟨(R Z1919 u109 109),Z5748,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2845 117),(R (R Z7422 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4274 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),(R (R Z5222 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2076,Z6770,Z2076,Z2076⟩,⟨(R Z3075 u64 64),(R (R (R (R Z7731 u47 47) u64 64) u111 111) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4692,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1469 u61 61),Z5372,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2294 u106 106),Z6976,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3732,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z924,(R (R Z4865 u78 78) u106 106),Z924,Z924⟩,⟨Z1773,(R (R Z5621 u32 32) u96 96),Z1773,Z1773⟩,⟨(R u53 Z2721 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z309,(R Z3975 u78 78),Z309,Z309⟩,⟨Z1132,(R Z5014 u106 106),Z1132,Z1132⟩,⟨Z1973,(R Z5780 u106 106),Z1973,Z1973⟩,⟨Z2897,(R (R Z7458 u47 47) u111 111),Z2897,Z2897⟩⟩,⟨⟨Z515,(R (R Z4421 u32 32) u96 96),Z515,Z515⟩,⟨Z1294,(R (R Z5245 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2151,Z6819,Z2151,Z2151⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z7788 u47 47) u111 111),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z705,(R (R (R Z4738 u32 32) u78 78) u96 96),Z705,Z705⟩,⟨(R Z1498 u125 125),(R (R Z5510 u32 32) u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7038,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3778,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z980 4),(R Z4897 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,(R (R Z5644 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u53 Z2755 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4042 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1164,(R (R (R Z5060 u32 32) u86 86) u96 96),Z1164,Z1164⟩,⟨(R Z2025 u111 111),Z5815,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2933 121),(R (R Z7556 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4443 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1335,Z5282,Z1335,Z1335⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z6877 u64 64) u128 128),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R Z7822 u64 64) u128 128),(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨Z736,(R (R Z4764 u78 78) u86 86),Z736,Z736⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5538,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R Z2609 u113 113),Z7072,(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3583⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3827,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1016 68),Z4941,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),(R Z5708 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2807 53),Z7364,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4119,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1185,(R (R (R Z5123 u32 32) u86 86) u96 96),Z1185,Z1185⟩,⟨Z2053,Z6732,Z2053,Z2053⟩,⟨(R u121 Z2974 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4466 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5340 u32 32) u96 96),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2265,Z6922,Z2265,Z2265⟩,Z3375⟩,⟨⟨Z765,(R Z4822 u78 78),Z765,Z765⟩,⟨(R u91 Z1597 91),Z5585,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2666,(R (R Z7127 u64 64) u128 128),Z2666,Z2666⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z784 u32 32),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1680 u49 49),(R (R Z5591 u32 32) u96 96),(R Z1680 u49 49),(R Z1680 u49 49)⟩,⟨Z2677,Z7135,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z207 65),Z3835,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1033 53),(R (R Z4966 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1871,(R Z5716 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2818 53),Z7375,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4182 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u32 32),(R Z5144 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2060,Z6740,Z2060,Z2060⟩,⟨(R u57 Z3000 57),(R (R Z7659 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u45 Z609 45),Z4548,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u91 Z1422 91),(R (R Z5346 u32 32) u96 96),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2274,Z6934,Z2274,Z2274⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,(R Z4848 u78 78),Z882,Z882⟩,⟨Z1736,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1736,Z1736⟩,⟨Z2705,Z7191,Z2705,Z2705⟩⟩,⟨⟨Z258,Z3876,Z258,Z258⟩,⟨Z1090,Z4991,Z1090,Z1090⟩,⟨(R Z1949 u46 46),(R Z5754 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2859,(R (R Z7433 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z453,Z4306,Z453,Z453⟩,⟨(R u121 Z1270 121),Z5233,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2081,Z6781,Z2081,Z2081⟩,⟨Z3094,(R (R Z7747 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z658,Z4707,Z658,Z658⟩,⟨Z1474,Z5387,Z1474,Z1474⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R Z7006 u47 47) u111 111),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,Z3458⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3739,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z950,(R Z4872 u78 78),Z950,Z950⟩,⟨Z1796,(R (R Z5633 u32 32) u96 96),Z1796,Z1796⟩,⟨(R u53 Z2735 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z317,(R (R (R Z3998 u32 32) u78 78) u96 96),Z317,Z317⟩,⟨Z1141,Z5026,Z1141,Z1141⟩,⟨Z2000,(R Z5786 u106 106),Z2000,Z2000⟩,⟨Z2908,(R (R Z7480 u47 47) u111 111),Z2908,Z2908⟩⟩,⟨⟨Z526,(R (R Z4426 u32 32) u96 96),Z526,Z526⟩,⟨Z1311,Z5259,Z1311,Z1311⟩,⟨Z2191,(R (R Z6828 u64 64) u128 128),Z2191,Z2191⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7802 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z711,(R Z4744 u78 78),Z711,Z711⟩,⟨Z1507,(R (R Z5516 u32 32) u96 96),Z1507,Z1507⟩,⟨(R (R Z2505 u111 111) u128 128),Z7053,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3787,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z989 4),(R Z4902 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),(R (R Z5649 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2760 53),(R (R Z7340 u47 47) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4069 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1173,(R Z5087 u86 86),Z1173,Z1173⟩,⟨Z2030,Z5859,Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z7576,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4450 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1340,Z5304,Z1340,Z1340⟩,⟨Z2243,(R (R Z6898 u47 47) u111 111),Z2243,Z2243⟩,⟨Z3331,(R (R Z7834 u47 47) u111 111),Z3331,Z3331⟩⟩,⟨⟨Z745,(R Z4782 u78 78),Z745,Z745⟩,⟨Z1569,(R Z5547 u106 106),Z1569,Z1569⟩,⟨(R Z2635 u49 49),(R (R Z7081 u64 64) u128 128),(R Z2635 u49 49),(R Z2635 u49 49)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3683,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R (R Z4833 u32 32) u78 78) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u65 Z1698 65),(R (R Z5595 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2681,(R (R Z7151 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z214 65),Z3854,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1043 53),Z4978,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5723,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2822 53),(R (R Z7391 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4214 u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z5156 u86 86) u106 106),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2065,(R (R Z6747 u64 64) u128 128),Z2065,Z2065⟩,⟨(R u57 Z3011 57),(R (R Z7675 u47 47) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z620,(R Z4566 u106 106),Z620,Z620⟩,⟨(R u91 Z1430 91),(R (R Z5350 u32 32) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2285,Z6941,Z2285,Z2285⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z905,(R Z4856 u78 78),Z905,Z905⟩,⟨(R Z1760 u106 106),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2710,(R (R Z7199 u47 47) u111 111),Z2710,Z2710⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3880,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1098,Z5005,Z1098,Z1098⟩,⟨(R u110 Z1959 110),(R Z5760 u106 106),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2875,Z7445,Z2875,Z2875⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4370 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R (R Z6790 u47 47) u111 111),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R (R Z3101 u123 123) u128 128),(R (R Z7758 u64 64) u128 128),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨Z666,Z4722,Z666,Z666⟩,⟨Z1479,Z5407,Z1479,Z1479⟩,⟨(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110),(R (R Z7019 u47 47) u111 111),(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3759,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z958 91),(R Z4889 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1803,(R (R Z5637 u32 32) u96 96),Z1803,Z1803⟩,⟨(R u117 Z2741 117),Z7296,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z328,(R (R Z4010 u78 78) u106 106),Z328,Z328⟩,⟨Z1154,Z5044,Z1154,Z1154⟩,⟨Z2007,Z5808,Z2007,Z2007⟩,⟨(R u57 Z2914 57),Z7501,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1325,Z5266,Z1325,Z1325⟩,⟨Z2213,Z6843,Z2213,Z2213⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7807 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z719,(R Z4749 u78 78),Z719,Z719⟩,⟨Z1517,(R (R Z5520 u32 32) u96 96),Z1517,Z1517⟩,⟨(R Z2582 u49 49),Z7062,(R Z2582 u49 49),(R Z2582 u49 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3801,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1004 68),(R (R Z4911 u86 86) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),(R Z5653 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2780 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4080,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1177,(R (R (R Z5115 u32 32) u86 86) u96 96),Z1177,Z1177⟩,⟨Z2038,Z5871,Z2038,Z2038⟩,⟨(R u57 Z2951 57),(R (R Z7602 u47 47) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4455 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1372 91),Z5309,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2254,Z6904,Z2254,Z2254⟩,⟨Z3351,(R (R Z7842 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R Z754 u111 111),(R Z4795 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u91 Z1590 91),Z5555,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2646,Z7095,Z2646,Z2646⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R (R Z5599 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2694,(R (R Z7162 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨Z228,Z3861,Z228,Z228⟩,⟨(R u117 Z1067 117),(R (R Z4982 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z5745,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2836 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4261 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5189 u86 86),Z1235,Z1235⟩,⟨Z2071,Z6764,Z2071,Z2071⟩,⟨Z3072,(R (R Z7696 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4619,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1447,(R Z5363 u106 106),Z1447,Z1447⟩,⟨(R Z2291 u106 106),Z6965,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3726,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z915 u86 86),(R (R Z4862 u78 78) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1764 u106 106),(R (R Z5618 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2716,Z7248,Z2716,Z2716⟩⟩,⟨⟨Z302,Z3884,Z302,Z302⟩,⟨Z1102,Z5010,Z1102,Z1102⟩,⟨(R u110 Z1967 110),(R Z5775 u106 106),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R Z2883 u64 64),Z7451,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4382 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1289,(R (R Z5242 u32 32) u96 96),Z1289,Z1289⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z6805 u64 64) u128 128),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7773 u47 47) u111 111),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4733 u78 78) u86 86),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1495 u125 125),Z5416,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2472,(R (R Z7034 u47 47) u111 111),Z2472,Z2472⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3763,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z973 4),(R Z4894 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,(R (R Z5641 u32 32) u96 96),Z1814,Z1814⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7302,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨Z333,(R Z4028 u78 78),Z333,Z333⟩,⟨Z1161,Z5053,Z1161,Z1161⟩,⟨Z2016,Z5812,Z2016,Z2016⟩,⟨(R u57 Z2922 57),Z7522,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4436 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1331,(R Z5274 u106 106),Z1331,Z1331⟩,⟨Z2224,(R (R Z6862 u64 64) u128 128),Z2224,Z2224⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z7817 u64 64) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z732,(R (R (R Z4758 u78 78) u86 86) u106 106),Z732,Z732⟩,⟨Z1533,Z5531,Z1533,Z1533⟩,⟨Z2602,(R (R Z7067 u64 64) u128 128),Z2602,Z2602⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3809,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1012 68),(R Z4927 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),Z5703,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2785 117),Z7360,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4103,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1181,(R (R (R Z5120 u32 32) u86 86) u96 96),Z1181,Z1181⟩,⟨Z2047,Z6725,Z2047,Z2047⟩,⟨(R u57 Z2955 57),(R (R Z7622 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4462 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5329,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2261,(R (R Z6914 u47 47) u111 111),Z2261,Z2261⟩,Z3357⟩,⟨⟨Z758,(R Z4815 u78 78),Z758,Z758⟩,⟨Z1594,Z5576,Z1594,Z1594⟩,⟨(R (R Z2661 u113 113) u123 123),Z7109,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z4843 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R (R Z5604 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2700,Z7173,Z2700,Z2700⟩⟩,⟨⟨Z249,Z3868,Z249,Z249⟩,⟨Z1079,(R (R Z4987 u32 32) u96 96),Z1079,Z1079⟩,⟨Z1924,Z5749,Z1924,Z1924⟩,⟨(R u117 Z2846 117),Z7424,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4278,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),Z5224,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2077,Z6773,Z2077,Z2077⟩,⟨Z3076,Z7733,Z3076,Z3076⟩⟩,⟨⟨Z653,Z4694,Z653,Z653⟩,⟨(R Z1470 u61 61),(R Z5376 u106 106),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R Z6979 u47 47) u111 111),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3733,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z938 u27 27),(R (R Z4866 u78 78) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1782,(R (R Z5622 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u53 Z2724 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z310,(R Z3976 u78 78),Z310,Z310⟩,⟨Z1134,(R Z5016 u106 106),Z1134,Z1134⟩,⟨Z1977,(R Z5781 u106 106),Z1977,Z1977⟩,⟨Z2898,(R (R Z7460 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4422 u32 32) u96 96),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1296,(R (R Z5246 u32 32) u96 96),Z1296,Z1296⟩,⟨(R Z2157 u46 46),Z6821,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R (R (R Z7795 u47 47) u64 64) u111 111) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z706,(R Z4739 u78 78),Z706,Z706⟩,⟨(R Z1499 u125 125),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u110 Z2491 110),Z7042,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3780,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z982 4),(R Z4898 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R (R Z5645 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),(R (R Z7317 u47 47) u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4044 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1165,(R Z5069 u86 86),Z1165,Z1165⟩,⟨Z2026,Z5816,Z2026,Z2026⟩,⟨(R u121 Z2934 121),(R (R Z7560 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4444 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1336,Z5283,Z1336,Z1336⟩,⟨(R Z2239 u123 123),(R (R (R (R Z6882 u47 47) u64 64) u111 111) u128 128),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3319,(R (R Z7824 u47 47) u111 111),Z3319,Z3319⟩⟩,⟨⟨Z737,(R (R Z4767 u78 78) u86 86),Z737,Z737⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5539,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R Z2610 u113 113),Z7076,(R Z2610 u113 113),(R Z2610 u113 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3828,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1023,Z4945,Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R Z5710 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2808 53),Z7365,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4137 u32 32) u86 86) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1186,(R (R (R Z5124 u32 32) u86 86) u96 96),Z1186,Z1186⟩,⟨Z2055,Z6733,Z2055,Z2055⟩,⟨(R u121 Z2976 121),Z7643,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z599,(R (R Z4468 u32 32) u96 96),Z599,Z599⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5341 u32 32) u96 96),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2266,Z6923,Z2266,Z2266⟩,Z3376⟩,⟨⟨Z771,(R Z4824 u78 78),Z771,Z771⟩,⟨(R u91 Z1598 91),Z5586,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2667,Z7129,Z2667,Z2667⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33425 ok33425)
