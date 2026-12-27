import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s37075 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178841) (lf 7231844337501482516506) (lf 90117)) (node (lf 15637881001) (lf 918836583665713180) (lf 15637881001) (lf 15637881001)) (node (lf 13893214411) (lf 1144027563506221134) (lf 13893214411) (lf 13893214411)) (node (lf 16980517101) (lf 693631313797922828) (lf 16980517101) (lf 16980517101))) (node (node (lf 1384601) (lf 3473791) (lf 7305739403486046912544) (lf 1384601)) (node (lf 7010555477762724118670) (lf 113261375242286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 124806381305876) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 720654007852498958) (lf 2023651) (lf 2023651))) (node (node (lf 792721505079378060) (lf 16912449543) (lf 1153022670817132582) (lf 792721505079378060)) (node (lf 12416606359) (lf 17046683748) (lf 12416606359) (lf 12416606359)) (node (lf 104576584825608357357961242) (lf 1022418281489170468) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544365527102) (lf 972859988789870612) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 51129505521677) (lf 113258623959118) (lf 1153042463234687032) (lf 51129505521677)) (node (lf 139650796044462) (lf 9298122879135705120814) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870068535266394310) (lf 1022435875957178438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195173) (lf 1044939574134423572) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597573) (lf 3318163) (lf 8560081968405024210970) (lf 1597573)) (node (lf 12550758539) (lf 1135019264605519900) (lf 12550758539) (lf 12550758539)) (node (lf 100344827885064449117683724) (lf 1135033558256894052) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735087) (lf 6493992581253686394892) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476885643) (lf 113258757996572) (lf 7969849211738563002400) (lf 11476885643)) (node (lf 91882494582086001678942224) (lf 131953475846196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16443482309) (lf 1022407285433204758) (lf 16443482309) (lf 16443482309)) (node (lf 2072821) (lf 8117261024846317568014) (lf 2072821) (lf 2072821))) (node (node (lf 83417800140907063963435012) (lf 1135001673023848492) (lf 972880885416919088) (lf 83417800140907063963435012)) (node (lf 1107986675349635222) (lf 8855220876281263800364) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232909938767) (lf 1130524463889874982) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249067249) (lf 792721498568917012) (lf 17249067249) (lf 17249067249))) (node (node (lf 11476983971) (lf 139646903238746) (lf 990910677894529112) (lf 11476983971)) (node (lf 1613893) (lf 1135002771931463726) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 1044959922884509788) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457327) (lf 1044957166320730132) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1351813) (lf 3285391) (lf 1153025968546758682) (lf 1351813)) (node (lf 97318390243469) (lf 138546787336220) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523139599) (lf 1022418279878557708) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510992464) (lf 7969822179145682452492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918828891648401540) (lf 12482723845) (lf 972865486348484640) (lf 918828891648401540)) (node (lf 3557187619) (lf 13690945612) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038389123694614) (lf 138001327013914) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528306077785) (lf 846773496498749454) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 2214797333) (lf 918833288956182580) (lf 990888681219424304) (lf 2214797333)) (node (lf 11585104751532957843482) (lf 1135001672419590188) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17248805025) (lf 124807187726392) (lf 17248805025) (lf 17248805025)) (node (lf 3195149) (lf 792724797103849492) (lf 3195149) (lf 3195149))) (node (node (lf 10846892702916925472774) (lf 1144046255673950320) (lf 1153049060707205182) (lf 10846892702916925472774)) (node (lf 127007486189767) (lf 1035926878395613236) (lf 127007486189767) (lf 127007486189767)) (node (lf 909411) (lf 8190993956846249820172) (lf 909411) (lf 909411)) (node (lf 3522875) (lf 6789140491931134230550) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598033) (lf 3449251) (lf 846766900636844064) (lf 598033)) (node (lf 34637904994347) (lf 95669054717996) (lf 34637904994347) (lf 34637904994347)) (node (lf 999912930287337614) (lf 1022418280012775438) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 958563) (lf 8191237151226128269324) (lf 958563) (lf 958563))) (node (node (lf 1140973581) (lf 1106010) (lf 8117360116132747804708) (lf 1140973581)) (node (lf 11363716797751741530148) (lf 14362116182) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076798002144061472918) (lf 124807187529760) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436586065756268) (lf 8117459183229922230286) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 50031738707979) (lf 102262634921991) (lf 7231979461982978293816) (lf 50031738707979)) (node (lf 139100905971885) (lf 7896044228741662457902) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731139018789) (lf 124809469460574) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326229) (lf 972878680487821332) (lf 3326229) (lf 3326229))) (node (node (lf 7046766631) (lf 983068) (lf 1153049061244076102) (lf 7046766631)) (node (lf 7047028805) (lf 112158239916108) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 1044912086343385100) (lf 1859787) (lf 1859787)) (node (lf 3227975) (lf 103364159995926) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155655) (lf 3342681) (lf 8560009910810986151962) (lf 155655)) (node (lf 3959808043) (lf 102261292744732) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 1144027563506466894) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 8559982881516640485388) (lf 16980484269) (lf 16980484269))) (node (node (lf 1138699) (lf 9060515845) (lf 8191183119025716002848) (lf 1138699)) (node (lf 8781505959783715618958) (lf 126455514972206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586579) (lf 124807857881108) (lf 6107586579) (lf 6107586579)) (node (lf 2056371) (lf 855761998686879758) (lf 2056371) (lf 2056371))) (node (node (lf 5570207763) (lf 17046683655) (lf 846777896827027504) (lf 5570207763)) (node (lf 12416508055) (lf 139653412798566) (lf 12416508055) (lf 12416508055)) (node (lf 1810525) (lf 90166597910564) (lf 1810525) (lf 1810525)) (node (lf 141304358953151) (lf 720660604922314772) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10478164982626875768844) (lf 1144027563976278094) (lf 990896384243367998) (lf 10478164982626875768844)) (node (lf 3825606689) (lf 1144009971320176686) (lf 3825606689) (lf 3825606689)) (node (lf 1908841) (lf 140752723689542) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 1044943972181000212) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3391845) (lf 828746999200677914) (lf 1204363)) (node (lf 26941055082509) (lf 113256409186332) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 1144052852273938532) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194319) (lf 6789194529629104635916) (lf 16175194319) (lf 16175194319))) (node (node (lf 24740957921293) (lf 8926461980) (lf 7305793446681575456800) (lf 24740957921293)) (node (lf 132503030849705) (lf 112162668904506) (lf 132503030849705) (lf 132503030849705)) (node (lf 134154915823812) (lf 1022424877619511318) (lf 134154915823812) (lf 134154915823812)) (node (lf 8523817079) (lf 846764700405596174) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 918829990421299246) (lf 140750106263600) (lf 1237015)) (node (lf 3825639449) (lf 8486313016404165951532) (lf 3825639449) (lf 3825639449)) (node (lf 1576329145188302926) (lf 138001327194160) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3227907) (lf 891800691847462932) (lf 3227907) (lf 3227907))) (node (node (lf 55528894308389) (lf 8053882885) (lf 1044956072446328924) (lf 55528894308389)) (node (lf 13758931139) (lf 927840485996347444) (lf 13758931139) (lf 13758931139)) (node (lf 132506789404841) (lf 140754334498910) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424565) (lf 6493947550754970746902) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3457393) (lf 999883785980477466) (lf 188423)) (node (lf 130304007577741) (lf 8053882908) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104501263) (lf 124803965648908) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507192074417) (lf 1153022669072302092) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9961593089371192508422) (lf 13690830853) (lf 140748226428960) (lf 9961593089371192508422)) (node (lf 1482931) (lf 13691191372) (lf 1482931) (lf 1482931)) (node (lf 135804250415303) (lf 1022435873004388378) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466033208) (lf 7010591488410552565774) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972959257) (lf 98962757812231) (lf 8117540266714912718896) (lf 5972959257)) (node (lf 105016045559979) (lf 8855473077860397006892) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248755873) (lf 101161714188344) (lf 17248755873) (lf 17248755873)) (node (lf 3326221) (lf 103365904564244) (lf 3326221) (lf 3326221))) (node (node (lf 11745435815) (lf 139646433427463) (lf 140750642348100) (lf 11745435815)) (node (lf 7896134315035445444742) (lf 1144016568389943354) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811051) (lf 720652908340871180) (lf 811051) (lf 811051)) (node (lf 3408193) (lf 7231916392896497319958) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605869320014184452) (lf 3219847) (lf 1153012774809681952) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 113261241024556) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523156041) (lf 124804099866638) (lf 44535523156041) (lf 44535523156041)) (node (lf 974931) (lf 990868890010124300) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 15436128358) (lf 8560118002699601379364) (lf 2214731789)) (node (lf 103916265447603) (lf 138552827412566) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526426882073) (lf 1022425977802244128) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224719037) (lf 140747018469390) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12483518610) (lf 112159112249420) (lf 8117423177522647384120) (lf 12483518610)) (node (lf 138551150198956) (lf 837765196256067630) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076771388835266596) (lf 1022424880303865918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277079) (lf 140749836845076) (lf 3277079) (lf 3277079))) (node (node (lf 3825606697) (lf 927837185984806940) (lf 140752387293264) (lf 3825606697)) (node (lf 13490512069) (lf 1035940072535146572) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 6789077436038792790028) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375437) (lf 140750106050582) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 1153012774407028762) (lf 548875)) (node (lf 11745468587) (lf 1144016568389681180) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 1144031961552978006) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 846764700271378444) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033287691) (lf 1089564) (lf 891816091050360864) (lf 5033287691)) (node (lf 62125695688749) (lf 139649654702126) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 124809334456340) (lf 14430134467) (lf 14430134467)) (node (lf 9224480056518695862450) (lf 140747017977870) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 918828890909671468) (lf 7969822198936891752496) (lf 10403111059)) (node (lf 12819259543) (lf 16912449656) (lf 12819259543) (lf 12819259543)) (node (lf 68725718491165) (lf 1022439172210409508) (lf 68725718491165) (lf 68725718491165)) (node (lf 140204310257855) (lf 855768595756695572) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1297054836503805968) (lf 1080981567239487574) (lf 108864268271686) (lf 1297054836503805968)) (node (lf 1441185969377509408) (lf 1135002771931299886) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 66528037642343) (lf 124809468690512) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326247) (lf 127550328799252) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3359079) (lf 103364428431386) (lf 1597587)) (node (lf 11068532859376786243596) (lf 1080981565829988380) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1062970472097464516) (lf 1144052852273938552) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911023) (lf 7969786150348663422988) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000833945388945089052676) (lf 11543814188) (lf 8191237162221244547104) (lf 81000833945388945089052676)) (node (lf 797232803100295312) (lf 12483067962) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106587207) (lf 1022438071759241238) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 8191075022739054264334) (lf 8523800663) (lf 8523800663))) (node (node (lf 14429659287) (lf 95666437914670) (lf 8191210149419573297200) (lf 14429659287)) (node (lf 11511308765289616048152) (lf 918828888023990316) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17114587343) (lf 124806381568048) (lf 17114587343) (lf 17114587343)) (node (lf 3547567) (lf 999887084514967572) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499043) (lf 139646903238756) (lf 990896377800818750) (lf 99517413499043)) (node (lf 56630151028807) (lf 963869284357554228) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108541313192) (lf 5682236762817187397644) (lf 128108541313192) (lf 128108541313192)) (node (lf 3277113) (lf 6789122477532624715798) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1237127) (lf 3359091) (lf 1153040262198132762) (lf 1237127)) (node (lf 6936768500368374268044) (lf 1135033558256893980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644899552838074382) (lf 1044959917515800588) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419314353) (lf 990895281510514700) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 113811198713999) (lf 13825064967) (lf 8560280130087163756576) (lf 113811198713999)) (node (lf 1532083) (lf 13825163342) (lf 1532083) (lf 1532083)) (node (lf 118211661586583) (lf 1130525562596212762) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040507) (lf 1153022669206519822) (lf 1040507) (lf 1040507))) (node (node (lf 14563877015) (lf 1135006071070359604) (lf 1153042462697816112) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 1144008871808794668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752388325536) (lf 1022439173552586808) (lf 140752388325536) (lf 140752388325536)) (node (lf 3260687) (lf 972874282441244692) (lf 3260687) (lf 3260687))) (node (node (lf 127005338427555) (lf 12482723868) (lf 972886377069412422) (lf 127005338427555)) (node (lf 8486466157489704943750) (lf 927853679464792140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941731) (lf 103363488415756) (lf 1941731) (lf 1941731)) (node (lf 3547567) (lf 1153018271696814102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646727) (lf 3441021) (lf 792721500716531744) (lf 1646727)) (node (lf 97318524510375) (lf 126455380754476) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843418185) (lf 140752723230734) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 8191327223218675843084) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 16107217008) (lf 8560280132286187012132) (lf 5436088337)) (node (lf 134702591025317) (lf 16107044954) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549304248486395928) (lf 1130524463487221792) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 9445872513900345131228) (lf 8560280120191559106574) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 18143888236565) (lf 1035940073407561804) (lf 8560172056890246201400) (lf 18143888236565)) (node (lf 8523341883) (lf 7896134300734210031662) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 1022425980218163268) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375389) (lf 120958896275476) (lf 3375389) (lf 3375389))) (node (node (lf 11879653543) (lf 837768490630152220) (lf 1153043565162250332) (lf 11879653543)) (node (lf 15638012101) (lf 963883576666538062) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 8559964867118130970636) (lf 7584194637) (lf 7584194637)) (node (lf 3457359) (lf 1044917583902015510) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244381) (lf 7231916395095520575514) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 112156897542172) (lf 11745452195) (lf 11745452195)) (node (lf 59929625501773) (lf 139646433427546) (lf 59929625501773) (lf 59929625501773)) (node (lf 8523735143) (lf 8117288045344570212364) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624254603) (lf 95666571690012) (lf 999902482107449376) (lf 13624254603)) (node (lf 3288703017) (lf 117659824472116) (lf 3288703017) (lf 3288703017)) (node (lf 14832787653) (lf 17181728788) (lf 14832787653) (lf 14832787653)) (node (lf 8121131061) (lf 8117243010447808053262) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161240211) (lf 94566926286892) (lf 1153022671488221232) (lf 14161240211)) (node (lf 16577257623) (lf 6862972516317008347180) (lf 16577257623) (lf 16577257623)) (node (lf 2072797) (lf 1022425978204897318) (lf 2072797) (lf 2072797)) (node (lf 9445881521099733975230) (lf 990876586591076372) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3422871587) (lf 126452763508826) (lf 120958896275536) (lf 3422871587)) (node (lf 13624713411) (lf 9298194936729743179822) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 1044959922616074328) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440941) (lf 140751984590868) (lf 3440941) (lf 3440941)))) (node (node (node (lf 172037) (lf 3359083) (lf 140750106083354) (lf 172037)) (node (lf 103915460059301) (lf 6711623708) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854107422429315212) (lf 1022405085738827788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 1153018271025725452) (lf 1974385) (lf 1974385))) (node (node (lf 112711552868493) (lf 11677319175) (lf 7969885240535582031904) (lf 112711552868493)) (node (lf 1080961229026295952) (lf 138550948364346) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106488855) (lf 1022407285701640218) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089207) (lf 7305658328797149446158) (lf 2089207) (lf 2089207))) (node (node (lf 1677910037) (lf 95665565057031) (lf 8117450194722365145136) (lf 1677910037)) (node (lf 1531963) (lf 9371864818334892130348) (lf 1531963) (lf 1531963)) (node (lf 17248805085) (lf 1022439173015715888) (lf 17248805085) (lf 17248805085)) (node (lf 3227913) (lf 828752495148040212) (lf 3227913) (lf 3227913))) (node (node (lf 810740302977712260) (lf 126452763656294) (lf 8191345265104976052286) (lf 810740302977712260)) (node (lf 98530627489893313900199942) (lf 1080962874132430900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 846754804666581004) (lf 893027) (lf 893027)) (node (lf 3391803) (lf 8117288050842128351254) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335879) (lf 3252619) (lf 8560289133987883630618) (lf 335879)) (node (lf 8707709974640019669132) (lf 1144046255204073500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439662223) (lf 1022401787338113038) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011731837104) (lf 7969849200743446724620) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7600842263877932630150) (lf 14362402902) (lf 1153049058693939232) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 13825409102) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 1022407286104293408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089211) (lf 8117423154432903200782) (lf 2089211) (lf 2089211))) (node (node (lf 972878685320454294) (lf 102263507681338) (lf 103366441697336) (lf 972878685320454294)) (node (lf 9224227823600260169882) (lf 810743596478529582) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 124807724630084) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 140749299908628) (lf 3195157) (lf 3195157))) (node (node (lf 1384489) (lf 737308) (lf 140750776565830) (lf 1384489)) (node (lf 5973286983) (lf 1135019264605634636) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 76971182817292) (lf 1958115) (lf 1958115)) (node (lf 3260741) (lf 8117396137233185439766) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646725) (lf 3359103) (lf 8560081971703559094304) (lf 1646725)) (node (lf 131403519221927) (lf 139649520484396) (lf 131403519221927) (lf 131403519221927)) (node (lf 101553901283135817486237712) (lf 124805307432980) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 1153042460281896972) (lf 2007267) (lf 2007267))) (node (node (lf 11879456911) (lf 1089656) (lf 846773498109362214) (lf 11879456911)) (node (lf 1098979476296319140) (lf 15435874404) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777865) (lf 140752723378208) (lf 1777865) (lf 1777865)) (node (lf 69826438225983) (lf 720658405899026452) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 51129237069845) (lf 1135019265209892940) (lf 8117540271112959230008) (lf 51129237069845)) (node (lf 12819325103) (lf 963865983809404974) (lf 12819325103) (lf 12819325103)) (node (lf 135805324288199) (lf 1022439174357893188) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244321) (lf 104458973855764) (lf 3244321) (lf 3244321))) (node (node (lf 12416524453) (lf 98962757812252) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 9298122896727891165262) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 6789095450437302304780) (lf 7315693613) (lf 7315693613)) (node (lf 3260753) (lf 6493974574551758274586) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 155653) (lf 3211609) (lf 720660608143589402) (lf 155653)) (node (lf 1400875) (lf 927843783054671900) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 1144027563506303054) (lf 13758980291) (lf 13758980291)) (node (lf 16175177933) (lf 7969687071156861091852) (lf 16175177933) (lf 16175177933))) (node (node (lf 1646745) (lf 3506559) (lf 828750297735561248) (lf 1646745)) (node (lf 8781505959783715651750) (lf 117659421818926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 124806918242324) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 792711602964168718) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 16912539772) (lf 140750106181670) (lf 1204243)) (node (lf 12819308711) (lf 131956831289446) (lf 12819308711) (lf 12819308711)) (node (lf 104576584825608357357895706) (lf 124807187562532) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457101795695841518534718) (lf 990874387567788052) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 51129237020685) (lf 1080977169192976462) (lf 1153043562746331192) (lf 51129237020685)) (node (lf 4228325425) (lf 95664223240238) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394278) (lf 1022438074980466758) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260709) (lf 140750239547412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1138823) (lf 3342687) (lf 1153018271965249562) (lf 1138823)) (node (lf 6862972516324592599178) (lf 1144026463994478620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114947084) (lf 1144040757645852772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449731119) (lf 846766899294666764) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 8926216220) (lf 8117423164328507850784) (lf 13624369291)) (node (lf 97318524526761) (lf 12080578612) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098999269854691524) (lf 1022413882503069718) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980549813) (lf 1153006176531857422) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182728842672787832836) (lf 1144008872278605868) (lf 990895283926433840) (lf 10182728842672787832836)) (node (lf 1107989974287171734) (lf 783720901215895596) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364451415) (lf 1044959919260631078) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249050865) (lf 828750296124751892) (lf 17249050865) (lf 17249050865))) (node (node (lf 8338730055520019054755) (lf 126452763508836) (lf 999917877149286488) (lf 8338730055520019054755)) (node (lf 11953832472922519257092) (lf 1144009971320422446) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642313) (lf 140754334482524) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309873) (lf 140752387293204) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1613957) (lf 3375473) (lf 8117459189826991996954) (lf 1613957)) (node (lf 130304007577765) (lf 139646433181724) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232238784583) (lf 124807187365900) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510992432) (lf 8117396131735627300876) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1171471) (lf 12483338298) (lf 990879885126402080) (lf 1171471)) (node (lf 3557187603) (lf 13691027532) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748119) (lf 1022424877887946778) (lf 119311441748119) (lf 119311441748119)) (node (lf 66527500640313) (lf 792711605111881742) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410069) (lf 963869285229969460) (lf 999895880608383024) (lf 3825410069)) (node (lf 11585104749883086422042) (lf 1144008871808548908) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17248788697) (lf 1022421581366280248) (lf 17248788697) (lf 17248788697)) (node (lf 3244301) (lf 990883183660941332) (lf 3244301) (lf 3244301))) (node (node (lf 88859811084653856798556166) (lf 138547391594616) (lf 8560181070686570725444) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 1080962874669400116) (lf 127007486173379) (lf 127007486173379)) (node (lf 909387) (lf 1152999579327774732) (lf 909387) (lf 909387)) (node (lf 3309887) (lf 846766899965755414) (lf 3309887) (lf 3309887)))) (node (node (node (lf 335897) (lf 3473785) (lf 8117306070738196004896) (lf 335897)) (node (lf 26941189349391) (lf 98967589650476) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071970524325265550) (lf 1022424877082640398) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958547) (lf 1153029266142167052) (lf 958547) (lf 958547))) (node (node (lf 2214731791) (lf 819205) (lf 8560081973902582349860) (lf 2214731791)) (node (lf 11363716797751741530132) (lf 126458199326806) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076798001593970114710) (lf 138001327063072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065756252) (lf 1153030365788028942) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10404368996933625331722) (lf 1135009369605242938) (lf 7305766438277950718008) (lf 10404368996933625331722)) (node (lf 103916332548268) (lf 837765194242801710) (lf 103916332548268) (lf 103916332548268)) (node (lf 107598678076773038304280644) (lf 127558584074344) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 990893079265738772) (lf 3162391) (lf 3162391))) (node (node (lf 3288670245) (lf 16912449564) (lf 999920069864292432) (lf 3288670245)) (node (lf 5973352521) (lf 1135019264605716556) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 140746883760140) (lf 1859755) (lf 1859755)) (node (lf 3260743) (lf 990895282181603350) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3359067) (lf 1153009475872096282) (lf 548871)) (node (lf 3959775267) (lf 1080966172666970140) (lf 3959775267) (lf 3959775267)) (node (lf 927853687049044106) (lf 1080981565830021206) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906480301) (lf 1153006176397639692) (lf 15906480301) (lf 15906480301))) (node (node (lf 1006739467) (lf 8926298119) (lf 8560118000500578123808) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 131953073193006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761491) (lf 6644432916) (lf 1761491) (lf 1761491)) (node (lf 1859795) (lf 990869989521260558) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 17046757502) (lf 7010591507102250238000) (lf 1812127763)) (node (lf 16577405095) (lf 16107110512) (lf 16577405095) (lf 16577405095)) (node (lf 68725718605901) (lf 124805576261668) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304358887647) (lf 792718200033984532) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1318945) (lf 117656670388310) (lf 140750240579646) (lf 1318945)) (node (lf 175926021652528) (lf 1035923578652753966) (lf 175926021652528) (lf 175926021652528)) (node (lf 62129454243941) (lf 124809065988176) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227943) (lf 140750776483860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3424613) (lf 8117396139432208695322) (lf 1335435)) (node (lf 11068262641749675245580) (lf 1035941170838618140) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793800333) (lf 1135033558257041510) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194287) (lf 846773496364531724) (lf 16175194287) (lf 16175194287))) (node (node (lf 42333143965709) (lf 8053293063) (lf 882793493264105504) (lf 42333143965709)) (node (lf 132503030849681) (lf 113262180548666) (lf 132503030849681) (lf 132503030849681)) (node (lf 134155184259268) (lf 1022425977131155478) (lf 134155184259268) (lf 134155184259268)) (node (lf 8121147495) (lf 7231844330904412749838) (lf 8121147495) (lf 8121147495))) (node (node (lf 1252013892092182534) (lf 927837189676056622) (lf 855780691592855600) (lf 1252013892092182534)) (node (lf 8120639541) (lf 8855247897879028072492) (lf 8120639541) (lf 8120639541)) (node (lf 1576329145188270158) (lf 1022421580829409328) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3293443) (lf 87966299193364) (lf 3293443) (lf 3293443))) (node (node (lf 55528894341157) (lf 8926462052) (lf 140752253845596) (lf 55528894341157)) (node (lf 13758963909) (lf 8486430114392524308532) (lf 13758963909) (lf 13758963909)) (node (lf 131957033582792) (lf 140753059471464) (lf 131957033582792) (lf 131957033582792)) (node (lf 3473717) (lf 8117261029244364079126) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3482023) (lf 140747823775770) (lf 319495)) (node (lf 103915460010125) (lf 139646433263644) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 1022435872064864268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419363505) (lf 855787292689154060) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 81605370723237347941498886) (lf 13691314252) (lf 8117540257918819696672) (lf 81605370723237347941498886)) (node (lf 12550840499) (lf 138552156323916) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 1022438072027676698) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543862660726840) (lf 828740402130911246) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5973155865) (lf 1080962875541815348) (lf 1153040263674527792) (lf 5973155865)) (node (lf 105016045559963) (lf 9371981911925203976236) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752388325592) (lf 124806918438968) (lf 140752388325592) (lf 140752388325592)) (node (lf 3162383) (lf 855780690384781332) (lf 3162383) (lf 3162383))) (node (node (lf 127005338443943) (lf 11543085084) (lf 8191345268403510935620) (lf 127005338443943)) (node (lf 8486430125394151096454) (lf 102262635266106) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 738667307118788620) (lf 614443) (lf 614443)) (node (lf 3440961) (lf 792716003158392854) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1187975) (lf 3375485) (lf 6789194540624220913696) (lf 1187975)) (node (lf 34637770711055) (lf 117659287601196) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434573) (lf 1022435872199081998) (lf 62127843434573) (lf 62127843434573)) (node (lf 974899) (lf 999876089399083020) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 15435874311) (lf 1153022670682914852) (lf 3288473613)) (node (lf 101716973740197) (lf 139652339056726) (lf 101716973740197) (lf 101716973740197)) (node (lf 1549287205854838808) (lf 124805307826208) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 141304224653501) (lf 8191327224318187470862) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12483518602) (lf 112156897542149) (lf 8191210153817619808312) (lf 12483518602)) (node (lf 138551150149804) (lf 9297996778346138517550) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892455) (lf 104460249071678) (lf 1892455) (lf 1892455)) (node (lf 3326231) (lf 104466221613076) (lf 3326231) (lf 3326231))) (node (node (lf 7046832169) (lf 95663551791132) (lf 140753058463824) (lf 7046832169)) (node (lf 14564270279) (lf 9372026965513663807564) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 846759202713157644) (lf 1941613) (lf 1941613)) (node (lf 3457357) (lf 8117423158830949711894) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 6789194537325686030362) (lf 286739)) (node (lf 11611234467) (lf 927853678659469340) (lf 11611234467) (lf 11611234467)) (node (lf 51132458688525) (lf 138546787418202) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523751535) (lf 7010483400919983849484) (lf 8523751535) (lf 8523751535))) (node (node (lf 9597722763) (lf 229383) (lf 103364831084576) (lf 9597722763)) (node (lf 3288719401) (lf 102266661453876) (lf 3288719401) (lf 3288719401)) (node (lf 14430134419) (lf 138003473989652) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 5903633721598635327502) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 927836090164428844) (lf 8117396151526836600880) (lf 12013723795)) (node (lf 12013854871) (lf 17046683768) (lf 12013854871) (lf 12013854871)) (node (lf 1567303803656044572) (lf 1044959919126413348) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 140203773386943) (lf 891797393312530452) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805772432) (lf 117656670634070) (lf 972886383780364358) (lf 10805772432)) (node (lf 175925618933792) (lf 1144009971320258606) (lf 175925618933792) (lf 175925618933792)) (node (lf 62129454243913) (lf 127558583386192) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162411) (lf 17180524564) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3408231) (lf 972880883940524058) (lf 1597603)) (node (lf 97318390292645) (lf 117655797940252) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 124803965157388) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718415) (lf 8117360102938608271372) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000834017446539126980612) (lf 11543830572) (lf 8560172043696106668064) (lf 81000834017446539126980612)) (node (lf 1080961229026328744) (lf 126456320278586) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232775721031) (lf 1022439171270885398) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 8560009904213916385294) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429642899) (lf 1035923580733145134) (lf 8560145030894435418160) (lf 14429642899)) (node (lf 12416622761) (lf 8855355984270085161004) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579599) (lf 1022435874480783408) (lf 140202699579599) (lf 140202699579599)) (node (lf 3383707) (lf 1044923081459761172) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 139647037456484) (lf 140750239694910) (lf 99517413531813)) (node (lf 47834057990211) (lf 98964100300852) (lf 47834057990211) (lf 47834057990211)) (node (lf 1080992019110232232) (lf 5903597691702104670220) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3309881) (lf 846764700942467094) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1368199) (lf 3391859) (lf 8191345245313766752282) (lf 1368199)) (node (lf 8707709976289488486564) (lf 1144040757645852700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609439695047) (lf 140752723214348) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153054011731837160) (lf 999902480765272076) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 113811198697611) (lf 13825531982) (lf 1153042461624074272) (lf 113811198697611)) (node (lf 1466531) (lf 13825245262) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 1044959918455324698) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007707) (lf 103363623125006) (lf 1007707) (lf 1007707))) (node (node (lf 12416458905) (lf 918836587491065914) (lf 1153043562209460272) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 9372080991117006307372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752388292768) (lf 1044959920468590648) (lf 140752388292768) (lf 140752388292768)) (node (lf 3293455) (lf 990888681219162132) (lf 3293455) (lf 3293455))) (node (node (lf 15503515811) (lf 13690830876) (lf 990900775847329862) (lf 15503515811)) (node (lf 1646665) (lf 9298086866831360507980) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 855760899175251980) (lf 2056429) (lf 2056429)) (node (lf 3178821) (lf 846777895082197014) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1187973) (lf 3473789) (lf 7969786161343779700768) (lf 1187973)) (node (lf 97318524510351) (lf 131952938975276) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843418129) (lf 140754333843470) (lf 62127843418129) (lf 62127843418129)) (node (lf 111830139851395718072385586) (lf 1153040261258608652) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 16107044871) (lf 1153042461892509732) (lf 5436219409)) (node (lf 846777897163571364) (lf 983130) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1777879) (lf 1022439171941974048) (lf 1777879) (lf 1777879)) (node (lf 9445872513900345000124) (lf 1153042460416114702) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 18143888236557) (lf 1080976069681348684) (lf 1153029269094957112) (lf 18143888236557)) (node (lf 8523341871) (lf 927837186790375470) (lf 8523341871) (lf 8523341871)) (node (lf 108202919607636519910162470) (lf 124807723745348) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3490077) (lf 122058407919636) (lf 3490077) (lf 3490077))) (node (node (lf 12416524455) (lf 918833285130780700) (lf 1153049062720471132) (lf 12416524455)) (node (lf 15638143177) (lf 8486466157483194499150) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 1153003977374351372) (lf 7584194605) (lf 7584194605)) (node (lf 3178833) (lf 140747555340310) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 792718202181648410) (lf 1138821)) (node (lf 12550791339) (lf 1035940071326973980) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140365) (lf 1144052852273938522) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449927759) (lf 8191075021639542636556) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403045515) (lf 98964972404764) (lf 1044938478381236256) (lf 10403045515)) (node (lf 7583703085) (lf 12080332852) (lf 7583703085) (lf 7583703085)) (node (lf 14832836805) (lf 17181925396) (lf 14832836805) (lf 14832836805)) (node (lf 8389566565) (lf 8191029986742780477454) (lf 8389566565) (lf 8389566565))) (node (node (lf 945853788618670227) (lf 1035922481221517356) (lf 882808892869345328) (lf 945853788618670227)) (node (lf 855785096216887446) (lf 7895990184446622285868) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16980353229) (lf 91266109538342) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099197104318) (lf 999883785980035092) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11208532131) (lf 131950321729626) (lf 122058407919696) (lf 11208532131)) (node (lf 13624729795) (lf 9371981913024715604014) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227529) (lf 140752723837016) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457325) (lf 999920069864292372) (lf 3457325) (lf 3457325)))) (node (node (node (lf 303109) (lf 3391851) (lf 8117423161029972967450) (lf 303109)) (node (lf 95119232770189) (lf 126450683035676) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097415308) (lf 1022407284762116108) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722695761) (lf 846777894411108364) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 774698310208405636) (lf 11678048302) (lf 8117459193125526880288) (lf 774698310208405636)) (node (lf 1080961228892078224) (lf 139650460008506) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232641372183) (lf 1022408385213284378) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 747675608838094862) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797335) (lf 1135002772535476270) (lf 8560172052492199690288) (lf 2214797335)) (node (lf 34638576115739) (lf 9371873825534146887724) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967087265) (lf 1044959919931719728) (lf 14967087265) (lf 14967087265)) (node (lf 3260681) (lf 882795691481792532) (lf 3260681) (lf 3260681))) (node (node (lf 810742502000967812) (lf 126451891093511) (lf 8560280146579838173246) (lf 810742502000967812)) (node (lf 98531217785703672605851654) (lf 98964100382772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007725) (lf 7010402336126691033100) (lf 1007725) (lf 1007725)) (node (lf 3440955) (lf 8191075027137100775446) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598023) (lf 3375481) (lf 1153043560733065242) (lf 598023)) (node (lf 8707709976289488437388) (lf 138546787581980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532684431) (lf 1022405085873045518) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731804336) (lf 8117423153333391573004) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 927837190414786694) (lf 737285) (lf 6789194542823244169252) (lf 927837190414786694)) (node (lf 1482805) (lf 138552290541646) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 1022408385615937568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056379) (lf 1153025967741452302) (lf 2056379) (lf 2056379))) (node (node (lf 1269787) (lf 1080966174076698682) (lf 990895284463304760) (lf 1269787)) (node (lf 103916399665325) (lf 810743597149618222) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892579) (lf 15235252304) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 103366441500692) (lf 3227925) (lf 3227925))) (node (node (lf 2751782949) (lf 819228) (lf 8191345269503022563398) (lf 2751782949)) (node (lf 7047028807) (lf 1144026463994593356) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 972854491231715340) (lf 2056431) (lf 2056431)) (node (lf 3342661) (lf 8560117995003019984918) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253521) (lf 3383707) (lf 1153018272367902752) (lf 1253521)) (node (lf 105015240155279) (lf 98967723868206) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226540220432) (lf 124805575901204) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007251) (lf 1153043559793541132) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 1106040) (lf 8560081975002093977638) (lf 10805715085)) (node (lf 1098981675319574692) (lf 16107044964) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777817) (lf 140754333990944) (lf 1777817) (lf 1777817)) (node (lf 14093884496544902529118) (lf 828744798566531092) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 51129237069837) (lf 1144026464464650316) (lf 1153040264211398712) (lf 51129237069837)) (node (lf 17114325179) (lf 963865984480493614) (lf 17114325179) (lf 17114325179)) (node (lf 128108608413863) (lf 1044959921273897028) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277089) (lf 972881979022753812) (lf 3277089) (lf 3277089))) (node (node (lf 15637749925) (lf 1035926877187244060) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 1080977167783510094) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 846761401736445964) (lf 8389501005) (lf 8389501005)) (node (lf 3342673) (lf 6789122479731647971354) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 548869) (lf 3227993) (lf 8117288053041151606810) (lf 548869)) (node (lf 3154485291) (lf 963872580610506780) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 8855473096552094679118) (lf 13758980235) (lf 13758980235)) (node (lf 16175177901) (lf 8117261023746805940236) (lf 16175177901) (lf 16175177901))) (node (node (lf 1646761) (lf 3539327) (lf 7969822190140798730272) (lf 1646761)) (node (lf 8781442908838841073806) (lf 11677679662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839151171) (lf 15235252244) (lf 5839151171) (lf 5839151171)) (node (lf 2023603) (lf 828740400520003598) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 17046683653) (lf 1153025969352065062) (lf 1543675923)) (node (lf 12819308695) (lf 15436021862) (lf 12819308695) (lf 12819308695)) (node (lf 104576584816600607743361050) (lf 1022424878559035428) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304358953199) (lf 1044917583901540372) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10478164982626875818004) (lf 113258624122958) (lf 1153049060304551992) (lf 10478164982626875818004)) (node (lf 4228325409) (lf 1080959575597465646) (lf 4228325409) (lf 4228325409)) (node (lf 9076843046387410583718) (lf 1022439174492110918) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309861) (lf 990900775847247892) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204359) (lf 3514795) (lf 846777895350632474) (lf 1204359)) (node (lf 1417261) (lf 963883575726948380) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 138546787582052) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194343) (lf 6494001588452941152268) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 8926298140) (lf 8191210140623480274976) (lf 7453250302387237781643)) (node (lf 97318524526737) (lf 138550545711156) (lf 97318524526737) (lf 97318524526737)) (node (lf 120960776290500) (lf 1022418280549646358) (lf 120960776290500) (lf 120960776290500)) (node (lf 2007221) (lf 6493974567954688507918) (lf 2007221) (lf 2007221))) (node (node (lf 10182836929063844724740) (lf 810743599364210734) (lf 999902483181191216) (lf 10182836929063844724740)) (node (lf 1107989973884518550) (lf 9297942734051098345516) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364451407) (lf 1022418282294476848) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304291885296) (lf 103364830691348) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1351717) (lf 126452897726564) (lf 140751985410136) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 9372080992216517935150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642281) (lf 1044959923018727518) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 140753058463764) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3408241) (lf 1153030366593335322) (lf 1105927)) (node (lf 103915728511117) (lf 126450683117596) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523106831) (lf 1022424876948422668) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 8191183108030599725068) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 43433863553039) (lf 12482723847) (lf 999887084515360800) (lf 43433863553039)) (node (lf 3959840803) (lf 126457528238156) (lf 3959840803) (lf 3959840803)) (node (lf 122610110881991) (lf 1022425977399590938) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466164312) (lf 8117360104038119899150) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893717) (lf 98964972716084) (lf 1044931877553176624) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 1080958476085919788) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832836769) (lf 1022424879901212728) (lf 14832836769) (lf 14832836769)) (node (lf 3260685) (lf 140748628738068) (lf 3260685) (lf 3260685))) (node (node (lf 10847144904496058220550) (lf 138546787581959) (lf 999906875724660804) (lf 10847144904496058220550)) (node (lf 127008023044291) (lf 918836585276473402) (lf 127008023044291) (lf 127008023044291)) (node (lf 909355) (lf 675616911396077580) (lf 909355) (lf 909355)) (node (lf 3350935) (lf 6789194535126662774806) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598041) (lf 3539321) (lf 8560027928508030550048) (lf 598041)) (node (lf 34637904994343) (lf 102266124582956) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071978770998050958) (lf 1022425976594284558) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 958515) (lf 8117459182130410602508) (lf 958515) (lf 958515))) (node (node (lf 3288473615) (lf 1089636) (lf 1153018272636338212) (lf 3288473615)) (node (lf 11363716796102272647188) (lf 131955757547606) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777753) (lf 1022421579755667488) (lf 1777753) (lf 1777753)) (node (lf 1711436586065690716) (lf 990869989521752078) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10404369013426299748362) (lf 927853682350473292) (lf 855785089639366712) (lf 10404369013426299748362)) (node (lf 1135011022429913260) (lf 837765194913890350) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280612) (lf 17181728956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 999900278654697492) (lf 3211543) (lf 3211543))) (node (node (lf 3825541157) (lf 17046683676) (lf 1044956066809086032) (lf 3825541157)) (node (lf 7047094345) (lf 1144026463994675276) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 5903633720499123699724) (lf 2056395) (lf 2056395)) (node (lf 3293511) (lf 999902481436360726) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 8117306067439661121562) (lf 155659)) (node (lf 3959775243) (lf 102262634922012) (lf 3959775243) (lf 3959775243)) (node (lf 1679437) (lf 117655797973078) (lf 1679437) (lf 1679437)) (node (lf 1135039063399170220) (lf 6493974566855176880140) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1812045835) (lf 126452897726469) (lf 1153022670414479392) (lf 1812045835)) (node (lf 1450033) (lf 11677925422) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 15234367508) (lf 1728707) (lf 1728707)) (node (lf 1859763) (lf 999877188910219278) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 783720902088310828) (lf 7231952435987167510576) (lf 5570224147)) (node (lf 16577405079) (lf 138554572243056) (lf 16577405079) (lf 16577405079)) (node (lf 51133398229021) (lf 1022435873675477028) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304358887615) (lf 828746997589819412) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2214830105) (lf 117656670470230) (lf 107764756643908) (lf 2214830105)) (node (lf 175926021652512) (lf 1080959575597547566) (lf 175926021652512) (lf 175926021652512)) (node (lf 66527500755045) (lf 124809334456400) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260711) (lf 120952453726228) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3457381) (lf 8191183115727181119514) (lf 1597579)) (node (lf 11068532859376786292772) (lf 113257751363612) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130305886822541) (lf 1144040757646000230) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 7231916387398939181068) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217805837) (lf 138547391594524) (lf 7969876233336327274528) (lf 42334217805837)) (node (lf 132503030833321) (lf 117660227125306) (lf 132503030833321) (lf 132503030833321)) (node (lf 134155184308420) (lf 124804636737558) (lf 134155184308420) (lf 134155184308420)) (node (lf 8121147479) (lf 720654011073822734) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777027746147745798) (lf 963865986695086126) (lf 7969849220534656024624) (lf 10256777027746147745798)) (node (lf 8120639529) (lf 7527109346167288709164) (lf 8120639529) (lf 8120639529)) (node (lf 14967038159) (lf 1022424879364341808) (lf 14967038159) (lf 14967038159)) (node (lf 3416479) (lf 972865486348091412) (lf 3416479) (lf 3416479))) (node (node (lf 88253503491431971867082756) (lf 8053882887) (lf 140752388063326) (lf 88253503491431971867082756)) (node (lf 918844288368394372) (lf 8855364995867386429492) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131957033582760) (lf 639588114242846732) (lf 131957033582760) (lf 131957033582760)) (node (lf 3522869) (lf 1153006177068728342) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3506545) (lf 8117540254620284813338) (lf 581639)) (node (lf 130304812884133) (lf 1080990361923141660) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364581849158054887438) (lf 1022438071088152588) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507057856689) (lf 103363488907276) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9961593105863934074886) (lf 13825064965) (lf 1153040262600785952) (lf 9961593105863934074886)) (node (lf 12148170915) (lf 139651667968076) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 1130524463084568602) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496542763149099064) (lf 8117396132835138928654) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805780631) (lf 98964972961844) (lf 8191345257408394657840) (lf 10805780631)) (node (lf 103916399648923) (lf 9298239971626505338924) (lf 103916399648923) (lf 103916399648923)) (node (lf 122060556402848) (lf 1022435875017654328) (lf 122060556402848) (lf 122060556402848)) (node (lf 3211535) (lf 882802288551657492) (lf 3211535) (lf 3211535))) (node (node (lf 15503532199) (lf 11677319196) (lf 1153042464039993412) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 1144016568390025274) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 792710503452540940) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473729) (lf 8117360108436166410262) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1253511) (lf 3391869) (lf 846773497706709024) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 11543461932) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434569) (lf 1130524462279262222) (lf 62127843434569) (lf 62127843434569)) (node (lf 811091) (lf 140746884251660) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 15436144742) (lf 103365099520036) (lf 5435957261)) (node (lf 103915996995749) (lf 819290) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691900403601495359512) (lf 1022435873407041568) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304224522429) (lf 1153040261392826382) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 102264984453258) (lf 112159112331340) (lf 8560145035292481929272) (lf 102264984453258)) (node (lf 1564735) (lf 9371783754641110941742) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 1130524465500487742) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162395) (lf 12617121812) (lf 3162395) (lf 3162395))) (node (node (lf 7046897705) (lf 1080959575597105180) (lf 1153042465382170712) (lf 7046897705)) (node (lf 15638012103) (lf 1135019264605880396) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 8117243009348296425484) (lf 7584194661) (lf 7584194661)) (node (lf 3490125) (lf 8560145016600784257046) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 846773497304055834) (lf 548883)) (node (lf 12550774955) (lf 963882476215304220) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140421) (lf 126451891093594) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211023) (lf 7305631306099873546252) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 1105948) (lf 972880884343177248) (lf 10403029131)) (node (lf 3288719377) (lf 112162266251316) (lf 3288719377) (lf 3288719377)) (node (lf 14832836819) (lf 124809468690452) (lf 14832836819) (lf 14832836819)) (node (lf 8389599349) (lf 7305586271203111387150) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161207443) (lf 963864887183458348) (lf 8191183127821809025072) (lf 14161207443)) (node (lf 12819161239) (lf 139654889193596) (lf 12819161239) (lf 12819161239)) (node (lf 1567320846287601692) (lf 1022413883576811558) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 9445881521099734106334) (lf 84667764260884) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2617548835) (lf 1135024762768031830) (lf 999907981544636486) (lf 2617548835)) (node (lf 4765294659) (lf 8855473078959908634670) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243881) (lf 17181728848) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375405) (lf 990910671452045332) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 990895282450038810) (lf 7158066364012550996100)) (node (lf 103915728511147) (lf 1135024762163740700) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062962225558880396) (lf 1022399588180606988) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718383) (lf 8191147079233580695564) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000834017453136398098436) (lf 11677319173) (lf 1153029267484344352) (lf 81000834017453136398098436)) (node (lf 8855234388183685070992) (lf 131953878499386) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232775720983) (lf 1044959918186889238) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783975) (lf 1153009475066789902) (lf 17114783975) (lf 17114783975))) (node (node (lf 963853893275631750) (lf 1080959577006932014) (lf 1153025970023153712) (lf 963853893275631750)) (node (lf 12416622745) (lf 918828890037256236) (lf 12416622745) (lf 12416622745)) (node (lf 139652943757518) (lf 1022438073504071728) (lf 139652943757518) (lf 139652943757518)) (node (lf 3178761) (lf 140748226035732) (lf 3178761) (lf 3178761))) (node (node (lf 6641602578041397330052) (lf 1080990363332509798) (lf 8117540274411494113342) (lf 6641602578041397330052)) (node (lf 56630687883331) (lf 1135006070466101300) (lf 56630687883331) (lf 56630687883331)) (node (lf 131957033337000) (lf 6493893502061884063756) (lf 131957033337000) (lf 131957033337000)) (node (lf 3326265) (lf 720658409120333846) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1630343) (lf 3424627) (lf 8560280126788628873242) (lf 1630343)) (node (lf 8707655931444491223180) (lf 131949449314332) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 124804099375118) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818464107210014896) (lf 140750105968652) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 783705509597364358) (lf 14362001413) (lf 8560289137286418513952) (lf 783705509597364358)) (node (lf 1466515) (lf 126457662455886) (lf 1466515) (lf 1466515)) (node (lf 135804653068439) (lf 140752723329050) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007675) (lf 990895281644732430) (lf 1007675) (lf 1007675))) (node (node (lf 14563942553) (lf 963872583764852794) (lf 1153049059767681072) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 7600869301964008489006) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752254075040) (lf 140752723574840) (lf 140752254075040) (lf 140752254075040)) (node (lf 3326223) (lf 999895880608120852) (lf 3326223) (lf 3326223))) (node (node (lf 15503581351) (lf 13825064988) (lf 999907975236288582) (lf 15503581351)) (node (lf 4899528773) (lf 9298122895628379537484) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 882782497342128140) (lf 1941707) (lf 1941707)) (node (lf 3195205) (lf 828744800177422358) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253509) (lf 3506557) (lf 8117360113933724549152) (lf 1253509)) (node (lf 105015240155303) (lf 11543707692) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716465226540220488) (lf 124804636262420) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2023669) (lf 8191345237617185357836) (lf 2023669) (lf 2023669))) (node (node (lf 9731956877) (lf 16107233392) (lf 1153043561404153892) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 16912449626) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384921) (lf 1130525562998865952) (lf 14564384921) (lf 14564384921)) (node (lf 9335178535360133824700) (lf 1153043559927758862) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51129505521691) (lf 112159112495180) (lf 990893079265935416) (lf 51129505521691)) (node (lf 69823216705583) (lf 8486430111093989425198) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563297027211302) (lf 1022435875822960708) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178785) (lf 127555966140436) (lf 3178785) (lf 3178785))) (node (node (lf 15637749927) (lf 963869282075574300) (lf 1153049062854688862) (lf 15637749927)) (node (lf 1663051) (lf 8855401038958056620110) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 5903651734897633214476) (lf 8389501029) (lf 8389501029)) (node (lf 3211601) (lf 1153042460952985622) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 8117360110635189665818) (lf 1204357)) (node (lf 11745452171) (lf 1080976068271767580) (lf 11745452171) (lf 11745452171)) (node (lf 51132458639373) (lf 1080990361923141732) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927727) (lf 8560009903114404757516) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 98965106622492) (lf 140750106132512) (lf 11476787339)) (node (lf 7583703081) (lf 12080414772) (lf 7583703081) (lf 7583703081)) (node (lf 16443482329) (lf 1022401787874983958) (lf 16443482329) (lf 16443482329)) (node (lf 8389566517) (lf 1153003977508569102) (lf 8389566517) (lf 8389566517))) (node (node (lf 29139004465171) (lf 1080958477495304236) (lf 891816092124102704) (lf 29139004465171)) (node (lf 1107989974287270054) (lf 783720899202629676) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16980353229) (lf 124805710479398) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 1044919782924828692) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11476967587) (lf 8926462042) (lf 127555966140496) (lf 11476967587)) (node (lf 14161600707) (lf 9298239972726016966702) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227497) (lf 1022439175968505948) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522861) (lf 1044956066809085972) (lf 3522861) (lf 3522861)))) (node (node (node (lf 565253) (lf 3457387) (lf 8191210137324945391642) (lf 565253)) (node (lf 103915460059277) (lf 131948912263196) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 1022408384273760268) (lf 1695823) (lf 1695823)) (node (lf 62129722499121) (lf 7010591487311040937996) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 918813498284261508) (lf 12080021509) (lf 8560181050895361425440) (lf 918813498284261508)) (node (lf 1466419) (lf 113263388508236) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1022413882771505178) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023655) (lf 1153012773601722382) (lf 2023655) (lf 2023655))) (node (node (lf 3825410071) (lf 1144009971790233646) (lf 1153029268558086192) (lf 3825410071)) (node (lf 11585104751532957909034) (lf 963864884968865836) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17248805081) (lf 140752723509296) (lf 17248805081) (lf 17248805081)) (node (lf 3293449) (lf 990882084149297172) (lf 3293449) (lf 3293449))) (node (node (lf 810742502202318980) (lf 1135033558861054054) (lf 1153042463637340222) (lf 810742502202318980)) (node (lf 98531217821735768226848774) (lf 1144013269855141940) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893003) (lf 639588118269378572) (lf 893003) (lf 893003)) (node (lf 3473723) (lf 8560009908611962896406) (lf 3473723) (lf 3473723)))) (node (node (node (lf 204817) (lf 3408249) (lf 1153049058291286042) (lf 204817)) (node (lf 1433647) (lf 139646433427484) (lf 1433647) (lf 1433647)) (node (lf 131406606491791) (lf 1022407284896333838) (lf 131406606491791) (lf 131406606491791)) (node (lf 1153054011597586608) (lf 8191210129628363997196) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 927837190347636870) (lf 1089626) (lf 846773497975144484) (lf 927837190347636870)) (node (lf 31339638579237) (lf 139651802185806) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571222) (lf 1022413883174158368) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 1153029266276384782) (lf 2072701) (lf 2072701))) (node (node (lf 50029725442059) (lf 102262634921989) (lf 1044938479991849016) (lf 50029725442059)) (node (lf 139100906021045) (lf 8486313017503677579310) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859779) (lf 124809335242844) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 855785088431357972) (lf 3277077) (lf 3277077))) (node (node (lf 3288670247) (lf 15435874332) (lf 1153042464174211142) (lf 3288670247)) (node (lf 5436416069) (lf 1035940071327170636) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 990868890009632780) (lf 1958091) (lf 1958091)) (node (lf 3162439) (lf 1153022669743390742) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384593) (lf 3408255) (lf 846777895753285664) (lf 1384593)) (node (lf 131403519221903) (lf 102266258800686) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716465226540187664) (lf 124805710135316) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007219) (lf 1153049057351761932) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 16912449541) (lf 1153018272770555942) (lf 11879456909)) (node (lf 1098981675520925860) (lf 983140) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 52233044189211) (lf 1022408385884373028) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902529086) (lf 103364159520788) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143888187405) (lf 963883579015348302) (lf 8191345261806441168952) (lf 18143888187405)) (node (lf 140200551866543) (lf 8486466139891008454702) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143297191) (lf 140752723673156) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326241) (lf 990896377800671252) (lf 3326241) (lf 3326241))) (node (node (lf 12416589993) (lf 1080962874132037660) (lf 12416589993) (lf 12416589993)) (node (lf 6107521091) (lf 113257751461966) (lf 6107521091) (lf 6107521091)) (node (lf 8389500973) (lf 7231817308207136849932) (lf 8389500973) (lf 8389500973)) (node (lf 3359063) (lf 846764701210902554) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90119) (lf 3277145) (lf 8191075029336124031002) (lf 90119)) (node (lf 3959791659) (lf 102260621656092) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 9371981930616901648462) (lf 13893198019) (lf 13893198019)) (node (lf 16980484301) (lf 8191048000041778364428) (lf 16980484301) (lf 16980484301))) (node (node (lf 7379454317793767374980) (lf 1105925) (lf 8117396142730743578656) (lf 7379454317793767374980)) (node (lf 8781505959783715651726) (lf 11677761582) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107586627) (lf 124807723646996) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 103363622633486) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 17046741118) (lf 8560280133385698639910) (lf 1812111379)) (node (lf 16577454265) (lf 138553901154406) (lf 16577454265) (lf 16577454265)) (node (lf 104576584825607806998102042) (lf 1022425978070679588) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358953183) (lf 140747554865172) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10478164982626875817996) (lf 1135020364721520718) (lf 104466221760574) (lf 10478164982626875817996)) (node (lf 4228259873) (lf 95665565417518) (lf 4228259873) (lf 4228259873)) (node (lf 9076870067985174806694) (lf 1044959921408114758) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162407) (lf 999907975236206612) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3375461) (lf 7010591495007622332442) (lf 1335431)) (node (lf 26941055131685) (lf 113255738097692) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 139646433427556) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734831) (lf 1153012773467504652) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155085) (lf 131950321729564) (lf 1153025968949411872) (lf 1155085)) (node (lf 132503030849709) (lf 139650057355316) (lf 132503030849709) (lf 132503030849709)) (node (lf 134155184308434) (lf 124807187447830) (lf 134155184308434) (lf 134155184308434)) (node (lf 2023543) (lf 6789122473134578204686) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331460) (lf 837765197128482862) (lf 1044938479454978096) (lf 10182836931263069331460)) (node (lf 1515577) (lf 9371729710346070769708) (lf 1515577) (lf 1515577)) (node (lf 69825364418639) (lf 124807187660848) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162371) (lf 855771894291628052) (lf 3162371) (lf 3162371))) (node (node (lf 55528357404707) (lf 131950321729636) (lf 999920076172542044) (lf 55528357404707)) (node (lf 11953940561512800755716) (lf 918833288083767348) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 132506789404873) (lf 140752723886174) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391797) (lf 5903651740395191353366) (lf 3391797) (lf 3391797)))) (node (node (node (lf 122887) (lf 3441009) (lf 990876586591518746) (lf 122887)) (node (lf 130304812916909) (lf 131948912345116) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232238784527) (lf 1022425976460066828) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312604388730732592) (lf 8560117989505461846028) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9961448974183116652550) (lf 12483354682) (lf 1044923081460154400) (lf 9961448974183116652550)) (node (lf 3959840787) (lf 131955086458956) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881943) (lf 124804905173018) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164280) (lf 1153018271159943182) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825475609) (lf 98964972798004) (lf 140749300170800) (lf 3825475609)) (node (lf 105016045559987) (lf 1144008871808630828) (lf 105016045559987) (lf 105016045559987)) (node (lf 17248788641) (lf 1022425979412856888) (lf 17248788641) (lf 17248788641)) (node (lf 3293453) (lf 828759092217905172) (lf 3293453) (lf 3293453))) (node (node (lf 10847144907794660253702) (lf 139646903238776) (lf 1044942872669454404) (lf 10847144907794660253702)) (node (lf 127008023109831) (lf 927843785873408058) (lf 127008023109831) (lf 127008023109831)) (node (lf 811083) (lf 693631310173995020) (lf 811083) (lf 811083)) (node (lf 3375425) (lf 846773497035620374) (lf 3375425) (lf 3375425)))) (node (node (node (lf 598057) (lf 3187075) (lf 6494001599448057430048) (lf 598057)) (node (lf 26941189316623) (lf 112161729380396) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978770998018190) (lf 78071970005006) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 974947) (lf 1153030365653811212) (lf 974947) (lf 974947))) (node (node (lf 5435957263) (lf 1106020) (lf 8117396144929766834212) (lf 5435957263)) (node (lf 11363716797751741415444) (lf 14362280022) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 66526426882121) (lf 1022424878290599968) (lf 66526426882121) (lf 66526426882121)) (node (lf 14020088513050675347548) (lf 999877188910710798) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10403070090) (lf 963882479369502796) (lf 7969849224932702535736) (lf 10403070090)) (node (lf 138551150198964) (lf 8855274920576303972398) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678058756990325784612) (lf 17181925564) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227927) (lf 1044936275599491092) (lf 3227927) (lf 3227927))) (node (node (lf 7046766629) (lf 1144008871808172060) (lf 140752253059152) (lf 7046766629)) (node (lf 7047159881) (lf 8855473095452583051340) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 6493929530858903093260) (lf 1663147) (lf 1663147)) (node (lf 3342663) (lf 1044938477710147606) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 8117315074638915878938) (lf 286731)) (node (lf 90067113590792198824411146) (lf 1135009369000722460) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1135024762163773526) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 6789122472035066576908) (lf 1957999) (lf 1957999))) (node (node (lf 1812062219) (lf 229381) (lf 855787294031331360) (lf 1812062219)) (node (lf 3288719405) (lf 138550143057966) (lf 3288719405) (lf 3288719405)) (node (lf 1728659) (lf 124809065988116) (lf 1728659) (lf 1728659)) (node (lf 1728691) (lf 1044913185855012878) (lf 1728691) (lf 1728691))) (node (node (lf 3422773267) (lf 810742499852582956) (lf 828759093828583472) (lf 3422773267)) (node (lf 12819259559) (lf 139654083887216) (lf 12819259559) (lf 12819259559)) (node (lf 68725718605853) (lf 1130524463755657252) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304358756543) (lf 103364427989012) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2214830097) (lf 1035945570965700694) (lf 140750643232836) (lf 2214830097)) (node (lf 175926021586976) (lf 95665565499438) (lf 175926021586976) (lf 175926021586976)) (node (lf 57731273498665) (lf 138003473989712) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309863) (lf 122052099571732) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3539301) (lf 1153022670011826202) (lf 1335443)) (node (lf 11068532859376786292748) (lf 1135020364117164060) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306960629901) (lf 9372081023002843512934) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 792710505600253964) (lf 16040911055) (lf 16040911055))) (node (node (lf 80999653353768227677749252) (lf 139646903238684) (lf 8117450185926272122912) (lf 80999653353768227677749252)) (node (lf 132503030833297) (lf 12482986042) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 1022435872735952918) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 8117288046444081840142) (lf 8523800679) (lf 8523800679))) (node (node (lf 1252047977019793414) (lf 95666437832750) (lf 8117423173124600873008) (lf 1252047977019793414)) (node (lf 8120639513) (lf 7896125292435443646508) (lf 8120639513) (lf 8120639513)) (node (lf 17114587351) (lf 1022425978875985968) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 990879885126008852) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 138547391594596) (lf 140753059151976) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 927840487338524724) (lf 1630279) (lf 1630279)) (node (lf 1080992019110232232) (lf 5534662810227242549260) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3178809) (lf 6493974572352735019030) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1171591) (lf 3539313) (lf 8191327230915257237530) (lf 1171591)) (node (lf 130304812884109) (lf 126451891093532) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465358) (lf 1022439170599796748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347121) (lf 972880883000999948) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 113809185431691) (lf 13825515598) (lf 8191345248612301635616) (lf 113809185431691)) (node (lf 12148170899) (lf 117661569302606) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631447) (lf 1022439171539320858) (lf 122609976631447) (lf 122609976631447)) (node (lf 1024123) (lf 8560117990604973473806) (lf 1024123) (lf 1024123))) (node (node (lf 12416393367) (lf 98964099989511) (lf 8560280138883256778800) (lf 12416393367)) (node (lf 103916399583387) (lf 9372026947921477763116) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153043565163249824) (lf 1022438074040942648) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3244303) (lf 96762392346644) (lf 3244303) (lf 3244303))) (node (node (lf 11745419427) (lf 12080021532) (lf 1153049061109858372) (lf 11745419427)) (node (lf 8486466157489772093574) (lf 9372026955618059157562) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 828739301008375820) (lf 1958125) (lf 1958125)) (node (lf 3522881) (lf 8560081966206000955414) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1384583) (lf 3416479) (lf 7305703374689027883040) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 11543543852) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434513) (lf 1044959917650018318) (lf 62127843434513) (lf 62127843434513)) (node (lf 811059) (lf 8117540246923703418892) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 16107044869) (lf 140750106165284) (lf 3288604689)) (node (lf 103916265447589) (lf 15435874394) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691900403601495359512) (lf 1022438072430329888) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 139104127525053) (lf 8191345238716696985614) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 102264984453258) (lf 112156897542151) (lf 1153025970560024632) (lf 102264984453258)) (node (lf 4228341807) (lf 918829988206706734) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798918) (lf 1044959920871243838) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195163) (lf 118759872987156) (lf 3195163) (lf 3195163))) (node (node (lf 11342766245) (lf 1135002771930857500) (lf 1153049062452035672) (lf 11342766245)) (node (lf 14564270277) (lf 1144026463994839116) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 8191029985643268849676) (lf 8389533805) (lf 8389533805)) (node (lf 3440975) (lf 891795194960723990) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 548899) (lf 3178845) (lf 7010555466210603302938) (lf 548899)) (node (lf 11611234443) (lf 112156226453532) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 138546787582042) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 720652911562194956) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 95666437472284) (lf 990895282852692000) (lf 11476770955)) (node (lf 7583703087) (lf 113261777895476) (lf 7583703087) (lf 7583703087)) (node (lf 14564352197) (lf 127558583386132) (lf 14564352197) (lf 14564352197)) (node (lf 8121131109) (lf 675618014800035854) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013756563) (lf 94566926204972) (lf 8560118009296671146032) (lf 12013756563)) (node (lf 16577454231) (lf 6641611587432091074604) (lf 16577454231) (lf 16577454231)) (node (lf 1810637) (lf 1022424878693253158) (lf 1810637) (lf 1810637)) (node (lf 9445881521099734106302) (lf 972862187813158932) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2886000675) (lf 8926298202) (lf 140750777450566) (lf 2886000675)) (node (lf 13356277955) (lf 1035923579860729902) (lf 13356277955) (lf 13356277955)) (node (lf 66527500754985) (lf 1022439175700070488) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391789) (lf 999917870841004052) (lf 3391789) (lf 3391789)))) (node (node (node (lf 106501) (lf 3457383) (lf 999902481704796186) (lf 106501)) (node (lf 97318390292621) (lf 1144031961552699420) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097464460) (lf 1022401787203895308) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040714415) (lf 8560081960708442816524) (lf 16040714415) (lf 16040714415))) (node (node (lf 112711552835723) (lf 11678031918) (lf 891800692518862880) (lf 112711552835723)) (node (lf 1080961229026328720) (lf 12483231802) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 65426915254343) (lf 1022405086678351898) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783959) (lf 1153011674090078222) (lf 17114783959) (lf 17114783959))) (node (node (lf 1253401) (lf 95666438078510) (lf 882802289357127728) (lf 1253401)) (node (lf 101716906541208) (lf 9298077842039919706156) (lf 101716906541208) (lf 101716906541208)) (node (lf 14967087321) (lf 1130524464560963632) (lf 14967087321) (lf 14967087321)) (node (lf 3211529) (lf 792723697592205332) (lf 3211529) (lf 3211529))) (node (node (lf 774711505958748292) (lf 126451891093509) (lf 1153040264614051902) (lf 774711505958748292)) (node (lf 56630687948871) (lf 1035926877187637300) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 6789041407241773760524) (lf 909421) (lf 909421)) (node (lf 3359035) (lf 7969714098252183502870) (lf 3359035) (lf 3359035)))) (node (node (node (lf 204807) (lf 3539315) (lf 1153042461221421082) (lf 204807)) (node (lf 8707709976289488486540) (lf 1135039055815114780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439694991) (lf 1022399588314824718) (lf 122609439694991) (lf 122609439694991)) (node (lf 1085498367919587504) (lf 855760900383555596) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 927820697673220230) (lf 14362386518) (lf 1153043561135718432) (lf 927820697673220230)) (node (lf 12550824099) (lf 131955220676686) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 140754333941786) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 140750105985038) (lf 2072827) (lf 2072827))) (node (node (lf 14564139161) (lf 102263507599418) (lf 882808893406216248) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 7896017207143898185774) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827491) (lf 124807321976894) (lf 827491) (lf 827491)) (node (lf 3178773) (lf 1044931877552914452) (lf 3178773) (lf 3178773))) (node (node (lf 8486285992611741450374) (lf 14362001436) (lf 1044943972181082182) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 112158239834188) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 891789696731086860) (lf 1941675) (lf 1941675)) (node (lf 3227973) (lf 7969822184643240591382) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384581) (lf 3539325) (lf 8191147090228696973344) (lf 1384581)) (node (lf 97318524477583) (lf 138550008840236) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396576851988690042896) (lf 124804904730644) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056437) (lf 8560280119092047478796) (lf 2056437) (lf 2056437))) (node (node (lf 10805715087) (lf 983045) (lf 6789194543922755797030) (lf 10805715087)) (node (lf 1098981675520925874) (lf 17046683738) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14564384921) (lf 1044959918857977888) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 1153049057485979662) (lf 2089087) (lf 2089087))) (node (node (lf 15944730714125) (lf 112158239719431) (lf 140749837041720) (lf 15944730714125)) (node (lf 1432213954964701230) (lf 9298086850338686091310) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 131407277777063) (lf 1022438074846249028) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211553) (lf 17181409300) (lf 3211553) (lf 3211553))) (node (node (lf 11879653541) (lf 98962086723612) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 963883578008715342) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 6493947545257412608012) (lf 7315693645) (lf 7315693645)) (node (lf 3244369) (lf 1153049058022850582) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 8191147086930162090010) (lf 1335429)) (node (lf 12550758563) (lf 112158239719452) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947140) (lf 126451891093604) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735119) (lf 1153009474932572172) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 112159112134684) (lf 855771895499833376) (lf 13624270987)) (node (lf 7583703057) (lf 126455917625396) (lf 7583703057) (lf 7583703057)) (node (lf 16443449541) (lf 1022405086409916438) (lf 16443449541) (lf 16443449541)) (node (lf 7852564533) (lf 846761401870663694) (lf 7852564533) (lf 7852564533))) (node (node (lf 29139004497941) (lf 94566926450732) (lf 103365904826416) (lf 29139004497941)) (node (lf 1107989974287270038) (lf 8486285994806401679404) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1826911) (lf 1022435873809694758) (lf 1826911) (lf 1826911)) (node (lf 17249067261) (lf 140747823333396) (lf 17249067261) (lf 17249067261))) (node (node (lf 12013838499) (lf 138547391594586) (lf 17181409360) (lf 12013838499)) (node (lf 14161633475) (lf 9372026949020989390894) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 1130525567025397852) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359023) (lf 140752253059092) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1155205) (lf 3539307) (lf 8560145018799807512602) (lf 1155205)) (node (lf 103915728511141) (lf 8053800988) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523139655) (lf 1022413881831981068) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129454063665) (lf 828739302619283468) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 918828891447050372) (lf 12080685108) (lf 1153030366995988512) (lf 918828891447050372)) (node (lf 3959857203) (lf 117661435084876) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 1022418280818081818) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023639) (lf 6789194530728616263694) (lf 2023639) (lf 2023639))) (node (node (lf 5972893719) (lf 837768495663366196) (lf 1153030368069730352) (lf 5972893719)) (node (lf 11585104751532957909018) (lf 1080958476085837868) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967054497) (lf 140754334122032) (lf 14967054497) (lf 14967054497)) (node (lf 3326217) (lf 1044925280483049492) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 1135039056419192944) (lf 1153043563148984382) (lf 1368103)) (node (lf 118211393167559) (lf 8855473082258443518004) (lf 118211393167559) (lf 118211393167559)) (node (lf 892971) (lf 8117206980551277395980) (lf 892971) (lf 892971)) (node (lf 3506491) (lf 1153009475603660822) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335889) (lf 3424633) (lf 6493992592248802672672) (lf 335889)) (node (lf 26941189349415) (lf 1144052852273938460) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071978770998051014) (lf 1022408384407977998) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974965) (lf 1153025967607234572) (lf 974965) (lf 974965))) (node (node (lf 1187857) (lf 737287) (lf 7010555471708161441828) (lf 1187857)) (node (lf 31339638464533) (lf 14362034262) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 1022418281220735008) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347548) (lf 7969885230639977381902) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 50031738724379) (lf 102263507845178) (lf 140750106329144) (lf 50031738724379)) (node (lf 139100906021037) (lf 9371756733043346669614) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859747) (lf 138003474776156) (lf 1859747) (lf 1859747)) (node (lf 3293461) (lf 101160438923284) (lf 3293461) (lf 3293461))) (node (node (lf 3825541159) (lf 16107044892) (lf 1153043563685855302) (lf 3825541159)) (node (lf 5973286981) (lf 1080976068271964236) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 999876089398591500) (lf 1958059) (lf 1958059)) (node (lf 3211591) (lf 891816090379272214) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646737) (lf 3441023) (lf 7010591498306157215776) (lf 1646737)) (node (lf 105015105872015) (lf 112161863598126) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716465226405969936) (lf 96763667415060) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056439) (lf 693632409685622798) (lf 2056439) (lf 2056439))) (node (node (lf 11879587985) (lf 16912523388) (lf 8560118003799113007142) (lf 11879587985)) (node (lf 12819308723) (lf 16912449636) (lf 12819308723) (lf 12819308723)) (node (lf 104576584825608357357961290) (lf 1022413883442593828) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902398014) (lf 855766396733407252) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 51129505521685) (lf 113256409186309) (lf 8560280143281303289912) (lf 51129505521685)) (node (lf 17114325167) (lf 963865985822670894) (lf 17114325167) (lf 17114325167)) (node (lf 135805189808295) (lf 124807857963078) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178789) (lf 999903577189629972) (lf 3178789) (lf 3178789))) (node (node (lf 15637815465) (lf 1144013269854748700) (lf 15637815465) (lf 15637815465)) (node (lf 6107521035) (lf 1135020364117262414) (lf 6107521035) (lf 6107521035)) (node (lf 7315497005) (lf 7305604284502109274124) (lf 7315497005) (lf 7315497005)) (node (lf 3424599) (lf 7010483408616565243930) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p37075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x214c339497d888a12e44be533983224ce43b3480390061d664348758a6c70f7c2785361a6a61cda93dc10502591d0693d8740a6bf0dcc5b5535d80a2014c192535b8d3e215643088550ce51e9e43787a6900b216440253598eea4d5e433874aa67321643bc4c0fa6ae4ce460753578a46149c5ff53558fea4d4e4348740a6a305549a7c0ff010d4d361b6831ca69701440298320a6931e0439b53478d0e19dc253528380d24a0c40353458a2e10da9a1c06908fe4cfe99f8738a683201499fc8590fed4cf615780868e7701a439d8841100e13c24d9c9b11366021a99dd203071505ae0ab808682d305ac0148168a67314945fc5337854e4cd631582868f830d043e08506895b0c9418e8111029e04d2252c4a50cf612b2999c39d072e128a998c5fd0dc91f063e087d110294cbe36c86b50c5a1c5a948c6d725211ffe43087fea4771b540af850d24754cb63e887c0906f212c41b532b851e09ba43cc8790f6e1bf636886fd0cd60cf2994d23510d54c9e321828d05054a662ac9298a64b1abc30c86faa64703e406b5321876e15ba95ed23d25794c7e2c586429e2305d40bf8f10a63b16b498dc1fd066d4c662698324a62f0a3c1c75315880210c2989c3f1010d1db6433876ca6234a0c034530f83f616ca3d9c8210f654c3624184bea5f713cc97d471b8db60df438d530b8af616c2399c7330f294c263018652a60f203437d53058c261bea41ec83d0b994c0e3138714a6031adc38a486d876e477a396c72d10d94a4e2358644901b143c369887910fa1ccc396886b101a4a4c2de86e4a5ff05d41c752ab8da60fe42fd92aaa5fb086c2f452fb8916137297cc67d0d1e129a97bc6db04360df431a83510d0a1c72405c87b10154af636985030a02170c95e47018da21c0297ac3c723f54bce436886f0f9148f6367887910fa1ccc396886b101a48f290cc6db24314bc635084a6a5df123424780348f3f4a243cf42b783fe0ac2159c2b700fa0aca976c6db06f647da975c6db06f61c72974c4f309b54b9e302836a89c31afc19244db89c21a0c26d52e58c5217a2971c409080e00d236fc6d10dbe4b8695092df8da21abc30c86fc8aeb15642ba52dd8ab618bc1e386bb0b0d4b6e20092aca5b30dfc38b52d78ab6157c0eb48398e6620e42e652d58dce204e2e6886b10f620e2397c72f10254b4e2fd850b25a3149436892cf0dbe21ac399880b10f248a2967c52507f6187c368865f0cc61bec91984fea59b21bc4064403880a100c01a5233a4662032965c40b259300c40b3439f81460e7c08c8034a58f0d7c3048252a58b09d415c52c38536190a960c58b0ae14afe94e887ea57b19a437d52bb8aba157c01a52b98d62149c37d52b790e61fae42587eaa56b17cc23583f7015a108a959c643256321b44378844a55f480442152ad8c164982955c87d0e5a203443c873310d6142c36f866309fd4aa630992a78da21bf2952c29b0c894a8e10d8286a5434a2443c529f8e6621ac37052958da24a5294ec86110694a6e104826c907720ec2e65299876e15d294bc0fd05714a561028373051e1c0c943826ca5271b4c28784ff0cc61b8a37dc6d10df54a4628c86a10de14a3e0ab8336a51b082414b826ca517202c944c87b10d51e8642587a0a50f1e844258880a50b037406d802900f604d2941c8410e754a0616a8691022a0c7a93fc397079509e6029857704f2075a17ec04103de066c0dc42f385e619f417e40bb807e091405d527d8eb249ee4348776a4f30b2c1a852778d7e04d28fdc6bd23f549d62a08658a17349d485c83d7218149d61ec83e3216d15f62ad857d0bd149ce0cd81b6a4e31a9417b526f80aa0e6c20083c8a4db014c108821303ad499693290b307ba431a854d0a907ae0f5485550a9a16e0f74854526b8c0616ba934cce907ae33aa933c45307360f22932c3e507c242aa8fcd1f924c60f341cb8430a4c70fa421851f988a647e2930c6db042a17a292fc62f24bb10042f44001802200041d1525b83d6079c82f525980a607cc043525782a6064a92ac05507da021a929d0d90c7e4322928c2450575493e08c8166a49b156c36c86b50d21492e1259242a493490c05e92478c16094a922c0fb0325490e01f80ba8f0321a43c052418022001c000806907721cd43eec8670fb948fe367923f0a060cfc40586650e6621ac373523f8d9e1edc3df87330e5e21ac409923d8a02140c33185bd0dcd48ee1a186710a0948e62dc86e7246f21ac39987b710a20cf42e486728b7316e42df8673067a215443087baa46b21ec3db52338e5a21f290bc5570d3e17e490b523185960bea917c76710b21d3a916c6bf0d2148ae146822ea4531b4430f83fb0df619a427f5227840e0d023e7c885071e1cc639887cea44b0b4434852238dca16fc19e52218d3a17f4370521f8db60b441a85213867e1994909521d90fa1ee643787b8a4370afc19e521985a2086c1a85217835615a290ac32b0719484e1a085bf0dc148461f885b2a41f1b44405880d0e661cb4435887d0dbe16dc37d520d8e96219c3f9520b8da2188410286fd0b9a21f441dc86f1075482634a85fb0dc1481e34c832b0d914816147862106e60e2c37e92038f8e480643d8878a3ff1a8437a51fd815a061a8fdc55b0c6207542c351f987360f428fbc6b90e3916b603d8081057516ae2d580850b59) (ReplayFast.packedGroup 6 0x4a2631987148fdf1fbc942c7ff097949ee07c80daa4a3081441144618bba1182924c397079948ee02693e4a47301349f152298d9e4db23e0c6d50f81489e3679238a4471b3c911409d809e027290dc2d52779484e1fc923a895b4d7425645bb807e49222dcc5bb0b7148163679212a3f31b44902487b8d664c82437c621252921a602a91f890cf149491448618ab24f5a42fc6d925b121660bf93c290af1b6c9c448518daa486a425c04924f521262ac937084eb014c13a484183fa4d3a41fc6d1251120f636a922690631b3c998482b80a24a12414c0fd24a115ce2ac857286831b541a045638aae158a090c039024115be2ac856e835f00ec0d741ad807606b21d2c03d07490e8e01e83a2816700dc05940af806e02ba058c037016102d601b80b4825b0124096412f809204ba095c0490255049601c8124818f011c06340cb808e032a066c0470199070e02581c2838b012c0e241c180960702093c039024d0e9e01e83a6838f012c0e341238072048a1ddc04d07750ee602683b8877b01341de46ff8da21bfa2b8c5590ae11e5e4378796904b21bc414473d90f61cf23fec87b10611fe643d87fc8fb321043ec478d90821e323c1c8410f051d1642087448ea321043a847e390821fe23f0c8410fc51ca642c87288faf21643eb478b90b21e2a3b3c8590ecd1d6e42c875a8fa321643f047ad8fa21eb23cec7d10f391fb641287ec8ee720943b94823909620f2410c84b10912076430885e8f5321843d4480990c220aa3e2c7c510451fee3e2881c8fb71f143ed47e78f8a20223eac7c50ff51f0e3e287e68f4720843e1479390421e8a3c7c8210f1d1e1641087848f0f21a43ea476f90d21dba107c867041d1c9e43387268e7f219c3c3467390ae19ca39ec8510ce5173641f85cc841f1e4c10740698e7e01a239bc73d00d11cd639b80688e571cd403440198e560062394c72900314b06308855925810cf636a833c868b1b541a2433f8daa0cfa1a1c6d506851b9e36786e68dcb1b3c37252098d9e4822381c6d10e05140e36985028a0f1b4c28344ff8da613fa280c6d30a01141636985048acb155c2b245678aae159a2b4c5570ad14f5602793d4a79718149e553838db24e0a991c04f26454df62ad937ca7cf180c9d153b18c064ec299bc211266d4c0e36c93028e3718d438d53018db24c0293bc05124ed09e60f88278817703f405d51ff8dae47fa93fc05524fd4b1e10a92c6a573187c95c52798db649e2933c05524cd49ce0f7927283af014c0eb43cd80aa0f321e8c05507a10f2e02a83ca879301541e443cf80aa0f3a38cc6d90e311c5e36c87168e2b1b6438a471d8db21c728fbc6d923ed06de02081b686b31b6c1ac46f38dae1bca05fc03f017d02f601f80bc8347157c0d140d9809e036206ec04f01b9161e2ad8586826b014409a40db809e036a06ac04f01a9035e02780d6818300fc06045858ab616122c1c55b0b0516062ad8580836b01040da41bd808206f20dcc041037106ee02081ba875b010c1d643518db60d421a9c6db06a50d5636d835486af1b6c1ab52218d9e488237ac6d70de91bc636b86f098371b3c60d40278082009a9cac60527294b5e02992d68e4f1c9c00c53e581e64f8e1eb936e813b035404e809f0bd12d365a6829705362c925a6cb9d051e2d329f0c3cd0aba0e7434853df8922124c01a53dd8bc6178405292baa7b742748af838922514f66018802908154f5e30c8570a7ab027c06b53d384360de414353d1809e014c14253cf8bf206ac1164c1b8da61b4460d53cd8abe178c0dc8254a7970abc9d151059db6099c88253c9a15e158483153c7891612a29e2ce5b1efa05f485153c382e205f470253c18c524efe2008464a77b4d74017811103ae0c929ddd3bb02fe06046ef53bb9f3605f473a402780de009c0dc4e139c263c9c0c190a29f0f3e3c74684451f0d4ee6011802502cd4a7e367929ea76f480441353b5841221e61ba86210f6f1b3c43c47338e661eda9d9c69b0bea1b8636786e08f37212c3cd53b1807e010c21d53af82ee32da9d6c69b0bea4b829d5cff91e4205dc70653a9a4060e32371c6cf0dc5486e104921aa74f08d42f453a59e6a387c0bb900aa74718a432c52898906148c28048798dc24a2443c47f190961fc29d0c37306e2249a9cfc373116d4e7629186faa7374e6c70881771ff94e6e0b8817d1bf54a7e94f87b6a73321dc398838aa5c31b3c97086e08f3306ac3cc482d857e0b823d5c2e1105a212c3d5539786d20bea9cac03f00820a9c10882548f331a7c2ab85f9051e08142b2822d105621843cc5379851e4de29c9c5df0cb14e4634784a8a71f1b54104833d04de1e843de538d86ce09629c5c1db1a454d869b08068a71309cc13d8358a70f18ac10d837905154e16039807705614e0e3138716a70300fc02086550bbe09529bfc03f008637842b08dd4a6fb18942c15173a30a43ac2b09172a6f748d43e35379840a09b241ac83510c21fba9bbc2d106391d2e425882c8193011c433874b01914dd636c86db04f60e029b9c04701914dc630c856e8e73216439c80688efb1fec0c887c50ef94dbe23e933fa67e01a29a4c069269206b29b6c69b0bea155c17c81a50aca1b849b5c82b10c221c29b4c14f010d09d613a81d6a6cf20043b1c8670ec54d9641b8810a69f054c9a7485390de)) (q (ReplayFast.packedGroup 6 0x2202acfc5ef0dc956764128844a9fb53f443f559b8b3256662b295950d8d565e2cc8562ab2b209442e5593a4024a9aac8c8210c85563e90086faab1b4abc32054c784d60702937c3cd079249bca63558b822a044c3485589812603d492180bd2a320354ac3c4010c6e558aac2c6310505560e07b8192ab035604395443b820a0492219c43b0baa10ca214c42f085217a23bec0f10efa11daab0c3d5072a048cab083a2838715b40e147c381e21fdc23b843d2a311e462b681c3077a1f0c3c855818e7e070412e80d4aaff00dc076872a899315e426483ccaafb175c2f38436aaf705f40915579a6a602cc11281bcaaef041c0b88122aaeb0fc430183aca4d7150c32c525d87da15ec935925d0795119e1ca83a288c3118423355738c5a1c723edc7370f260a823a4c3a30fb61d22a5ac081296955c60958013038155be35c8718aadb0fb41e7556b8c664efaab4c6750d06129aab3c5cf0bba10daab2c6b92511558e305948eaac31f6c3b0555f8f8e0e32aaec63f23e9556e39f81c08193023c06452b38bde4acaaacc3db0e71555e2f795558d3a1b82aa9c6bd0c6207542c155518726190c41087ccaa9f17542f382528d0b182435186f48647079401d8049027a4c4218dc3230d0a0c6aaa6c2012935552e0a281052a9312e4096405d832a017402f878f0f661e140e29547866216340d75545892e127c3484117822e1a42aa1c1050245550609194c9109554fe164869080c301940308067035a1e143af87472a7b0484a9dc00d015d54d60328061001e004ca9a55398af216c2180c30d06021a42a9bc3130d2154d60579533a96e048aa98c10702ee048a40fc751103d54be04a80bcaa5b02840b3552b838a54a639f877eaa4f1d5c39f81c4aa4b022c9b980b12a474d4c3a6552182425324096551f85aa00d2a8ec08b019553aea75874eaa371e3c0e35519812603d406b46fda40248d437e55178f921f1c3dc92010df9545634686810641544e36a951110461ef444086fcaa23199c337950fa54e543690e833caa1707dc0dc52b3a5661b9aa84d2e3298d541e0fc81b6aa0b1d3ca81c767025954060ca81c50ad616c2989c0432625005698880690ed21f0c0968015077153fe1f180f126dd53f640e86c6a9f7148ca2854f98d4a4bbc25454f78b6e4a9aa7ad36b0ac553ce335833ca9e303940719070a9df023c9b954ed81e2039c75254eb8ece04aa79dc039007a00ec79d447b83ba071a23ac47500c211eaa74c6bd0b0d539e31082090f6d53961f18d92a9c70fc42d854e181f209ec9ba809ca7bf4f7c26e52bf8d5e4b7c95f8848a9bf1a3c26e54dd841209ba924c3e92491536e40e887ea9b306540d654d7848206daa6ac27b01f20ac259ec5f50bfa2cf2a69c02d248548b636d82d1245906260568188a9670b44a5954d1a5421b8aa67c0fb0181533607b80daa9970484a64c7590ec9531e31785e8a98b02540b354c38136059aa60c0f5018152fe3d482e2a97b0b4418f54bb83ce4c42a5cc6950dc55286168837b2942528aa5bc7450eb952d603d82b8a9670de4a58c21b06b152be1fc8424a9574c44a5544eda6ce13b23b8c80b0ee152b635486fea957201c27654a983aa0c929aac0ed08fe4d5405954a78bf61b92a52c1110269486e90d81d70056059aa51c6b906f61c5aa50c5df06b10b9e0d282e6a9071aa4a41549f8d4a1a42a4ec62f0d760f1c2c0549b87e616d2a4cc1ab0d3e1592a4bc6210e01217e35c863510bd52563558854a927084412b549184220a1aa47c2110bd152362fa85fd1689522e31a837d0e3952261fd862308a10e461498390a90f0d343485485a5c617a2a41c6e729034a8437f547f880251163179444a8fb1a7437353c38bf64f0aa3dc69d241e4af2928c62324a151e62c48582a8ef1a7437154758e721d3aa39d28b26d951c62f38256a8df01fc1d6546d8916129aa35c3a9094551a61ad8256a8cf0b2c17b5465869605a2a31c24d0bd1518620b8186a8bf1d6439a545d86ba1bd2a2dc6370bd1516640e87baa8af0b2c3485455a67e11e2a29c72f11061bfaa28c6a90d2a50f2a27c5f50d361b9aa26c21524f1512e10f822125dd512604b9242a88f06c41295445878e117aa21c6b50c5a1c52a20c15b06b150fe2fe86e0a87b483c27f85bd0b861b9c95086faa87716dc37d5439a40213fc2e186faa86f16241d78580a86b4a84370419f833e06d2a19c397079150c63709329067d50be31686b507d60fcc2c0542d8c5a1ad42c38581285707d42da5429a19242fc2228eb4a84f044493b5425a59a13faa11c3af08bd50861d187db00d1507e34b8562a83b21ec362941b8ffa216aa0cd0cd217e12e47df5417864e0bd2a0ac09b01a9504e396885ca5ab0fdc96a54118a2e152aa07c6970b1a1b1aa06c2010b65502e40e880ea8131cdc3c781c0a80f146425354058c6a0a0c144821d01ad500e10d8350a8034f0c28153ff857e0cfa9fec09b01b94fee3c383a2a7f3145c2aa53f7825a1d8c39553f58c0e1bc29f9c09b26454fc604d80d6a7df100422f53ed83ea0a0a9f5c63526014fa62fd86e6a7cb4a2c37153e38d2a4f5e2fd850b26da4f0e94586e6a77b4ca41a053898c664c029b8c6070a3a1bc29b6c4830a164d3e1fc84fea66318cc2988714a5ab1b3c10492d4a6430fec27f52d987f2140a94ac1ff0b65) (q (ReplayFast.packedGroup 6 0xae2621cc4302fa3212985c3032921317e011806b017924e630489390cf256fa602c68b0cf212a25e0c04718bd227631f889c93f327e469d81dd1a4527e60f581e11a2913161f584c49273156c2ae836113f224e45e081572c6a1bb4391853d2c66586c19b81d903fa07cc60284f307993016b2085e10bb2117cb2180392a6e01346028cf72616364c69d814101de0f5c91dd3110ef60642602ca4f24760f6c9b38ceb0c7e30129b3c04d007205049b380ef2622041425d96458ed204b291dccdd02fe34d2602c4430072156c6028cdb1a2a050491d5537aa6e33a2b21c55b192e32346408c7d0c7e3224602c4430ada3012b20ccf31b3a3694527817f192958fe6738171198558f664484b918e958de5278daaac4b01f403d8336ac37020c0428336ab5731e465b8cef19ee05e4527558d8c7e34d2a9bcd831b0e293c0bf8c88a6cf3244626803f012a4d9c028811125754d9e63a8ccb82fe32c2648d367199605c4648536782fe05d463b4edd9b3a05d46674d558bda5632527c55b149d24e64fc83610c12054c49c81929a9f04fc02d49f98cf218244fc8bc10a9215143784bc18c122f049484bc3829a064a49cc07312712f06376894e977f04b49b384ea93f31824ad589f919be35542ad86ed1a9e16ac6a98bbf149f293cb128a458b2216645224bbf82fe320a4fcd63713f21c8cb0d49f9977e27e41b0838917821bb4a9b8c4d048a32040bf8edc978332646399537048a05f46294bbf93f20d842ad8cf918f21bb43918cef2a6e060c61c824b048a32cc66e8bbf17822eec2c58bc2977f156c675863f177216345df5537aa6e293ab1dc1732c7527e6b1b8dab2c6e0d8437687230e3e27e2b1dc0e9011a02bc3a0c741032158e60f8832093f3368467b855f192e05fc4fc8a55037207dc77649f98ab627f44fd89f913fe0e241c2861125be17b4ac856378ab658d439185aaac6b182494856338ab608042d88083066d3a762af8e9cac371824b0d47a5a46a1e92b18cd4b1a8a105c620562f805202f265cccbf19720b7c63b5537865654dab16c2fd2a2958ae09d812cac5301340248caaac4f36ac6cd86c31aa958962ad9623949a163452356218abe587e0fd81b8ac3b120c28044c58ab6157426283cc913b099c3ed489b913622740434899912e2264043561b8bb2194a9a5c6810d1a4d2a52acd13192e0b7c6a94a4f8ab629265248a550b16293ab0bc58b13b554de2ad89fd13f6162c4fc53cd90fa1ee419f530b929233da626d283189a05f4648528382fe06046194eed9aa60e2469d4edd99de353c1c48d349d6f07e412a4e9d83f206e2659ccdf19b20b7c63c4c7399f235541c48d3c858736146cb84b91965047608e82c305c52726222923a929f1a2c33c84a6929336840bf8c96927301f407f80fb279913b630986a9254d135e1f689c8862713b409640578092015c74e405ba50613aa02cc7e1100d015e02b804b1d7a0c24768804d1dc6135c2bd8ef705fa3adc02c805b1dd901660258ebd00ae0bf475b8c7118e6013477184d70afe15ec77b83132a8a016476e44d780ae012c75e804d1dc60c24768893909963bb417e84d71d6e016c77b49399da2012c75e804d1dc6492476e82fd1d6e135c77b80598ac201644a444d783ea0fb42d8405b8d86253c02cc2df1d21015e0258ebd009a3b8c6398c710d4a54dc352804b1d7a01347718c7318e2015c02c814f02a2585c7688eed0af61b0c77b40598d4a012c75e8c7318e20c5418c8309250204d202bc0570d4a012c75e804d1dc60144639831506320c4c76d93e103aa4cbc26b405780963af449c804d1dc60fb477b83eb1dda0b6c02b805b00b21b0c19887b50fce13c24e4c1f5261524e61848ed089af27241b9893889a3134426b8690aa6f134426b9536ac331ddc3ac8120ac2f020c1e6839d063254dab0ac19b03694dc63509370ac2703f4921561185a21af418f560f83720bf40fd8582ac1b182c12c55978d2e565ab05c60301f610dab04c0f72829581e2418506ac0b054c19b558fab1e216ab01c72d276558062ad86bb293d57fe254842b094d527e245949e8cbb1a84378465b8cba173c32d487b8ab221eaafec627294557ee0a68134abf34a2c28255f78dce4a2c99055f590424b0aaf9d43f25624b0aaf8c6e72bdf504c36252eb8c6614c497555ed8d724892af5c56f0d8a0ebc27284d8a13f41c484f83832105507630a85590b225072af4d4130d91579e31991f68ffb1ff443555e590e6208432043c7878e1aec26c539d8d624e72af1d4350df5578639686e0abbf166436255dd8c0e14748ff55db891648b292fc55b24bd57661d08562a44b1b6c91255d790fe207436255d5a65a221495342f58d4a0bd2ae9c6270e42528aaccc5f9065606acacc55d18b16184496155cfab2a1b12ae6c6c52b97506c2b755c9a54e171419e55c78d8e571640e8846ab870a6c11655c1865620b2961c5f3258556fe28c86f4ab7b180494855bb8d724c0aadcc627260156de41c8794ab6b536c95355b38a62510aad8c32b057e214c42e86c6ab5f0fc41d655ad8e464dc2ad5c723252156a630983712a254dee9bd838a909b1b6435c953e8fdb1fb442655a7840e0cf2ad2c589051a190aad1c6bd0d21568638f9290ab1b184c35485992b1a4a9aa0bc88110fe1d2c40e85650d8e0694a0b5591ab22) (ReplayFast.packedGroup 6 0x5a6c07d924302aa054c2dd82252242442416f81250eae1d743b1878329b243e4936857b2a964472b3ac025022240540b8817720da38ac0a6969a8fa701fc1e983ed07e60fc488e911f2242446c0a287d32ac23f1a3e9c3f322420fc488d83ed223a0e5488f83d300fe00a425c87d30fba59d4b77c43d088a5bdaab0c03905d600a46938d29022240540bb8e2b2b1202f4760840d2ac154e67a4803905d600a40128d271a525c3c7e38111202a5c1cb8c906d029a5c7ca9c817702f238ac891969b01f6562405e96fd07da3b04206911f22364474ab0c0e72d7554e67a4970f1f8e5c7cb8e971920da0534b8382eb020600a400e95392ca6446c06f9255223a447cab080ed081a5bbab8fc1452e115c76018804d0096447487c81332e370fb42bd83ccaa735c3c7e3971920da0534b838f4905d6040c0128d271a5254e4989911d01be0134b295719a23e5c3c7e38111202a3d24078817102825c5e081966eae0f349c69497072a724472b8ac77703215c4e081812aae2312bc096570dae1a1caab87cf490272040c01781b905b610ec3ab970d8ec604aaa7cc029004a007401794f8aa730fb40148025003a00bc97781b9059e1a94a9c8690ae1703b488f554982061d5c3b19548ae0f0f641ea91212e0e446ab84d6cf22415c1e1f9802f1a4e34a40dc82cf2a8a1af42d847d382720124175802907e2447c88d957f0fa638aab82c1712d0d5c060aa969a85d70bacb809703859e49c2b80c02f05d644240f290dd03b206e2ad1c02f03ae0b54ad145778aee075c31585b2ac3358640c8430d82ae5b2a175c2eb21ba076c87c81e7224e135cb67911d061a3f1c03380630206448425c8bbe861705dcb7342eb861a3f1c031810300620bac35e830b0d7e43e40f091272d9e4484b7f911d097204b43b287592e020b6c0928f48ae03076401781b8adff0fb41e642eb83b200bc6938d29091e0baab7ec1771c5603ecb79c42b0179207eb7d8e2a861b07646938d292de64424184830d103d5bceb7981df03ca43e417e90dcadf71034b7cc0fb01795bceb79811324e15bceb7981d91a4e34a418486bd103f43e440f81db21b95bceb79912703c207b487c830922115bce16d8f4900ce018c0ec810300525bcc2d856f781ae3b02b7ac675061a0bdab79c07f07da0fc488e911f223604943ae87d908ce5bc620684172ddf02f4715481f822a00bc175c2eb037114a6073844709fa4dcc40f8528addb03b420b80b0add7150489456e9883602c2b73c08d01615b560a096d48a671adc2999698ad8f1fdc3fa87d126a65b1cb3ac3d707714ce609d93390259590609c96752c815b9604580e126e55b8eac58134862f0c4418b8690adc30fac1e456cfad9e449429e9128adbf562476056d5820a59c2b69c41507455b3eb6996cf20da13ccb6a91230a86126c28b8f49223e446c07896df1c565b847e396a1202a05c4083966eadc341b4082966f02e24054a9781052dc2049416d962527b55b863ab87632c815b7604996dcadbf0f7420b817d142e1df42908a14adbb03d405e56d5ad9e41b4b6a96db81e2447ab6cc30705fe1a42b6ad6d92d9e41b4b6996d503215b66b6796d920d95b56b67906d2daa5b660bf8f48adaf07ec92a56d58eee1d6427996d309f63d240918103020a04d47e356c9a6a61e1cb6456d3ad9e41b40a08f48ada313f40bd89d89217242c4838086ad9f152489456cd897659dab65c201066d5b2620e818107465b1e00880b0aab30134aac56c5803a009404342f18036008c04342eb85e20bac34856c387ae110c23b5537a6a654dab60c41d01615afe1cc83acad7b003405856bb809a0e54a1056b9840216c2b5bc39724920f24b5ac62f0b0555de0a0957682db04640b656b3812e02642f456b1898e5a82b57c7390012048ab56c44726e558560f79614ad5711149b956a984ce031ab29c0392ca55a9e01c814507c6594ab52c24705655a8e35086f2ad430544a52569f93aa276429289e4ad3b03d4921569b807e03ec04347df87aa0e541dc83a30f0e1f7ab4cc6330e395a5e1b78850ad2b1a54370569386e2081c37e53898a664e22342c3610d09116e22a845b0bd109ce139827d0bd15a4608381792ac11f4e1e9807f0fa6119c20680bcad1f041c16f812084630204041857b0b6508ae11585bf04615a361f885b4ad1306543c787852d115a2e0ca804b0e6a1cdc3c0878f2d1306b414781c0ad0f04ec085933902555a1608381792d070514b40c1231007200c275567f899e045409a567d88b20f22b3dc1db032a06bab3cc45927e159de09c810502f25502b3ad4c9024559ce3f09311000a0ee2b38c17f2cdf064493e8122acdb0fa422c9432acd7023c0634e4b9c760e147254d57870a355ab34c25304b203f405e5667897232d2b32cd2707123502b31c09b2575597e2f1965e9a07340c6a0566181c631a2b2fc2592a16095ab2ec63f19d5596e3458679074212a25d5c56d1755596609c9641820a04aa9c5d6411af60f746c94cfd99fa4e2c68956578ca216aab2ac1490282323ab29d3110eba048ab28c0f501260352b27c041007e0962b26c0e92c970234057550b8abe542ab24c51d0759591e0a695149a07321416f8d0299fb079c0f08cfcac8700f401d8d04ac830f941f08d72a69306549a4553d81d203c462455378eb254f29b3c0f904f6)))) (q (q (ReplayFast.packedGroup 6 0x5c1ec9708802f119c3a48fc71e92044480a80a900fa00a400b817102f241b489196fd2236558488f40178e923f1c7a4846701521e1487c81ef21ba07cc8848111202a5a3c03e80291a523d2417584670eba1d7c3d987830eae1f74054878521f207cc88481ef21ba0b7c0fa9127077a0ee400b95468f0b1e4488484671e9202a408187e503f6437416f812501521f940fd90dd032a1e14760807d0052035412e82eb2ab61d5a3f2c7851d8202a403e802901ae035412e843d05d6449c2b683bd2a361f92b02c22503751e463c28ec1005202a403e80d504ba035c21e82eb03f2080486e9127032a1e423c2c0a900fa00a43c28d29adde447a3c2c04d08ce1d247e38f490072044480a80a900fa0bac0149675077a15b489381fb040243748848d2926221cdc3ae87852d1e58140bb8e2aaceb01342338f4900720bac3ee872b1a53039c88f47499a521d22b17c2d502351d263a49708aa930f24b5a83cc822f046408b47498e9201241758103097212d488e91252a92447c1f18f4900725c32aa5c41b030649b604580e101611d2688f87491a5304fcb8447499e9200e402480a905d6040c93687491a524c443b283e50eb2449c0fd82012a95581616f94d9044a490aaa5d10921ba0b7c092526d8ed234a6081812c9a4f06540e0481f8052035a3a0c43d29dd13be3a080b089930fac04343a5811e5aaa189c3d307ca0f5c893911d1a4e34a41ee83e32236448424f84c90d2102a688f954b09de0c4c08890150152449c1d2912107ce119c7a4803905d6040c014802f1a4e34a440f967502ee05e403f8e2b22465be4ac496f3081a3b0488d804726221cd43ae878724da049240fc3132a96053427780a9224e0e9489083e708ce3d2417581030052009400e965302460134023800700161d7488e8ec10e8a1f6407b808707d2446cb76881f0745552e277831308ce3d248368111202a05c4b8b44ef9a4e34a4277911eaa831b0c27843138152449c1d2912107ce119c7a482eb02063f1c02483132ca6550425a84b9224a4474aa4d11f01da039c7158ec12a731164a8c47d3881a11da189cfc7074a4484189911d0972447c0549127074a44842338f4907ce0bac3e943139f8e00a4189807f07d2447c88d96f10e920e948908f49009202a489383e708ce00e4175802f26221cd43ae8787087649b61d382db0ac206e486e47d3809200e46938d2909de016a3a4cd271a5213be076926c86273f1c02480a9224e0e9489083e708ce3d240148025003a00bc27784af0e9241b418986bf27bd1d2601c82eb2db6016a189c4ef095e3f1c18985bb8a76448a189c0a9224e0e9489083e708ce3d240818025030638acb4d815322121b0c18944ef9f8e16ec01880490152449c1d2912107ce119c7a4803905d6009400e87690ed64c443f380df010e1d2489284b5223e0f9c078906d09de054c36191088e9359f488f80e71d8116ee7e384672e250e9623380a9224e3d2401c82eb02061d2483683a5223a0fac88f80f107ca16ecb3a87d31f8d16ee0549127223e0f943a484670b751f4e024970c8b7741b40788f4900720bac449923a874b447c3a4906d074a05442dd8fc6874b3d2401c804d0152449c1ed82eb08ce1d2483680f10e6a1e1c988875d020600a401787d32d8a0fbc88d83952de20e942b085bb21ba3f1c0dc811105b640540b881208b77013417580a9224e0f6c2338f49007216ea3e9c07f0fa549060b881908fa7013417580a9224e0f6c2338f490e9241b407881030fa63f1cb3a96528fa7013417580a9224e0f6c2338f4900721d2483685bb81e216ea3a4c7490a7e44923a4c7d3223a1d247e380490152449c88f83e502aa119c7a4803905d6349c69484bb088649041f7911b072a0ee43ee872b2afe49b607396df1c55490622184bb00920bac012801d2d36021c71580df01ee55fc9208ec126ae5aaa3e9c7491f8e01240549127223e0f940aa846705d6009400e83eb2d36021c71580df01ee55fc7609357011614fcb5691248e9305540128111202a1d2488e83eb2d3638ac2a2853f22465b4489247498152449c88f83e502aa119c7a482eb0206009400e804d0e92446c1f79675010e037cb294749809a044480a83e500720bac3a48e2b02ee023407693612dd91d26088901500525becb4885452245119eb8f8f4884b7105c3a496ec81533d240129539015205040a2906d04b64482054d70901523d24175810302461d5c3ae873f0fb21f4c206954922360f7c23383a3223a005c1f684d70b6243e42b581c48fa73d2405487d32a7258bc175810324d9552608181230ec21f9c3e982eb004a447cb5383e301ce037c0788ec109d64c4c83684af029a3f1c25a84b9224a59b488e526d81be49b2a9cce2b2e1602a40818f490fa60bacb84926dad4e447a3e9c0492e3a3f1a12dc3f32e0102a67a487d32cea3f1c054906d2d9e4484b6d825b0272012401c82eb0b77040cb8640a99e921f4cb3a8fc72a7243742dd8e2b0306448c05496c524da1514890526da23e037c09c804900720bac08183e326221d7409282db05be581488440a99e9254e43e996751f8e16ec71581390092437401c82eb020605540a9912122120b7c092875d0f0602a4a6c90f92a92135c88e40a985d602a4988825b87c6447a128c2510bae096a2ddc13921ba0bac0818029004a) (ReplayFast.packedGroup 6 0x2d3e90c8b4ea1f343e41ab53c5a9525dec0bf93c4af37185c321521986f24862964c02d25915e661fa85e8af2f01a43ea8476af2b01fc0418192a78b5dec0bc8ff89c272c4c1958aa69ba74f14709817f0302374abbdcf0b02ea3c82a54d0751ea605c480e4b4fa9525dec5a757939ec640ac0bb8e42af2301541e28034af1f07cc0eb578da4e60a0c14581f72ed9572eae586c6af170a0c140863727e15e260a88134af0f16b4bc2c0ff032556160ea9584af0707fc15d54a985360a3c5cf51118d7a52a2839d11107060e1483957818132490abbfc59118455df60518095086d444688883872109306612b96dd2921304660c8c090a423042bbdc297164d56de05695b6a6470a0c991828a81af00b406b577985ae5cec1ac5777a43e5dd62ef91f6aee71aac30885910ae2506c36357718be608babb7d5c50d895db607c82baaed7100430193c12d3a10da2e6c3f90b9a208c9968811242550969ce84830a46509443e5769812a02fab8cc51b2e31191e2cc85ed0e961e6c4109597045e105c323576784020fb42da57658c0a1962a23c213288d5d8e16481b1039d5d860ea973f064a0c74018975f829e04d2baec1d50d7a554c18e8589064e1b1aad2c631050656942c1575b852e5642bacc52f27d55d5e2cc9546839f08640e781a2aeab4ecc435923524021a6c2fa9431068219ac2e292a6aea717d434d8564aea317e4147822f2e9f05cc1c7574d8d521a543e487c70e5a4804a7b86e0aa8f185caa3574b83a6068aba4c1b10345094e302821504a55d1ea7e84ecab8308042da55918c2617b427685992b211e960d595a70f4a5702ba2c28f040a4f3a993c6312aa607542c49326ae5321ac2e29728ae87085490f5741842218142f4573fa3f6554cb9ec3ed07914c7e14b931eae7700ac01781668f9f188414b87cf0e0150061fc850b28010d16368862104120dd441187bd10220d143388504ab6f0a4410295b7045d571eae386429c4702b47115739a9b613b2b9bc20505224884b9ad3cf2df71e7443b5435a86a4a9a428d55526522142ad3c2bf2b4d54060ed9500a4bb07d492e55098ab6542200ac04900295a260f29688acdf0504b3740a981da02a2b5dc3d52d7559ce0269672ace30504b38541d8d665072accc69f2b3153fe0a494fea7c301549f056d187c65beab64c0e92da155862f79560aa8f17bcaa3533982164ce2294c08f0a51568e96b95a28f671aa43d9551181d25b22920c13b248117062e09510aa830f9caa056ef82865bbab47c1432d1d0e9607383a48aef07d42bb56b787d25adab99c13b2c7555ee0a0957aaa4b0384a9241c383c2070aa07c6ab281d5c8607e9720ae6307eca71512186ba4482b46c1fb2d1953660ed94d8ab2f17b4acb565f8ba2597ab26c1732c9921ee30d887aaa3b0384a8e54d783ee535aa78c0e729e153b607994eca91b17bca4648618d5e2182425c13910952126357884884eb07c413a482983fa20a2b8bc0f52e2d56f639195bcad3b024cb4e4057808e015aab9c6b52ae550ce1f49432a4ff0fa493f5273808249cab97c29726f55cb614b93992aad5cae1bd921eab831a64ae0537b86de4decb4b5493854e524ab94d23506795c9e2928502abab0dc40af95d506815c969198702ae4716dc2df950ea63347ec0ea931882d707f40b5572183ee090415d571f83fe16d2b8ec3e301e61caab8cc6070de95c5e04995192e2718dc06a405989665c4c02c84eaae2712cc22183b88b0b1aec2c24015802a59cc0019644ae1f021403f82b8ae1b012409f8738ae1718a415c40cb8022032ab84c6290cae5c1e2ea8464ae0318dc23156fd820e05140bc8122adf7111c23b56f78c0a195aaa0c14b2a81002e01e87d70e72002c1d156f181fa200ab56c0f9282954ee070808b088e5ab49068476aa6b048c112953a80c354d403056ef85be049ab75c75d02495b7ea1685aa8143028c05085e8adb7028c20556d1888e5492b67c033036d5b1e31484010c0617a220fc5fb07f2142c20f54578db6515ab62c32b2766504ca0756ab859a0b3c97156818c0610049e0967584e6590607c809caac30a6ca1f92b10c89551e14b8642a9d72bac56e852115ed0a26a77810b29d50a0614485df0501550e30b826eaa4f15643088838aa3714bc2988acea24349e435190f98bae1bd23c2c7850861405607b93f09d8319f418f4d2981f6200e04a92428fcb39740c18f7e8f671a54af147858c16490c21947498c4a16022ddc1ab21b9119e0829640862704e4aa142eb89a604d2054d6c308865b1a00bd7090626005c054911d09664494233804d1e92040c17585bb2ca65b6cb75906c8b771d247e38f49022240540b881790b7641b2054c01700621e140548085095e0f340e680a9010a00c400b84af079a1af4aa44785806202a40428017095e0f342b584671e920bac08181f503f6080487c90dd2212065416f95270249005e2338f490152040c1898017224e07ec10096cf21ba442489082df1006049200bc01722361e14b6791210626119c7a481032d011e163a48fc71e92044480a80a900fa00a40bc817722465bcc71540178e923f1c09996cf0e923f1c1d08589002e447408a80a9010a00c43c295490f2319d42544785ad9e44847a480a903e607bc88490dd05e61b0c16f8bb0862700c43a48fc7022a044c189911e802f)) (q (ReplayFast.packedGroup 6 0x47fe30491feab2b5654a0753bba776433c79881831c354c062979300a7eb1ad4c2945c9901e205442a932d0b920d0a351c6a327e92ee62c8858d177163be39098eeb1e72c1c2c88b0cb1e314b42a658ef8a5e56e2a90c1052a4163b6104833ca52717c494958eb87ce016ac74d36b0dcd639e15396f6b1cb0e5c1d658e38eb60c4ac70c62908c5637e3098640966f17c459b58dd8bf617d450c55d98cae10c42c495d8a9ef217442d872d240253daa42c62929092efe09f8bbeb1b711bc22558d98d4a129ac6bc15f067d635625384ab31a713e41d658d18336587ac15c5fb3055633e2ab85f7319b1b5431082091045632e35186f2b193565caef83a109ca128aaefc6972bbd631e40e8672b14f1b5cc5358c589e614b42a558c38c6e5242c60d32d110a1efc39784830a461c0cc5fc5c30a0d62f624584f309b6137433a86bb317749fc254545fa8be0492c5cc59110f562de24598b2b16b180439193a2b16713cc1e358b182be5e9628697a4afc7057cbf14bad8c3e2eb2c57c211050908ce11982430bd162b6540949d151151fe296947eb1572aaca4e8ab2b1535c8ca1a58a584126292c53c637291d629619e93290dcd5e46bc88586b14717bc37354bfa97e21c2a1bc3f70c8250dc2254219a7d24a8495c41d184320742c50c209311d573e2cc95cf2b2d627e2c8856eb13b1aa4982589b907e6266919939cb12f184c9ce58958ab616ac6d556f9812a5be2a87c3750c420824a8742dd8aca0b7436358938b1a503c16e8564b123030c1454827a46a209ac47c62307ee20e2c14c3fb3051623635c9382a50b4a1443f588b8bbe095ac44c60504a9621e2fe87b2a9ef53dc37355c9a40248d4ae448618b1a21822bac6190ae921e610385fd10f14ef69de86e2aa3f0b4ca8f5885a34a46bc361915eb1075e7c32c58818d6e1a42c3fd6930f2961f619586a923f161ee8399166b0f30bb4348483b8f7260cc41d5877a4021e52c3ac6a930d961ce0b88f6eb0e3010417d586f844617a2c36c37330c961ae16382c50e4e1dfc0d65869a0ae05c47cf58678c52195a2e0c6d10b814a962f992a4b0cb188495358638d7a4df2c20d84130ad618630985ef2869617e3768f528ce71eecc2f45c18b8219cc42a932d30bf21fcae445c18b921702a68c62106e6534495352fd8c564bf2059c08b01c202caba0c62b2e81124626e84db09220f2ac2ec1f105615ff62ac83fb2ff95a06b4093e6b017137426d86870d16124c24880553015616e8698f9f02fa39e2b96c32b2e5960d6c1a8358b0b30d3c2f4580bb01617a2c2bc6032f9d61562008434a997041409c94ca8f570cac3d558538c5a1602a47c6091272523ac28c2972f355dbe30885910d565dbac27c297309d5cbe195972eb09f185c322584d8d6e1362c25c51f2fa96126078961982e25862c23c36f152161160cd8254afd717f4a1f828f040a5fac43958438ab2186c1fd8822a92b1564a4a47ad8f5a21dac20d69d08c560fe3ad87f6b07b053c98d583b840a0a3cbe1583981de07ac91d5837a46a60cac1ac21506d560ce2e4866f06795696ad285390a82425aad2d0990a8e469a0e8c1d12b490d561ac835505960daac18d807222560be1f28738b05b05dc70c582b87ee208a96ac5fb0c464b52c14c62310456036a77814730195d3e103829b107a5d3cbb8582780a601542c358258bce09523c6c1c10f1a1da2aadc1992ab65c72bd9c6112f65522e35b852f2915608e539828f151560861fc8422b03f5f54546581d82b652cac03d807225d606e0cd81d68ae318442c886ab0ae160661bd944c89df0234074817309dd605e1c183892145532ea65812aac33041c0a09618a4fb49f40c858158b221aac363581382b65ebac08c29714f55ebe16897aeb01f1644aa3577786f65ddab95c2152e5560361f2947480331e3c00c41cf85a6073ac05c21d043200d2c04c15f3009601e1c29074b00b0dbc1048340b0070e840538432b00317e42b157ff8ab2186c41157fd8c3620e227bc4f702b15dbebb792c2aff71414bfcc5cb06815fde30a97e6afeb1ab436357f383aa0c723cec5990f395fc6aa9976723f50a1e1818286afdf0e2484d482f810602042da479d8be6159441788090f3a211c11697ed8b8a190abf5c79b045d1eae2f981ab0b32566c2b2866b0f555fa6891979f1ca15f9e2358640afcb05c481557e38a0a171c42a57e182be2bdaa3cc7a1104209b432181bf28f1084e1668212afbf18b435a8582afbb1ce43e157db8d6a5d2629896988427084cba457d98baa179c12c57d7808200fc12857d58c6a0dfc8fb57d388ca0fd4411440f881e1912be5c02d2f955f461f7854c97c717c42f68be2af9f100421b57cd95720dbc54757cb806205babe4c11702dd5f1e2ea8656af8b589492b57c3815a17fc11757c1810201ec15857bf9ee239440be9096af7b07f415857bb8306425a1ccc39908155ee65868297151d5ede10a82cb06b60d5aa26c35b28995ed61fd8506a527185494957b38b22190abd8c63325d930ae2cc8c2aaf5f0dec1ac97ad8bbe4bb2bd5cf53203a05dc71954b1884e10b42f4437d86fa52c2bd4d0291c7e05cc84157a7a96a5e12acdc5ed2b355e961fc8504af475acc05e57a1a6ae5c72acec5ed0b32565cace8642af3f03f4060579d8b9e1774218577ba4320acaa54c6072629) (q (ReplayFast.packedGroup 6 0x8fcce9c1f7036d56aead58b0f1a7b36ac69e863f1b2956aecef86810d1a157c39289390dda06dc93981f7063a020403e855b03260e040b499db2b565a7462699d31dd9597667b965d19b9677e2af99df06b60d740db807d010207dccf0c1930e4a31cacefcd650ba219e4adfd5bf0e49641e2fa869b2ea62024c8359dd8d1619e4b31c3ef094d59366738c45198603a40a0964c9a870034abd4d2b8222598a672cd431a560e2467259db8bb2178c0e48284b3b31afc1bd99d6a80f122c27986a1280d675e2978718b3ab2c4c58785911611674e5298a5d0b222962ce8d8f70aa5673e31593d2b39b3e0c7ac82691d216716ce28f350302378ace2c17f3389672e07f97bca1eb43d48a982291cf567262f792d0b38f1a54a6859c58306387ac1ac5fd2d290d4ec1a8352ae0f173cb8359c398a632640be8cf8b3830dac90c59bf82fa0e4aaf2c28f053624d2a5fd4bf0dcd53ee24194faa3b717ec34a85912bca4fa2777d1e31dde11148ed55f19dd211248ec51df8d2a57c277ad1e923be111477a59bd8c52015402799a8b37739b482581771f25647630f991cb04f18b435a9826b37318a42ea8652b2cb17bc34a99652d291eb631881d52e7a523a172d4770f5a0b92b6bc0412dad4cae102932aab2717f41b99865051e0814ac9888110fa1e6c396822f03021b92cdbc60b262966d635c933087fb0ff428359b3817a030430296b2b363111ca9259af870e462a264c055099166b630486f4b1af0afcc6b5891837e62429b2d36525314c6616881d52966444498c831d3357053ca524733ad2e1cccba259a98802118acd3c1b1331566961ba99a38c421edabe1c5c52f85668628593e8b33f0d2c18f58c190d6202cbd257b589065ed2339c7a90ce54a663599298aff30dc429186b10906057c28398c12ff160de36a86e110e621acc1b99549027155c2fa881327654a7e94f8342a44f19b433086670cde489accec55b0b6160862fd850b304154361b887b78f6e6674332950cb33b4a9c32f87b6b33717bc37059998bee1a6c28586e6b32f1cbc4418815265a53ce1b894f2ae7b161c2c1839b2e7966560fd81b6b2f75acc05d55938c424c5ccbd87c70cbe564a3b8c3f90ee1576e35095da8ee31434281877123f962fe900880b0906148cc5f939cb32708a461c52998c364a62cc8c4830a461ac4a1e572787f65c9aa3ec5110bf651f2cc7c0950069514ea2985028e0718841b98702b15319c433486632e530dc4b91d72331525ca4370598d8d4a010417c598ba4e6161cca38582b3130a6c53059878d7266163909302a48f08541ad9246aa570654a9594d8b3071c849c159818c4e4c22cbfc58d10f5653ea21994eb2fb19c42834b798d5a0edc30d8b78b2f750fc9799316b2f3434c38790ceafcf1854bf3597787da0f2a928c55724a1524e3029492b1431b54c50594b81e65e5aaf5c6ab2bd509be30b994b008e09bacbac5e7086165ce89e856121c965c607c827730b965bea099694b2db554c55955cd8d525732cb5c3af32d31634424596786ea2a3ab9cc37128695736b9c95de96f31634ae64b7396f2149c5b959658c261aa4439887110d6208440e92010c861b1c1c184ecafcf1664bf35963a3d215248625439901650e2cb0c4d70641657e354837132bd49462fc9250b2bf52049d9595d851a63f215bc0fd056d536e354989d29b6577ac56d8ad1505525e1b99496b2b71ac4519595981fa54bacabc52515b153ce38086ff0b8a53cacaac209305148fe287923eaa031e3ca8059538b162c12ca8c3712ea9653e2d591f4b29b184c380479f890657da137c209052e4ecc3cf826ea5ab144496a57f3afe25fcaca5c2970c2e1b3c2f6855706de08249d9887310d621dc3d08821104648d4398929b29ba613cc28980507160e3c0f080e70882166ca77814728e94ca6c0293292d2965261f2936eb28f0fb40fd85b4afe719f433a97f2b28b19342f4594387ba4dbaca0c04d009615d2c9fc60325f964f6ba6838cabe31aac2f785912be164ee2f785710ffa1b9ac9cc61f0a4a1beab92c5232e4a20fac93c3fb324d53f635494fd313964de43988212a8d30962c8858b184964d6319845eb267117cc98c3eb07994a4e14b9292b25f0e84251416f8222026c0b7592d86560e2ac95c50d284964a619586990d8d649e30f9424b24b0a6c94959238d624c123e7c3730f9d64862879902b23f148c9eb591d8d521beaab8c1a106414d260ed93488ecf1d9c3c59570b237022c0635919848a5bc2c8bc2ef047e5852b85c04b2621590607c96412e16036a9acc3ef0086013c07c816aa483038c92093592cd564561af91feb2270fe42ff80ad08460f74a575911870e45baa2fc145020e517ac87c0fd057564363018656b217383c0c18f22b21302fcbb4822106ad01661ec8058b20f21c437059058c524c22a2dc21b28b5640e2418521264164061ef83e3083d48ae053922aa95f1434a57564da6c25932c7fc52127ad63f63018658b1f7129424683acb1f30414b2957fd87f2208abddc6d32ff94bf636d92fcaef305f4bdd421f843e5de2badc3732eb55b4607396d0b16f14b4c5b45758d5e15d2c2ac60330a9523e36b948e97c717bc5f1574b85a65d2aa4cc5f9293163de1f9940cb1eb4954043804f08c156060259580a82f1a5ca0b568b80765a2ac29c07d0b69) (ReplayFast.packedGroup 6 0x25223bfca550ab6294c5a383330efe2f34b988948979b29545298b470efe0bbc5a5d34d1ac52526345855b0cf256342d8477f8efe294c5a3868d0cf24e5a3bfca5514a62d1c199868b0ab619e49a281a70bc6174412a82a714a62d1c52a8949044a0b6c9a68d131a4633f4a6c81950efe1cfc0e08b4b060a35bc1b78aba96971a04346838106492d1e52a934d0bc6174474e9633271a0d946b14a5394aa4d340d38b472696294c03f85e30ba2156cb1296b918a22d2c53c82af28d12d2e03e92d71a460c9c2af8225036e344c1148d3b01f231bc64b817d14be292c4e6826b1845294e9a58b4714aa0c9c9a6855b14a60894bde8bcd051e2d2c5c94bcd8ab6157c69d8c3f04022f34cca85b107da0fc41f9803701d2345467f83d31a5e34b4699804b03b634c41ca81490e6a105c9fd4b4b8bf22e945cd8b4b1745294e53c8b4714aa0c9c9a685e30ba2156c9d7835b04b206946218a5f1496294c52e95952ea54ebe52a8b47275e0c149a6965f069658cc6288cb52e66334a9d7ca55034e1a042f1868d0ba2513474e8255129260f4192534b94aa069c2f185d124324d2c53c82a706b63a7412a534b94aa0c9c2ad8b010bf22c545848b1316975a54a09940e968f29549a681a7168e2d2c92b8a55269a1a2c2ad867919ee08049a2d9070b612d2e2ad807f0556673c07b96b919ed2d1e52a934d034e156c5a38225169601fcb5c85d90ba233dcce5865696970894bde8b4b06d60bbc92b8ce5987233741148cd89697495c6704b4794aa178c2e8855f168e2d445a58e9d03f22d4e0db82ef04ad2d460a997849697178c2e8825514f12d1e52a934d19ee33845a3835b2c652d1e52a8327269a156c5a38b4b16a617d434d8b510d5665bc3634a558bc61744ad596fb14aa4d2c12a8ce519be33749a28a7899cb56acb7d8a5533c6178c2e8934b04aa0da453c95d1268a0e1461f8ce5069632f40b989e4a6975bec52a95ab33c6029cc74934b312a08941b494b3162a2c049d78a90a6975bec52a934d33d64d2c3458679333a641e1f8958ca6970b6c340868d269a5bec52a99eb2b56678cc74836729662f34190836b18e61a2c2ae8679010a01f4040934b005202dc0498135320e14e4c6a59078d0217642f0868b0ab6157423283cb09e613629a5c6810d1a2f34190803f269617642ad855f0aba00d406a80bd02665bfccd4853529d632546a882df1a2163a601f934b0d021a342af855d0cf2025417c803506ce0444ccf589594f256acb7d8a5533c61a3433c82f906ce0d6c5534cbd997a32fc1c48cb6ac631aacb6253af8d365faa9a2c3893326336259dc1f503ad29569a681a72efe5becad5934d034e625412282ad16760d6c52a8aa6a5074ebc63c4a558bc217446598a55250658c49a28a22ac63667452e83f1065658c2941c5e10ba24a0c58a8b010d3a17d437388730e96158c1d08435159a58c41958b129677069cc4a95ab16756256ad5868d0cf20be41b557bbaf762bdabbfcd630ca23592b7dd6fb180e0534bc256fbab56069c2ec85e10ab65becbbf95510a9215042a381f509ae16c4cef845f07e253acb218d971a7236446ce8d511af236140a581e9082a03ccb5d577f8d1a1a04190814d034e55440c9807f00fa6672b7dc1a70bb2174432c55d19a4a34041148c40ab5706949a68b15320e2c02ac6c3f3095155462ec85d10cad5456345867909554cf62af804103ee4cf40db53998ab6157426583cca69b2c042ad8b090b1a2c4a59dc6810d1a0a9c156824525ae2cec18e4dab8d16157433c931b2c36055c25484a7185b145c1d64c27a6ba0db4611d39927653026a1f96fb2e89301e340868d0ab6157c18f82752a292cee2f185d104aa0a9c1c049498bc6174412a82a7055a4b5a3d7d8e90ac5069e2ad85ab034d15ce07a8086834f069c1938b0f0ab615cc3d7872512722cec6118b470c2214642f9829b2aa225245254b3b961e1ebc39285d10a3224e42f0868b0aba19e425398d509ca14f421b969d1675300eac68da0979b07d496b4bbd80fe01f42d747b58ab61574cbb41a78ab616ac58781a70f5f62542b9c55b33cd069e58799e11b56156c5de99e5034e34ec14d8a78834f2c3c6d58519051a2c3ccf08dab18062ef4345855b0cf2069c5a58bcd16a1069ecf082b304ba156c58795ab1b56300c5de99e51aa636640a58d1303ca06ac0d38c07185a0cc430895d10f5e1ed4423873f0fce4a740e084f107b215ca603c55b161e67846d58c03177a6794cf4828d0bb2178434586791812128c1d08a532b3a252430a8cf7180e15042324c09961e67846d5867918062ef43458bcd8c2264bcace4bbd8d021a342e8855b0cf22d1c6138c232efe18446a992c30656211c422884f0a322ef494e87b90f2e1cc437a835d0ae2292c5e681bf269a5d3a601d9e1161e17642f084e50a9214f4cf699e908ca2cecbbf8c031b2636942238c6e967717642f084650ab667946c98da518de111c6038b3b18121a5cbb759ed8ab65974cf699e51dd967b6bbf8eecb3d73bb467b59e9ab7e0aca6d5c7250ab636accf3d77f33cb16642c58c2caeff156cbbf8c26b3c3156c49c872533aa36aaad5c55f2b56542c0dc81bb00fa020449c99e0ab7f1a04346827b04ee0c72ad5c6792b561744adf8d64b3c7599467059df8d021a2c2a0854909b156aead599db8abe))))) (q (q (q (ReplayFast.packedGroup 6 0x5c441e640139ae607146a2814300721a342ad867900a2309c04287b10eba09dc6028c63008e1cd43c0889d1a0a0be416f968f0242330c0818013035a06bc4f68c45045234b44fd833129c656324f6c55f0aba00fccc7489d9ae609dc01c8c27038a35140a18c0518c6011c39a9353010a1d7402885d90bc617442af855d00820bdc696889d05b60484081800d020e00d46618095188a02bc112999524e635ec32b8d17050a18fc13389ec913b071417b8d2d008e35140a180390abe0bf4b1081bb1a2e35ec112889c980b35cc13b80850eba309c02881c51a8a050c01c855f1aea34b46bc8d05008234ac661810702420b6c17e96210376356468b8d7b044a092cb198c4526a630126bcc0850eba35d46968d7304ee309c02881c51a8a050c01c82df2d1e04846618009002634ac39a803f0f02311411481ac9aeb07146a282f71a0a5a3c66195bf2d5909de0e28d4501be03cc07380ed01e234b46318c4519ce56ac0498d1704ee0352042cd790109355e6318d17079707c413b92d6810b35cc61381c51a8a050c01c85d90ba24c44026804b008e35c468b8c63079602141f583ed25ae35d46bd82770d8634b432b863f16150f2e01c8d73184e07146a281432622011c631804d1ae2001c3a287e30ab615741e5843d08fa11dc2068d57015e5b746224d57808e318c0258d17044a0a6ccb88d2c984f0f4c1f183d72aa235d2602c08d01d602ba3dad9191ab11e2613d9414838b00e43da8d17009635e46138d2d03ba50246738141070e35a43c4825d04ce318cb2881c528121ed468b8c271a5a07740258c05007231146ab964c838b309c69687b51a2e00e402581c51af20774a048ce702820e1c6b4878904ce318c027825d0eb2157c2ae9415013601cc07a8035188a040cabd47899ae61e2460287390e9e17842e887db044a355c6be8d59188a5a74631966b19865da41a584310dda0da2a04c68b0cf212ac9c5c5471af94cf607d92569aaf157c11282292a0e3412613cc2716a2339a613cc27188a1ed468b8d790096301401c81411aae05f468281db2475309e6138c6303fa1ed468b8d790096301401c855f29ae03f468281db1ab20914c8c82b119860974047925719ce050439c874f018d309e61387b51a2e07146bc96fb180a2d4467381410eb24d4c622817d2a6a34140ed80f903fa0ac412e94089af335cc07980e701da52fc6964c27a8d235623dacc051ae607cc96b87b501e6039c696827718c530161e98c048f6b1ed41848ca90272574401c93110ed259623dac1f325ae09742af96470ed21d446138d2d04ee318cc8d80cd188a10f422294d71ae234143da81e71af5309e0f18d052cbe0bf20e2c7652c8e0712602c55b2d724e2a3c4c55b0c7218fc2d58d7a838b345c025878900721a042ec85d10abe590c0288305029e4cf438e81a71afa35e46bd8c2703c207142b68d71298e07040ca8d051d3a07e40db82ef12721c9460283eb1ae6195c6ba94d7028a31140768734a98f35a434085d90e3a0dcc0d3494981e206420e2cd690ab6071c0e2826506ea06546968ab31a0a542ca2689489af335e46b486810bb235f468b85e10d16178c2ad96b92cae35cc1f683f31a5a0a0c6b8845f09b235d413284b308862dc299ed33d02820514673853f1ae94cf61828d690f1200e499e96492b2a35eca6381951a0a5bee74e965f85de3562a63d4c7038a0704631856d04ba036c22c8d70ab2b4cf41828d69029e014402587890402597c6828195298e0704631825d01aa024c1788c4507a6565439a565f8402157c020808707a635cc39a80ed01e63114a6b8d2cac9307740f08d2d29c635ea99ec14f00a2156c03f964903b607740f08d051a5a35ec99e940cac93037c03f804b0ab61cd461396b91af5590e3b29642ac8f0c24b21d659195158ce02581e10e69574602580491a2e0c2465455ab837e5e141939646ab2b03b46b9540980963414b218195281156362c68d7a984f0f4c61383db2aa34e646b842f78d1a19e4ced82f72a155396a718d7b0d8635d42a48d7ca9c7156cb2b8d7ca9b3092cb4e54bf9ab2318c6229469812602ea9fdc1ff0ca216ba6abd9db1ab135066ab8d40a75f16342c58b0aa563190c958999aa72f215c1b4538d8102064a9a6d7e113c94d2e0ba8171297d4d160be8c3aa50717449484c2f985e33a268ac43d24fd30fe61f83e707ca362a61fd4e51b3130c66c9856d1a3930be66d856d19ed30a61778e9c984f0f841f38d74980b17442f1964f0bb2021c15796f6904f526441395a694a70fcc5294b4ba50629560be817318ed294e0ff999c9293157cce948658bc217442ae96490eff10dc1d6465586564dea1d5c7230ca9069e1d595bd034d0eae52a83270ab60eac6178c311852503c4328731034e294c3bf934d0bb2174464b8b4b12920c9c2ec85d105b6364c32b828d32320e4cc248cd296972d2c529ca550402156c2d883f3179a30124a4ca530cad0eae3bf8a55034e17642ae8949179a2d2c1d583ad184e07f4c8643ab8bb2174432b824507565e7a613ca5512922f343bf803f064e069c34085d90d161a342ae8679075a57fcc868157051a03f40b58c2713652f362ad820129c52d1eaff83ac94a703f4122991914a60d924a4c94916961dfc52a81a72aa203f412299192f7a52cc1b44a53a9665ef24a4ca550402) (ReplayFast.packedGroup 6 0xf2c340868d064927a6b6e8cf7139233640f3803b19d60f944f487390fee1cd43ac804f0aba157c0218093006a040c63c840d0856253c0928cb326b2597423f49e98d16157433c804d009233a464f83e927322d1a4e4c5e10ba227243bf84372d3a092c67049c999ee272466f849b19da1b0c17b85d90ba2597432b8b0a93933a741778ce092fb10acb6e4573809e010c2f085d10aba0fbc24d8157075a15cc21b41af802a06bc67c48a18abe0894cca8ce48f0310346758cf707ca156c079847f0fee1d6c0918313026e050c64f808719be4e640f98c2f149906be0098781035e176400986810a761784345855d0a2e0eb41f484d908be36246ca8d9b1b4e110c4be48658aba0fc4616478198e21e04ac141af89361dfc2ec85e10ba2156c21b853f09e6492422f81ae85870fa461641afaa3231c200ac013002a0b0c0d7801288f304e4a9042c38ab610f493f8ce9088a33aa00ac015002627241618ce90aba0fa41d6855b249249fc06185d90bc21a2c33c8465098a134c64f95ff081a30e4936874331c631e2161c0c3002617642f0855b08f2030c2ec85e108c628a42f085d90186118c2ae801305860fc41d689e910ca145c3c0486580260fc42ad85af114215741d685890bc24c4cb4d960b10ca14244fd49e9818617642f181ff03ea34bc68c828504ce27a2161c0c30bb217845e984631b0e156c1614bd38bb217842ad8478858728ac1618a2897a304e4c7c4b4b8f1e1d4a4fdc7af145d272600a83af0bc21764061846313a91dfe345855d0cf2598c1d642c38b1a28b200ac013002a0b0c65b877f139233bc0bc8c7893db039c2ad927f087a032623b80c90fe5272667580e70aba126c2158ced0f6a31e41d6814519ee00e403f83e919c20304674824b048a111492d965d24711dfe5a58c3885870054161801301861dfc4f689c917a217842ec846313f614ec009849b17e605dc6258c4917a6313a5f9c0130936323464a8c8f17a711144be4bd193da126c340868b0a7613624fdcc4702ee32224f6c0430bb21784345868d0ab6015493f924927ba1194269811a9393004c3bf8cc7018633142228cc50bc2004c2ec846309363324340868b0a761364667897d896625f23bfd9dd0efd24e625c8bbe8eff17842e8855d0efd1e060aa894e8587030c00985d90bc2156c1618479a4fe492429684648587005423c82c28ac7158c5e9850f17a1158e286851117fd0b0e00982c30bc217640618463035e03ec2b1894f02aa064a2b1c6810d16004c07d8509093610ac26c80c11272151c6c48d9b0966158a161c0fb199e36146c88d61192a00e40bc8d9d093610ac3da8d97018236940a2824b048a344469c81e30c7e27220d7c55b087a49fc3c081af0a8236520d7c55b087a49fc22285411b11005606180130bb217842ad8015035e119493f87810d0227b43d8868b0ab6004c2ec85e10186119493f84e313f60b0c5f8c155248927ee2ec85e10186119456749ed802617842e8855d13da67743bf49ed8186004c2ec85e10ab6119493f89ed0f031e046c884451b0927b6009849b0ab649fc345868109b2163c161897c8f5f1a6c2fa87ae92fb14242a392830ac50b0e161897d096612d4655497d9b0212ec657458f829a52922b1c5d90ba2156c5f88bf317f217d434d86e710e61d2c2b185890b1616343298b0a835f005402380c300261a042ec85e10d16156c6798c7900721194675927f01ce111c6749269035e142424d8ced09b205142598bf117e6154c67086ed17f217d434d944f10e61d2c2b1858b0b1e4dba44ec55d012a10aca3796f2835f156c93f8ce918f233cc677818318723384c8c87b1193e12ecbe8855b24fe49a467481af18f11ec6028811113d9005600a84798d1619e429f853b094d005602380130bc217442ad855d18f233ac073801507de126c26296b1075a49a46748c9f081a10dcbbe84450272041467080bb19ba1ec43fb84790c7216acb2e47b18072157c3ad8739024a07640f182db037233620d7c105027215741d6840d2c8a33ac2ad87e32ce611e40ec85b12cb9005667580e718f2030c00985d90bc21a2c2ad855d0cf233b40a28015087a118c1f49249075a12bc26995ff193e30e4082808b2a0a4dca00acceb19da0f8c63c8145035e039c00986810d16156c93f8ce9088a1ec44f6811109be327c25c8bf117e61ed467b858f00291ed6345855d0cf20fc45a347b198f230e40c18cef0a7233e20d7cceb19da030c2ec85e100a201540d78c9f08c625f46744781888e11246bf40138026321a1e9d523015d0cc6222952484ef13ac4008763025d07161f18bbe835f1a04345805100aa137a042c18102760642009c1c51a8a004c69694090712339a009c085002606bc622817d0306339c9c58d76835f07146a283312b56345c0d782771ae50cc604280130f6a58fa0d7c1af038a351417b8d0505be02140a180390ab6157c13a8d69180e0f4c98887b106620e14a728ce687a7309c6b941af8096011c6ab4085838a35140f481e51a5a0bdc68240139ae607146a28143002632a408281af188a0f4c090808501e6301c69643d3838a35142af82db05be34146ac824b037506be0098ca9020a35cc0e28d45028603b4042812105b60b7cb168d04810b04140248d73038a35140a180390ab615743ab875d0ec64c441e983d71ae2)) (q (ReplayFast.packedGroup 6 0x31ea25bc5e30ba2157c67f8b531d390ef62ad855f03ae09741e582f718f630ec6508c5d323648bcb2c42f78abe06dcced9493149d018e031805f03b2157c63e8c3d19fa05f474e81b705b60894a9b9714835b0014057894f192e06b474e82ef1ac50b0e07c8788835b017c00a801319fa1ed4689825d03c60c2469d8cb507965964637876924821d44669991b113a31420cacd9903ce3432002c005191e0054b2a80af05860114009894f1b1603c461f87dd1992065444e8c4a832b001400a9655191e362c07882c3007236646c095590ef205f40c840698e6a4d4c1dd4005815e004c61f82c3008a06b400a81490aba001420683ad010601a40ca82f70e72016c3bc84af077a30ccb1e94a514aa06421dec04502920bdc39a875900b6020c3ee84af029212dc1de817d188e12e4a528c34877b17642e883bc896f17642e88c3714aa0ef652781270cae0b6c6d54195929e004c61f80af05861574002840d00d206541d6808300fe01140d6801502920c9c2ec85e1113a5b7405e846300520ef401c87dd00b6331425784b9026a32721dec149191231dc62a8445074a1d3c3aa88050e721f5427584f1007625fc23e84b70d82566a0cac045002a05244508c8d0072016a034c0150f065b74a9e40058026253c00a83bd129e30fc05781ad058600140228015029206543e882f711561cd403493530faa0eec644843d191a31dc23f84450c7e31549f98c809157011400a814905ee01a43ea88aa8fa3004c2158c8d19121114b6e8c54832b253c0098c3f015e06b41618045002a052401c873500d24d4c3ac87d50fa222ac215805b0e76228423f86390b220652455cc49188e5b0c627853918a51f4600a817d0bef350c05843bb82e65b9a17bc039006e30ca022c9fb061258a2002c0150292004c02182f70bee228423b87f70faa1d6c40284f1008a001464480392aee01a466280472c5234ac63240058fa2556400283bb0b1a145c4b548a1895e00540a48d7f009a12e4656814f294a331c64687dd82e225da2fbc013002a0ef606f87832a7a024cb7942f7829213ac40087dd05ee03c407787831afe34c41de83cb18610bde2758807168e59cc6bf42c3802626a44a741ad802a0524009855b0aba364c07881ad24fe0fa4924843d075a12bc2068b46835b00540a482c318a2364c0788c3f1b0e013401b87350eb202bc02d8c97095e06b4abd814f020604d2161cd87009a00546c980f1029230fc64b80390bed02be009894f187e00542ae88a1058602bc17b8d991b263144078842b192e0eb401c83e91b0e01342fbc05b0e6a06b43ac87b12aee334a17bc013129e0b0c0578015114230fc2ae82f71a9a352c6208c8301e210ac01c83ad07d2351c026805b0e6a12e43ac8ca52aee1ec465f42f785ee0b0c0578015114230fc2fb88aa92ef041cb2948ab929e005445580f10f06145cb6e8c4885ef17642e8855b007206bc64782f70d86195c4d245f78026253c16180af0a1200542ec85d10ab6011c4be86c3135a26ec28b8519275e25dc4e286530e4217dc34d81a7070a1b7a4becc4b12fa31aa455c94f002a004c39a80690eb21f9caa08c8f189655dc44e8cc885870b0c0f581ed03ce349417b8d008587354c0f481e51a760bdc68940af802a03a401b88a1187e156c2af80af1b32354c16188ab192e0e14776832b1ade049c13a875d2e16348a161c01502fa325a057c015015e0b0c0be8c828587004c4a780af1a9a00540748037114230fc4d48d47009a22ac02d9627096614e46a840af802a22844a78c3f015e323c00a80e9006e004c2ae86c305861cec0268c88815f005407480371142004c4a78c3f02fa26a405786c3115722ac39d40af815e36024d4c55d058502be0f6801502fa03a401b855f009a556439a87430eb255ec09396ef001a0b6c6869605015d26964db93af1351223621e8534911336340bf8c8c808b0114446858d0b2e2224034488d808a156c4d2888d0b4201a25a3c3e308ee4d042754b459a8e0e246974a299a960e2469849fb809a012c68c49e98e1e5d24a8c49c9883649b2450c149028e35323dac1d925ae33f23c1c0f12cc11e062ad855f0e6a33f46a082752cc9070e222877c835f00e401d8c7a835b3664b338d86832b156c5f38be90b322f7200ac1af002a151c34586790a92129a090c10b177d00560d780150026316c09083f1035a2f340ca41ad8ab64fea0cac013002a316c09083f1333a337c66e8ceb18f2050c2ae83f1075a013c02185e10ba2157c0fa81fb19b63364659819519da126c21b8093006a040c09296890ebd06560258cdd01e631e401c84e507c61ed44509348824333dc67583e518f2048461c80ed035a06540a1814519be4d646764195939233641e58cdb032a012c67b81e700761cd43ac81c32a6232da0e1c3cb19b603e404d9580835b048467b89c90bb2178c2e8855b2cba195c6728255168a4ebc5a4412198f2013c02185d90ba2157c2ae80f5012600d40818121028604e40a28cdf193e33b469583ef26b232dc1d68cdd2cba195c51487808243013c2ae855f0086024c01a810301ea31e46758cf7139233640f3868b0cf227a40798cdd0796336c0ca965104ba09ec4fd8d2b196e28a45a381210eae1d7439f8783038606b4674822507d24e64aff94c0968f0b6cc1e8cb2945305e4b798cee93f7) (q (ReplayFast.packedGroup 6 0x1e3602186a5331a1e2634784aa8f07010c252853d10bd1e06021877f8cea1a0c255475f857e50c2360c15f11851a2e797982d200919e69e490d08bef374479281731e1d15ce0a38f608abf0da417b44c5859266321e9c08b01c20f4cc8d4475931a148c4cb43cb92ce148c4b443bb8aae20e43ca93ce850f504c36641c38776147cbea8287010e23740e1890b0a4a0f2c467442b808613cc25243cba5ea23a447f86bf09e6122c47c84d9075e2394cb487fd27650eee28f97d5050e021ca0381c285ef1a941649870850f147cbea890b00aa014428f92e911b2148c47041c39216237429188d6835f0fa4c724195a512510c1e740af8dae1b6c1b3409381261a845074093941a024c50486a513e21aa419586932d8a4ecc559887110d6207490086c730da1624aa989cc8127284435289f10d2619d41958093330a63bc39093830c4e281c2988a0506da280c50495bd141e63fc611995d1401024e5048a0b0d4a27c41958a110d2616642f686a1141e5a54439887110422074aa39815139a2acc1bf97f280c700141d0951480bb12d40904045acb6001200ac78d0255004e9a987590bed001602e8013000a126c3bf85e10ba210dc0d78093008a00546c98d3b015e07a46a94015808a0174031801503da07ac6924063808a0f940e14015808a17642e8805d0026001424d877f0bc210dc00a818b0ab631cc031804d008e13cc29e924908be5464632406380c606540098005035e005402285d109361dfc2f0843702820174206818b05ee1f745e883cb085632f2031c093035e1744009800509361dfc2f08437002a06540a0803900ba1034031888902fe1ec41f28d35180632c40f5847f00924cfa022c5d100ba024c0d78013000a126c3bf85e1086e00540ca8141007210342ad83bb050e02bc1f2847509e605fc9248c03008a4d0a057c1950026001424d80151b4202bc0bf804d07ae1312143c05d000a004c2ec85e30ab6157c0ec89f90ae60a1c0eb44c5802a06540a087dd17a2334c3d88cb488eb17642e8805d0126195c527442b8f62328a057c1950026001424d83ef002a36846c39399015d0f2e01c83e50c7e11fc3fb875b2d5d0eee00285d90ba2017404986570026126c00a8889149e364a17bc0150026001424d8889035e17443bf85e1086e06540a087dd17a2331c3d88cac8127004c5e6855b0b5606bc00a8195028200e402e8013000a126c1f785d90ba2156c31c86592e6216c403781d903ea024c93f89fb05ee1d6c39c83bb07ae22246a596ef1a150eee0ca8013000a126c00a8d831a0e351c0bf96ee85ef06bc00a805d0026001424d877f081a1fdc0e1847f07ae2d120e1c01500ba28a20d7c05d002a03c40778d308127005402e8013000a126c3bf840d087a024c3fb84751451024e00285e10bb2024c29e845e81271d6c2e88013000a126c3bf85e1086e00540ca814107de010c2ec855b249213149cc84af08ca024c95d81030246332c00a81950282540a0cac013000a156c0ca84f32491065600a805d0026001464080ef09361dfc20685e10ba2322421b8c8d07ae065423f87f70386018c3d88c8518ea04ec1c48c83179a325c0f59559185206ba0e1c013002a017464085d10bb20e246418bcd0cae293c64b419580ba32042ad86390c7e16ac64b405d8026001424d877f0bc2174402e8436815f5b5465a406581d255dca5b83ba80bb0654c8c80fd0abe535c009800507de0054021868b0d1a01940788783191a342c663804f01260f2c9ac9577257634746a5875f02360b7c0a8808703fe01746c94065832a646400980af000a126c3bf840d002a070c6468c7705ee3154215875526ae1f543ba819100ca11dc4f68445191110ae009855b074a53bc68a8c8885ef157ca6b8013000a070c63d8c8d032a64640d7849b0efe10341f7801500861a2c346804f01260f2c9ac92bb18fa320c08d804b03b6051c9cc8c8907ae5f720e1c0fd002600140e1809326b256fc06a41c3832a646407e855f29ae004c057800507de005402181c302d610ac17b84b7193a157ca6b8013000a03f402183ef02d60654c8c8cb9198e1a3433c82f90bb217842ad81512732021c23181ff03e232ec6628cd3088a2eaa25bc1072cdd0bde00a8141002600141f78c6118b231a462e8c5703ca4e64632804d07ae1f720e1c0150282014402a82f7077a004c002849b0efe103400a8cab18ae0f5c0e1419581fa004c057800507de00540218c85032a4d640b5878300a2329c215c015077b0414b3742f7802a1e0c009800509363634b6a8cac835b0f5c9884195802a06540788d5a832b004c0028c85015e00540a0855f29ae340c09387590eb60fbc2ad8d4104ea356c0ca85892efe4a520cac0151ac6004c00281af09361dfc20683e52c661e043e18bc0815f004c002849b002a31340319919190a004c002849b002a05fc6ae40638026001424d8c9100290016009894f10ca00542ad855f000a07640318d99032a07ac0f381e11a66347ca6b86c105ee075a031c00503b202bc009894f187e17642f185d10ab6157c2ae81ad03ce018c21583ad07d20ef418181d7061212dc74e81b729ae0bbc60c44b798f63284683810512710ef62af89f929ae33f2031c005035a0784057801500c6005400281ad03ce02bc0ec81eb096e1b0402f830907791b0662199db268a) (ReplayFast.packedGroup 6 0x162448d862507550d861e58365127620e417b8361121a0d944458225270a225c1e583651276187cc5a892a912f0d9441c89370d520f2c49d835d124e081c039807900ee01d444c95d5125d222e41c8365079624ec498893510f22434445835d124e0dc4af29591126d222e17b883890f30d94039807706c20ae4beb483986ca20e449a83cb06ca56f449d483986ca24941b2863900e601dc15c8365079624ec49788790c2601d4039803f008201dc03c8839121a1824963889904aa249c10195d490730d94498869f0f5624da3fcc5ed0086190c2b08f4c8f6f182c01f804100865f6421a447586ca01cc01f804100ee182c10a82b904a910ae1ba8916879700fc02183cb0866010c1e584a509ca1fe4215888b10721edc4ba94db12d90f2e215888b0ff21edc3098517113e25a44b383cb0d624c1a215c7f90856145c24e8975127225b2215c6930f6e010c252842b09ca11d4ccd4839807e010c21983ca88eb1edc438886b103a480441c86a92bbe11d4c4e48398f6e184c4c9939d13391fe63db88390ff21a4cc5199a111451fe641c87b70bde184c44b87f911d2628c451c511114523a634a899c912f222c4c5850b0dc920e641c8365116e1edc30987f925a6225c33d867510e6208441b891109e6233cc5b852d09b20ebc47c88e532d223a2488c9932eae263244bc86b24021edc3098365111620e43fc892d30ea264a41cc86b24020d94497987513391ede41c88970f6e1b742af47b786ca22dc165998d064e1edc4888919114a47e4056865f2fd524461b986210596663419386db0f6e17ec34d93ad184650d414786b11236580448a4897808220e4352889706b648c244bc7b70bf60d9444b892712b218841b9869b286a1aa44af48978f6e17ec1b293a1122e24c444b975502be24ba41cc9531222188441c87b70bf650d435488f892a71a6c34e8946922320e43db85fb06ca249434e893127664b844358933240221e4953861f125624bcc8f98b7125921e61b286a9126d20e61b2939e8f6f0d943db8879107224a44a0837312da17d434e836512521884a1a86a912a921e63db894b134e17d448888790d522c2a488c36506e624d243cc69d06ca24d431094348f6f1edc1b28879107224a44b6891106e61a6c2fa82f706b6539c4a949178412668a43cc7b706ca01cc03b8973123a0ae402089a70d361f0c1b28935248e4ed44ad47b786ca255c3db8935134e1a6c43c895b059666341478373122d1ede1b287b7059666341938839125225b4147837318451ede3db883912a51ede2fe8207334a0d9401f804312524e84c2a87b70c3e24aa4abc95712ca20e44a0496586ca259441c892892cb1a7441c8c0912d9255e1b2893512960814910828f2e6a269a4aac83912e9253e2c4937f1b95250e98292a13145245e1938c2292274cec38048ab8c26190a444c21b06f25612432c04322721bb488d47838c264b0a39ec69b27ad12fe0248bd086cb222447c87830d4a1cf44328225097e01d403b833706ca22ac19588be915700fc02191571c76105c8ac489d86e2569a444c7830d4a19f44328225097e0dac10d801d0036059c1ab47838f0623e4354873d111622244558695113a142ccd094fb10e2207448986c7064e0cac168998d1285244e3c186950d5201d4039807700f2070c489489d91f222ac34a8865113a50fa489c50b27ae50f4c548954915712fc47f489d911221943c188f90d52010c43988710e96207436286c709ca0c9c254868f331a2514a4c89969113162444588f91112244c4cb48898b1212fc3c188f90e7a227429193e3111122762c488f9131a1634aa9898e9117010c24584f30951219625f88f90e7a1e0c37b807700f2219445893950e4a16d4455888b25a6142ca7d89170b1a16644da8991293a227248bc9a7130226342c898b71345219625f88f90f06245c9ca8865133665944cf488b935e16644df44bf897e010c28c84a509ca56f447c87831116265c4cd8917322a57341b889569117010c28c84a509ca01dc03c95bd0b6a501c47c873d0f060fe44b289a7131a184c4a744bf8086146425284e50d4212ac240807700f256f42da94070f0623e4354873d00e600fc11285ff057625ac1fc89651116269c4c684750c26627414d9425110221fc28688210ffe4b0c32284bf0b46169420d847317a237324b2c7830d521a5c4b289910a46554c4da858d2bae4c924b2c78300ea01cc03b807912c925ae3c1807500e601dc03c8997133625960e194da929f64ac45247f987f2142ca12473d807e010c39e87f912e91cf639e896d007e010c3fc473d807e010c39e87f98a2e10ca39ec6970aae1e0c354893909ca13cc39e885b10d6577c3648973064e4e54ade891112f217e437392210a121e344a0473d92ce1e0c36892010ff225a41e58483261a1bfc992873d02520db44b882bd222124e634b8043094a142428c896912f253ec2fa86e712ce4b44439848b12ca20dc25498b70a5a19d44b8996b09b1244e2c695531331131619384c491bb01249fb48ab807e010c73e91cf082e47aa450d4b305a24bd40ea86bd095922764c19395122522264d7858d2aa626f2432c99b0b32265a41cc51727611f762ab935a8fa306ac71147838f06241a3e1c5f50bde269a3dac5fb28011ec629b85430e291e0e3c197d50a72217a3c1c7832fa9)))) (q (q (ReplayFast.packedGroup 6 0x36445f801f00ee21cc43587f110421914320858904c6113463383af311e4fd412f81d71d75098e23585f1008209a41318267311e346c6b58c8b1a120c0c16f8d48909b1a74c5146fd81221bf448347bb86f60d9a37ec7810dfa0a5c1b288b68f03104c47847478d725d2237ec0210dfa23fa399c2df20bd1bf645f8365082618cc37e8b0b126a0cac9bd895b0a624bb237ec8bf0d3a0d94aab887110ee207439886fd126e0cacc0a838b12660db4bed46fd917e555c43b873110d648d443988210bde01dc03a833706ca01cc20982b9087a00fc0219547309e5a5c1f286fd1e8e4434714839302fa105c0a0877c8dfb22fc195895f0cab1ae497544c586ce5f5a209c8bf082610d221cc4830a0910d60488906882701dc03a8337082610d421c84c5003e0d940eb8937135617d42e6895f06de21422e6c6b906f64dda262c365126e189c03c855b0d6a16044d593b310e621ac3cd92352e8a5a5c48f895f0c0a49841bd92ed05a2499c269831e88730d9403b8075066e104c21a8937007e01042c489ab0f324ecc48f886b0c0a48d4b4b895f042a57f43288254886b1a7419588e5276621c440e84350b121b1c35698ef11ad10d6472832b0082010c3909172882700844d7802113860cac1b2893b00ee01d419b841312421814ae989630e4210d49c0828d26f510d601089c306ca24ecae989632d2e1eec2c4843531de265221ac81d0d320cacbfa441386ca0104112828f03564e1486d441186ca579414b890c87971bc4304836286c30b4419242f7807e4eaa010d5bd00410ad6352884c8043008445283651262024403b807500e601e44d98361007e269c17b896d252214643c0860926620ad448c8981052202b42358e2e85ef0d849b8402186c20d9403a807300ee01e40108937113256f42da82f726e224a217bc3652b7a24d42cc892f007e143494885190c1239dc056890c804356f40108557161617b430b899d0da622a41b09371252225d430483f92b6e247a010c36500e601dc01095bd057100860108297051e56f417b43bb8da6173217bc3612c6a2472010c51906c256f4048802100ee01e42da83bb1382229c17b858d136a4fd4ad994430a5e0f2217bc03f1c6e0bdc7ab43bb8b3245521b0c09106ca01cc01f807700f21c7c391893d1362271c45789c1057216d414b85991c6e3d5c28c82f78306453a048c3bb01220d8420886a90826220443e88850f361ee43988373086a269c17b83cb12b621e4104891d107a5d4445342f7886a10441b2807300ee024415c83bb06c20104963891d30fa0bdc4a5443588220d94039807701220ae41dd836100825d6c21a8959258e2464c3e82f7128d10d61b084112eb60dcc3548413110a1cc443e87b911021e6c1dd80912e5e251c43c89192e9e2292209d86d06c1104603b809100f216d41b08b0b13560dcc20889b9082661b4ca686b1132652744c285251339104e1dd89ab06ca01cc03b809105720d8402088810f36104c4af92c7123e5d144a682f786ba0bda209c09116160d8414b83bb13560d9403980770572010402185ed11022084c289973110a1cc443e87b90f36155c1b982092d2e63344a6887905ee247c375822f2e9e104a208c5ed06e6188498f92af25bd0f2e354809106c2256c1a4894a87770f2c4e183cb012226fc1b0975b135d0eae20d913686930afca87409187560d841e5834907761aa40488951098a47e2048c36106e618841d583bb0d5261b444087a126562214398887d0f720d241128365270a0a3c01f8091128e0bdc1ae88a512b20e3c21a883d01c658646e6409186c20dcc31083ab07761aa4c3688810f424cac2ab85f9241602443008205051e09b444287310f360d241128365270a01d4039807700f20e3c117822d01c610447a482f702fa226a208c041008601dc03c8435082644f4cb9841122aa02c4a80874688270fd401f80430dda10e444f84130822219221ac17d0302617c7ac43bb86920d841d58373040a0f2c1dd986d110221f4442879b0f721cc44e189ab129a0bdc1ae88a912be5d4441e43bb8796270c35786010dae0d241b0837307560814112862106ca006c00f89ab137225342fc855b0c4a0bdc1ae895f04465e64a894349875608941b2938506c20a3c1b982050c420f2c368804130fa10d435789c30dae18044d589b90bf21ccc0d5855b0c4a0eec4af90dd21be0fd41a485e8886b0d841d5987d30da22043cd974513550eae1b083cb0dfa195430082f7086a0eacbeb964f051a08544af893f0d520dcc195933b30d90eae37e83cb06c2195417b860106ca2464487891f0d2e1aa49c283aa886b1bf41b082f7086a243c48f8839857e1aa4a87443587960d8437e86550c025f5c01f80412fb20bdc0218839128e2534354986d110210d44a098cf07f2251241cc28d06c20dd437e8621057e4decb4b832b2a1e1ef499686a70d621abc3d08885132626e4a6e929b0e0206fc9be92dd0ca22614223919e8cab24844e197d70c0a0a34b2782f7042a254432a89628dfb0f2cade8921138618141b083cb007e010435486fd12c608541ad825512a20dccc36828d06564cea37ec6a906c218841e5803f00820dd4104950f0dfa545cc328665057a0afc42d887d12a21ee4cc68341135e22b4193838b071a1b1c14a81732c32253a1d5c32b30da21fc40e86c7281e) (q (ReplayFast.packedGroup 6 0x4a9c43e87b90e5a1b8c33292228ad317d42b4944e884317fca5743f7806e00f41fb85f108d610824b5c69d323d25a601b803d07f2142c21249678a321a124b2c50f0dca4a2cc8149638cc61b8a2b4d36b007600f434d85688007003400180e728ea4dca3f7c6b3076e186c29083fb09061fbc22544c9827e0514781401b803613224afc01b31e9256e00d948492b3006cbc849578036547a4aac01b3015254e00d96aa82d7006c0b549518036512a4a7c01b2a11253600d93de873f006c1cf494b80364d42420c01b1081251e00d92e28807006c201494580364bba4a0c01b24b124fe00d9254806b006c01a40878036021a49ec6db02d124ae310892a875724f41d59141082e44e21d5c41d075524f67198e2f082a38b249dc34b06cd215e36c988085af006c34482d905ae0854a4247c384361b6c991828b0506026c04f82a90c9e215c34687c292734f9428049378c6a18b40eb4935827e12e42228b4692674834b72426f86de09ba498c15f247d23c601d88f0835b01340d6401381d2004a06cc2bf01b1021607480848f5b1af43d648138d9e204a497c5ed2fcd24b634b8b7892571ac4b9249298da6655246bc62911ad233e2f688ce8b7705c42dd426388d6098a493c6db28b5249638389e892471774b9e492183b654aa48fc50d3225247634a993a80f3102403c48a186f2228248dc1db1a4d246635b99d687fb121c1fe49178a3652a248ac0e1323524463529466921f1a94a2b42fb8d4a0bea486c6a52c3d241e30195d891ff1a94a0b48f98cca624a478c2bf30d523a60f1968a91cb02840b348d7880261023cec6970f39233e308931e91871af4bb048bf8d4a48a245bc61531b522c6367982a915f1a5cae748ad8da660a23d5c6990f5522a62f995c2914f605cc0348a58d525d1a451c03d2d75227e00d83f303fe4d42010c41700161d0c05880070022008244dc6a505f9226612096f0835b03c40d648978272041425d83b92c89224691297c8867b1cb43dc82bf2aaa16fc19e488b86fe18d4a4845e38d625ca2180c2d10db60c9418e84ad022a0c042f18358822b0c9418e81152ebd21e61ae921890cb62749db959690a3173c2ea846289bf19d433d84de906b14449f447f98292051c36447e1a7de1184b8b95668f8709ccb2047b7b20a4f9c0ff86290802117cb4083ed33391e66c8293e703fe180c314840130ae10c407e83a1000a4b6c97e82b088bb117422b85e888b7093411c845a8f1b0da41b5834d05f31a9417c4781829e59fc18046c185921b0237ec4bb26711b0635f949e80d300dc03445bb81c612da2afc04114b6305c2868bec80830104288850b147d0ee63a887e126e600441dc44c5806e038439544758db60b2cb00444d8d5a18541db85910ade20d422544358d521abc60a44138a4e2b7a208c3dd07ca470a1b2c039006e372217bc52729b50ae624185210a1e57da13ac61510421fc4235943684c70fdc30a844a845b17cc10282910459097e7bb817d1ca9096612c90a70706423212cc3893221029601d94ba812304fc0964079843a034c05240778f7e4cb439788770a0a16f4372407584360a0a039c31f04ea0c82021c01b00a24da2020ca1f0a1e2f5a01fc6030c4a169c3294021807a105c1ee9420803f173c2ef8258803b14c41e4401b86ca22dc00e801b1185007601f8021003a0dbc10488e5003e0b24cc6832704be1a5421a86052766308c438886b051a207491a833d0cd61b1c2c48721270100fe1b78209135622a412f801b276621ac91a83410d82267200ec25f0f8600fc00e8b0b2652229c0af899a803b007401fc25f0f86006c4ad895f2d2a256443988212ead007614b836f04be082400f87c3003a1b9437085090cca63b491a87c707160c9c3c640218036007c010855e803b007c4358877246a1cc419e838b057a0c9ccc6401b84be1b3c00f86a501220d9403a8073007e0104021807700f20b2c918998d06b60c9c9c2801b127a248c45785fd051e08144d0850f003a25ec4d985570d361b9c43988770f362084c148731045e08b44c498551382185ccdf87f8803b007c35280412462024400d88af04be2684287835b12460d9449e983b0f3621cca53401b803e1a94020923106b6097cae9948d05ee0dec35c8365270a1b3c039801b01aa5d24448801d057222dc45888f911e2233c10286952d2a185cbf588732ac205f42208c7f1045007600f807300ea1a94020923103260bdc1b2835b270a007400d826285ef0dec00f86b90d4a0104918835b33060d94af2841112390ae601f8db502fa3a0a131c16705ed097e01088fe803f008447f801f04c625b400f8263082625cc12f859912e9098e12f8413089a098c48e89190b32247a131c25f06ca104c13189351262166449b4263917e098cb9b88e484c711341b2807300ee104c15c88bf004201044d395e506d616ea12fc413003e22fc12f826312e6113448e8799134d098e12f801f117e00841318979089a24843cc89ae889b0d94039807708260ae401084750989098ec9b955684bf0d94209801f0dfa22fc010893b126a24ac494869d0c2a57cc486847506ce1eda06cc69d3149007e37e8365003e24ac20989830042261c45f955710e620844c297571301007e1b288b70f02008447f85f1117e1b3c34e86e108d617c431183f700e61bf421a801b06ca) (ReplayFast.packedGroup 6 0x32368a283e1226d322e42f99b529990f6e64591eb07b64762645c3e507ae4782644c3e503da12fa643c1f703fa0bca642cc8501d203c47174c859c1a03b483840e1990a038407680e71b65038670b80e11d59321607480f101c636f25e9d10f070a44aa289c4fd0a25046e4a284ab02362f4a641d07120f23ebc1f284be9863011c01c8de51f7a3ee47d8954b028630c2640c9c907ca012409e81ed26c131fe88b8385226531f620d96c898f7051c09d8efa8fbf12ec3ef4c79809e03d40434c779e163d4c7a78e830a523d5263ac0e31dd131cea7894ed1d8531c66d78e972dd23a62637c1f703fa0be2635cff9203a3c2c80d8fa929da5b52634c5ef0d2a4ac22ddcec720f63d642dd902298cf174c2f2843698cb4ecc34d94f498c70a5c5914c61853629d262ec13d1e0d316e14693da98b31a0cc1399a7128930e60a08c3898af06c44a24c5581ca3ab2628c5b3304e021a627c05507d2021a626c6d9026a1c24ac54c4b9f224794b6a8ff080c3312c0308f32989703bc07990c6989308a405a4c47808e3a52030d0651f7a38740f1822900c212fa622c14124fa049a620c1a3128930fe1ed84be987b50cc1e4839d873a12aa61dcfa11e3a3c1437e8f889873051409c8fb6986f04ec0a48f00986b3ccc25f8fbc9867180c98a4c3198121d0a617c84b29920c4a616c03d284130a6344867f063d309e3b19658984705340aa84dc84b70f741ca825a9833306488981e321cd30660f281e921c1305e60b8c1903d6077487f4c19982e43dc0f09116982f077c0f681e921f5305688081dd223130260f6982e980f27840568a74980b02b4a5748278b32209a143c69506560a1cb4a45f7a73617da006c2670019300e0b981711bc5225e1eb8443112d0aee326860905752ffe5ff8c031cf210547314c03882e106c8e64bffa39239b420e91e697f33b1c222913e97e73bd422384431dc52fb60f281e921c92fa61ee802097af0e248ac4bd3875200d25e8c0e31da52f3686981791e692f06352855b0d7a54fa40bc6a530f11db6318948e800310541ee80ed08ee1fdc3fa87d726a60004b6041638a26206440b87d70eda0e8c0088162975b0e54b694bab828a05240a58f2296f30f9c0a4805a96eb5b3cad740d781ee59f422c80d680cb0eb4206806484f3066c13c805307e249cc11984032d7d0216078841b010a06043ba87770ec64d4cb5e962a96a7562cafd45e3857e1a742f14b498d4a5172007d43910d6003a5a2d9972ff126ae24586a109e626aa52ad0a31efa05c481d4a4f82be2ad2514d34d1575282e0ba81711f35280e07c808693f727ec6ec80eb1e9d27ee07680f31b9927e63098bac93db27b473a8ddf02f2381a4f6c9ed20a6060c78d49ed82ee05ec7cd4463880218bc23149e980a607d404349c79f4605c486b49c58c2e18543088b7485b30d4416c81669387394c7b9817d21312706811904b0c7e41724dfc14302963e5a1ddc2070bfe0eea4dec6a505960d7487c49bb8b1226e63549928936f143ccc849b5859a06da4d9c483098126c61bd956e935f0dccc86828d122526b60f5805a93571a4425183a1000926a6903945927fd12c6356929d103a52542b784b10d89269e34b8809103a159436381a5064e0bd2207c613040e0a6c1b89693130e544c421840e934b143482b49a38c62086c1bc81d529662284991809b05152686103950c933f07ec10082f8933b0dc4953921d27fd266e35f86bd249126660fe81f904a1265e07b9678927303b418547678d521abc58240158cbe19a42878938801f1b9437185b70cbe4c1a006c1dd0ece1d3c063800d001e00524cac4470199264e1fc850d09fd0cfe338833e930f081c309829b30fe5dc23afc51f0ebe261c58386b913231c7cad085cf0e29261e3af8b050ebe147c35c998516061a54bea8a89333621cc410975715f1260e1b798368ebf147c3af8987288618b497697d5130629f43908ab7156a1a5430b829713a2143c95989898b322ac24c1c9892ae6510cbea8982931f4f04b289856931b057c28793bc9307120c1b6872113062a2c54685ef2d2a21ac4059235139a057c28797fa93070db431686b913052626ab9836d288618b497698272faa1ae4390898915062ab44bf8ae493170fe4cd0850b2bf1262696e98b30926074c4a39444930f1d7c28f957306da510c31692ed2faa1ae438f8721151e2ae458697b90412185c4f1815f300a1ef43d0947929ba17c44c2c0c3277e2b2a3afc51f0c5a4bb4a21855b2faa1b643af871f0e422a3c56d8ab916222c34290972f15d225ee3608aa48ebf147cab9836d288618b497697d50d721d7c4bd852115022aac390897f15ad1d7e28f957306da510c31692ed2faa18b42ad86b90db21c843af8ab514fa2adc360972d15251d7e2ad898315162a344e685ef0d2a1b040af875f14f5260e4bf89df02be260628785a892ff082430b82970bde51e43de887331da25f6332999a92f72a0c5678aad0e422b9c57286950bde60da4b1c1ef303516a6c02932d00ee21dc4b14441839a16a4c3140198096006448d426da44e082436785ef0c2e0a5c372887310d621dc3d08821104648d4398954304da613cc289805071e0e2c073844103c260324bcc2912f3525de36997fc85cb1a74172497587f250924b4c5fb12d125ce30c939c92e3143c372496d86e2))) (q (ReplayFast.packedGroup 6 0x1b2c32f86cc88171b94778910704d62d6a178c17f0302378211ac17d02fe36fa020c43317c62e9c61083930f921cb4b4a80410dc906c69e28c6a813f08d40d887090e1a018c2a484f909f61b6461a8239049a17a433c88170366123424b84330816027c08082f0986b19e42c9c2c905f10b3e2088c55186a164c166c63f278908d60d8870d00c613e436c84e5047e091c11a85e90cf20be416782cd0f125afc6308402999f173c12a41b18362125c03182b50cf319e4bd78366836319e43c4877f0e3a177c1ac836705f206c40d98937063919e627c86790b9e093430591f712760d2c17c97cb075a1e2233cc06309f218e467b87890efe2f84ab9867918e233fa5f0c6d912761c341a582f9102e02840b6467999ee1dfc3c4854909f213ec27295730e3a177c3078d01051a08fc17c96a101aa038421986791777166c5d7cccf18952e065c08bae8cf310cc5d38c210cf22ea634a869b0d3a2eea5d3d0b321a2387486a8eb31e66431c20a8183336119e65f18c21333621cc43b88210e6219141c98ba708d619e42858563144d19e6797867920c60b7c5d44ba7974e0cac020867917c12e9e5c08ba69a031dfc3c4825502d20d6c17e831c99ff55cc94a977504a933de24b80630db233dc1a686b92a8933f60c18e0c99ef018c677c2b506cd164e65f859321a232f60c18e1c994b32941c1838921493296898838520ed318e14d8c62992b437488482df1e9132261bd94bc98ef0a6c14b8b16976f3db42338fe097331754c1243e19c9a4674876918d2332447c07583e0970318e45dc8599176d2d5614b8a8d16b60a1c5aa4b7782822dda2cec59d22b12dde0a38cbc96bb60c431f8c8496b72e845bb8b91170224b45cc4b5799123c925aaca8d16b62d545ae892d16ad06b60a0966f001206b2615cca518ed1cce790873320d5309684d915d0712449a59bc5ef0be62cda610cc2518563082646c04d0096011c75c48c9919218fc1c482a299033ef4054c41b015131c61f9930e988f00e401e80371ba9164e61a8411990231c21eac5930822475c1ea91c68b3b0e148c34395809a311a058cc951df204f47914021804242a485b90ab2186385c8418fb5072a10740f4813d2841008602680491fdd002e4648c810b3a02c40058021221d32161c3838922d90f8620e83e0854732345f48e46804323246408c850041035607c8a030546035406d802d013e0f34c9a4cb1928e117a054c4bb0151232665888c8804344340108e28996304ec0a38fc50c7e3f6a642cc810b3a002a640c0ef190931c664280f301d6385a052cc7b07ca302439c80a5190232b4b6a8fc0800f0124023800718e130c66258433199d0d9607083651862431c84181ed19610d961b28f2a93530e1c4d4403b807200ec01b8dca983f11841f58cd2963f026c2324b199f0246ecb6a8fec93530a6c14b8b17163e2c8c58c86ab1351166e6778afd0b222be2208c3d70821164e2cd85a30b26307a656ccad03ca07b48784cef8b32654a3c4c67d0f1133b6bce91f699d7175ccba4ca98c7216ac6548c912115232609d81471fa90fde46483f7119933a6bea965099bb658c8619083200613f464fca9b06562bca630d827199118f631c8c9f0c7a18fc6308b4d0d2a1b84438881d19b9339e7dc8fbb1f4e14a47494c8d991a4432189d0750c7e4342093c313024d339614b8a8108d629fa66fcc3d2dbd1bf69fa86fc99bb0e243664cb99972456266dc2973311333e665846b199d33667fc8ea520ea14a483b4cd38c662f462328461080e0f320d6c0f103221de43bd8739035a104237ecccb199e11ac5e8903123223f8437e919a999f2b245628ac3125a2afa665cadb15aa2b6454b963115a5332647688d911f6234c49688e6998f42c475590af215614a48004c7381de31ca5e8c0f117a133162f7859918c932fe65f8f2a990701bc4ab4c49989231ca61acc35190532ae07880e31d9532961c483871eb9327e6398c6a824f32940934c7b828231ea63bcf4b070a3d1a635cc77096e31aa62acfb51e56430ccb190b72d9a400a61fc3a1000a093c11e96bf0bd10d1e1a38690986b30d485b8fb51e5630fc8634c518e0a551261ac63f186931260798c548ac307fc62843e187c2158464f8c48991b18fc8b8459d816201240038de71f963f3c2ce8fc881633314646400b828e0eac663803d001650843bc8743002232ac0588e2e998f38b40349018986b30d41eb90bc998b0f741f2913a998707940f690e2997f3c8431f8f32997b3d1c31f8f66997741ac31f908a99730e2488f4cb7afde449a65ac39b079132ce1bf831a898b13149ab951c9963499425f8fb4995f06bc1cb926e995b439c0f3917e9957051c4a44ca983ca07b48324ca780a607c40434ca5994a3f4a644d07d05be4182640cc811ece079c79c4c8183ca07b479f436599123cbc1b28e811df237247918c811e65322607380f11d0130c60708c3106261d743a28ca71912421c70789c91d4d329e8688eb313923872618c0e118623a4a652c2df1f85328e0238e98993f327c3a14ca1a94a408a2cec4172dda00843a1859d193f1f5c1d34c9d828605148bd4573975615ca641cf2120ce41e40f08c82992f03b40788e1e98eb03c463a4c958286050409c8fb086171d743a2830a992316942ce8595183d280e0278a02991f037c070804f010d) (q (ReplayFast.packedGroup 6 0x27ca168c3d28660f2434986a5005a0e6c058807d017216d405289d913ae27544f198ff13a502c63c280bc814b4f14bef86cd0c7e0294b128940814b2f5c849409f803e01cc2a4804109ca009c31c85ab278a1b3431f821301373db40b89030803f001c27c863909ca08dc124971f013e007c013c9dd13b6275c4ea892d13c1007e00382370c7213e4b8f8249013e1524020859b1631001e039854909f213ec02082250c720b0c00f86b50c5a50b461e943307921a9462380310066583c09a82512e3e4c6cbef80b103e2280c647836503221ddc3bc877b26a61d6400381271ba208ccb2580a51e29007e2a48041058601cc27d8639047216ac174801f04a2009c08d809b00fa207c09a411b88220b0c50d8c3b2cde04147f3409b80c6026a013c041003e0a8c2058a450a92104412882c305d218e42d5823900e61c7c27c84fb00c61bdc272810100c208cc0a08027010e07640d981ef191a046a013c1a3004d007e27c84fb01aa007c2a4804105860ba431c85ab047201cc38f84fb00c61bdc27280e100c2075c0ec8c8703e207dc64697d9081608cc0a0811b8dfa18e42d591f7023604d424f810307aa594a119cde11f423e747478c7d1f21075e37b854900e618e42d5804105860ba403080e104721c7c27d806303ae55f4b06809b1876276c4f189e113ba58c462241d78dee152403986390b56010416182e900c2038411c871f09ca090c38f8be30dee152403986390b56010416182e900c2038400f828d047213e427d80630db2014404382a5138a190c423881d1146075c64691f7026a157c9ec82328abf0ba431c85ab00c6139408d8305026a127c08183d50abe37847d08f9d1d1e3e4420d953a8abf0504b298cad0abe0cb433c48a3805e04d238ec77f0e39007e2a4804105860ba431c85ab047201cc38f84f909f6018c37b84e5003e559c0fb8a03191e018404d824398762eec0d1c2db1889026e09a802f091e0ad40dc407389f6010404d81a32d4201cc27c8063048602e4451954f084e1e243bf8a4903f207bc1904b19a13646a40bf8f7491474ab40b442438082026c04a84f90c72317ca97973b128a228c27c96a10e3e1524272824285b30ad4b12424380c6166c15a863900fa16d484d80df175d084e836863f2125068e04a85df0e1a0b640b44073813613e427d806300821b6431c80fd2e4208dc1248ca70ac254bc04f82132d4252c43c4877f05f6068c98d8072842703f4a9780950db2177438286350f0a4a5caa283a91905026e27c80410c72026cb9582128137010412196a10a92094431c8c710546102c16182e901350a8e2ea94708137094427c84fb2e760a8c964809b009e2514c6a86a5037201f49f84a1ba1aa387486390d1190242f2151c41104a2040484d8c4b14360b0c52481d903f202c465b82a294934ee40434a458b9e622a121c4f90c72090c451d42d25920f22161c2c32f7e05fc0c08dd085873844bbc8f248487018c16182430866125c15a81f72e7606e2121c2c303ee090c03186d9114608cc36c80a12595228e38681692e7651340dc42c389f218e494a871f0a9213ec02084e5003e5f6420596a111460ba41618a1ba5920eb2161c7890efe0bec38e931b05860d940708c309147228c84d82f12351228e61097bf0abe14442cc859117b9010629e804085d318e417446cd8d9a228c82a81711f39228e0bf81751e391b3665f900902f243422bed42f013d02c663d80b08a531b347998e1d02ee4022174ca45149108e61f583ce84275f2c1e4942c82db08e4a31402188220084838411b82a23132030d009218e4344759852921a9010638f84f90c72018c020824f00c2228c3528cdf05d20d6c11e824f048a018c27c86d9013e046c628857c823713e41e786a50a9213ec37b84e509565464247816d026a286c63981b11992166c625888b19ca02dc05c811b1282084a50dccbf18aa339c66383130b3604e420a90bd2d2240220b6c09502d9228e36c83672c4a1ae497697af05a21774a978733aa8a10c2030c061008208f4127806309f21b6431c87330d6a18b42f4942b12451cce31c85aa80c30104125859309f20104127823d013e018c36c836700c2125c24f857d0e0a48922bec23d296230fa04fc6d92fbe4fd465a857c80c301041b3824b049e0914bd784f9079e1dfca8c878900c615245f080950e3a177421880bd01be018404f8c850c7e06b61c4838722c9027e79d8bd318fe3244c188c2b02fe06b2030cca9197e427c65d83130286018431f90b3217a10544514061a0de41e483b8ea50e6611245c0404189f218e404f95c1013e018c27d804103fa0d6c17780610d97125c15a440b8c1610da030c4f90d4a30f49fa854909f6139421984ab091e01840b486cb08151b3642c82f11f391b2e9fa84112faa04d42cd8ce51895102e21993c50756287c50d8a15143224b450940618d4a12ac24784f9187a4fd416d84fb197e05a4205813518aa18fc189900902f20182205c433278a0eac83c8a45143d07f61b38337042a4bb40fc8cce8083027c19380630a9213e427d86d909ca0a3498d81fd0d4a0d6c17482b50d725f545018c8f187a551424793f50866010409a8be3138a0c9c2cd86430816211c4228303103a1cb458c86792f9a4ecc57e440b97c627143218847108a213c40e872d0e620e2c205855f0cf3) (ReplayFast.packedGroup 6 0x88c0d682f106d213e42a195e70e12006c36c830305fe5f7c9f080408037088cbea8005044615241788007035a0da42fb95e70e12104427d84f90a8618cc36c801b009e049cbef830f03a607349268945019e021a093c36909ca0404347927106425854093410180c612ac348962f24920b4c658401b8202118460f801b039a5f7a178c00504465ec2119c06309f613e431986d90202118423289e92dae01542ea85e7080e102465798d50f123102111c531000906c6891906d030238aa0d6d69d0c661194ab58409017d01062fb86392dbe50b402040d5880202963038436801b04f4006406184460b4cab84017a13e06b45e940058a7a00141198016800b13e40028639000e0294030949b285a01f4a6996e080c318e429e80a52ae608cc2a1824300c6152400380052d3a1bdc9fa96e1005a00c424692432c265e2416c80df01aa018422d81b0814b08cc2a485430c7213942d5859b01490a1e16599088467150c031871f0a7a001400386d906d20dac1658233050e0b3c1a782f129621c72178c6d90b9e17743828732850f1c7c00383690a7a5eba119c71f000e0da429e80052ed25eba005c00b1ca205cc81a40139596143c5604005800a08cc31c80130a7a55cc2a182438c5a1ad4a1786a5187a4fd42c3830303f108ce31c854900261a9400382390a8614f4031801f000a0b34294863931ee150c161853d2eee05a40204005800a004c003871f06d21a9429e82330d060dec19992ed0602087c49b42338026150c03182b4800b004c003871f06d21a942a18063003e00143bf8c88800b004c1d080050d95084e1788f9d02fa39da0fcc2f324e25a343c441d783ae15f40c0817f1b9902a6a19942c810b05f470440138e3e152400980070c7213941b5854309f20b0c2199433285a009a00bd77702d1004e00386d90c72150c2a4871f00c60dac16180130e12005c186928f05fe4c740fc954503360f8200bc0070a7a18e429480130e1a150c003871f00c614f427d86d90c7202a40428135005e00a4bea93d9002d021629e97d50a861524003871f06d60b0c29e801301521c3459b86390db213941098243010a318c5a68c770c7e0a1a054c36b2eed02160549123224a38ac88e8fc709760212109c0632dc200b4019839b002f1834c3740138a861524003871f06d60b0c59b853d09f618e437b84e52ae6004c1869625263a5f54bbb80db02d2084c09a801705d22d52109c2130586139431e8bb68027001c29e86390a52004a0cdc9d508d6274a054d099212e384484880a91f65004e2a480070e3e0dac2a1853d09f213ec2089573058618e42729777002631c45de89e9280a049e2af8127188a59bc64a81071351004e20882330586084c0cd81271c962ddc20d80132e2908d611a8e8a8afb38cc0be8f5286270c4c938455f85e62d5c63b906c8427084c84d4529afaa0aca22dc29b13950e569e2863f0d990c4e4da82f2859f0d2c1b442cd859249c2151d615033e0c72128d3f50afa50cc675424782f2400a039c0490729018666e807300c106ce1c39168833706cc0cd41fd870e0e2471e41b9848e4e9a0d9c8a716ba45d20cdc313218505b642c8f1902e63772003c543000d007e0a8801e804305c40b98de0801706040ba8dfa800f001c29e800b004233a4ab541279e920e247ad40218016001c29e84f90c6618e462f96dd19a6118423286b50786102405e80fd0042553cca396b503362514b0786a531a9035609382428043002c00386330a7a5b742328409017a01f427c8639049616d429e84f919a655cc35a863308ca5ad4b5f878906060be438f87ba8017001c005860b2f9d002e29e84f909f6001c2a4852900160084c9a80d50d6a49243bf40d58c7213ec27c8021326a05b4ba480d5026a00c418a954882db05b4ca3825082db07fc50140d5804264d402786330db218e40d7878901aa1a9417d81b309564f84043811b819e316206ac021326a0b0c06a8a03263658e206ac25105fa5f7caa482e9006606e44cc8c248043115416682a28017018c38f853d09f6001c0058135004219d400f40218c661b64ac586a50235002e35c852900c61c7c29e84f9000e18cc36c8639001616ac010993502da0f0c97583672b5e55343c482f880431154a16400b800e5d2429480630e3e1b6400593f507865ad422d92eb06ce1a94c6a868f06060be2005c0072e921c7c29e84f90db2002cc9a92490f12157c9f0400b8a52013c29e84f909f6001c2a48455001603545cc400b8812018c38f84f90db25afc005836718ae205a005c23f08225d2438f853d09f60d6c1a582fd03fa305c01082cf00160ba44648c4a8a53001c29e84f90c6618e4669846108ca1ad4c139573081214a4bec99472d6a066c1818947128a0c5464481692c5d14a629e84f9000e334c38f85288abf1a943dd45298c66119420485e7304e18e429486a512a649344a28c592e9514a63dd957287ab37b40be8f0286cb385c0c190c2859b64d423097d903ee280a010cc47278a14a431f802107125ea2152cdd903023e32121ccb9212508ce2ce909283df05f40bf8e6483af41d467e8f20834702dc05c8784824f0b3458c411ba5da0d9a003c53d000d029658c8026813f08dc12485e880e718fc66c404185d2046a00fc6d9026a1ae4ac5400780e61c7c2a484f909f6010431c8007003e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4a1b2cdd703023e120b6c16d072a0d946fa81831e110d960bd81791b910a9615283651e550a96152817d02fe39a22b0c5ed0be629ba189c313037910467458dbf02ee3a8217fc17905fd07e68f38ff523e247748e684430fbd00864d88168801707e48e940058042001400594430db2104494486812b12307a208c02108225464002800b288608e428484e50a320fbc2b14411882215b204ec09d20f510465f8802087df2fccaf88ef487530da41b3824b05f10bb67bb817f213908ce07380f31d8d009e100823302f22702010c0210a2e0014005855102aa5e140108639000a002ca2185ab0a8a10cc176924927de139404282010466060ca2180268427145c2a8419b8426434465e8f3280c36714c2d402180160014ab280050016510c030863909f24a5420884e507de05a4010819a80c30014cda80050016510c31c85ab000a002c208856100c205a438d93fc80c30ea4030456d801600142a84561800a002ca2186390b5615822b1cadb15b2477c56a4561800a10441d4800b2886307c272819a81d703ac0769146882315140aa80050016510c31c81932f0a03dc5de8085040208cc0c180050016510c60f823908220ba48f5441197e6106c509425f84be4272030c41100c2080425b89c087530ea403042f1a74a300c1788f1e87970f2c350836687970f2c1b3445b9be605f478344498bde17c451043ef801600144d8433393620d9a176c5452acd09460aa978483f3112477241cba0ae3e7c0bb8e788017072c00585312a31002e31c800b03f2072ca6283f30062007422d41f98a6e0014128853f0016072c04a96b12c2607e2128c3ef0a62002c002860b04a214fc19941f9846607e403082012daa0bb21f7c00b07de13e4298856127ea0f241bd97ca8ac3001400581cb0a6214fc272952f01fa0184119820102fe009a1f7c005265e14fc0058333ad62166c77b91f321b23fdc7d280e32da9072e199800b0c7214c429b92c908665b841f796df0a62002c96496e10a6e14fc9fa800509ca166c0e580268abf39f486c817d1f49116e1f996de86670ccc0b4800a875302140be820086670dec29b853f0a620014272932f0c7216ac0cd859b039767148f941ad82fa38e20d1d0c91cda05f47c94065808205e47fe400b86661c4403285370a7e14c4005800509ca13ec27c830126e2546431c89e113c6275c4ea8695283a277405481a30b7606b407e8ca72fbd068e44a845b052e02e40d189cd010e072c49143338a6214dc29f8005265e1394013830186660c047cf81751e3d019600585370a6214fc219943307de001431c83a901525b7c08d82e91cfa43647d2806520b914a60b890388957182c11e85e8893f04e40a18fdc84931004b8041cd84924552080c061138204040b881cc881341ec1c2911887c3184430b8a88872b21640b681750302371a199c30102e205fc82b4301979a402a17fc1831bf50bee0bb8e5485e305f470542ed9fee3f4431f8ff2849343f42b6913e848718fc8e041f998e63122006c0e5001907d68f38f9302f2412a0d6c0fd0ac1004e00985110026143457a400b8a6e07d428f80052d4607e427c853f0a6200140fa8639035a002cbcf9721049208dcb3480292f12018c298853f09f613e40d6800503ea1b64005979f18be03f41248ca72f461c4c0b5831a835b07d400282470c724f1462d940d061a090c997419f833e06b2123c061138205d4119400b80164272042ce391cfa18fc7364021a74a166c01080851e3d07d629b81f4840308047ac41f583ea001412392910c72217cb524247800a07d429f82230a3e046c0fc41f583ea1a8429f8639000a139429884f9187a50b4b6f89c1046601840ba819a84033e9431f8f9283f327844ec89d313ae4f8c4f141f589f213ec29f853100c6147c00281f503f208041238563033e11ac0094247840227644e9850b13c507e600284e5265e07e4a8c824683f318e40fc819b278a067c1ca940d04b1091e272811b033727540cd89d913ae1fbc4ee4233a3ce454431f91f2833f067c1238f2a84470914bcf4201a3ce066cc34997883eb59fc0fa41f983f245048618387236107e60cd93c514aa434c77990571f3e3fd4134924083eb528467741d3852e550a0cfc19f0359046ece2811a839b3d6431f8fa482db05b434541ada08e3e340b890c2833f05fc0ba8f14824f43247c981712095046e0b690d28203270403081711f25033e1aa8368813b3d640b8902281273e347348177208d0186929907a808305fc0ba8f0e800f0bb40cf4005800e088c002863325da05a200fd73b2772006e0b38947163d001e38f8223000e18e429485490446001431980070a86018c0d6801b003e1a94bd791f706d60db42fb80408037001c0028223035a150c2a486330c720bc41b485f700364fbc219849f092e4924ab9924d06da0184aa681f9008301044e84061a4921ad418796b6803715240038005044606b417883690bee006c33a86a501265a641b6804193c2272c4e7882713b5006e00382f106d2001411181ad0a86018c27d84f90a9218cc36c8639003608cc02087092faa0184b658201281a5b6417f895f02360bea030c04f02020184347832113d2074c067894480c3013c03186912c5e1834169809d129e033c03041018b6604040fa868f0641010600282232bcd006e2a48007000a) (ReplayFast.packedGroup 6 0x1ace34a86c4801f1ac428785230906003a337c6950d5a143c15f87dd28ed19b6ccb997d0e01199e287864182be62a41b88077240a4a2c19f45c98cda199c33785c90a0918eec8e92a12971165635498648adf1ef450544bd8a22320a236c29704da4bfc994443f870660521d8d8b90ffa666a105c5590d9e17bc34a85910d56666c634887310e220dc410881d0ae215bc32098150d8a07741d8846f087e052c39b88230f1e082410581c0841b0edc30d86b30ab2120c29083fb12fe204440787f1106e1ffc228844b116e21ec25e84c10c7611b42ca970d1252209c3a7820d018d32e63978875297132de8ca9193096a3f7a65ac50f10cd324691a836f306662824bfc52119211f76435880b10e21b3c241850f2fc51e9e241815f0a42324c64842dd903a1a642f6859905ba1f72244c36f12fd00662c886ab0ab21b5434c832b057e64a465a977310ba121c24487b90f4e0d0c170820d0416006265ac6992b6132c628793e519510cfe19f97fa9953057c2878ca90b7a140a656c481094d32a6370886b1016057c28785030a02172c338929e84db0dbc13647edb24a1fb495a4ca5891a51aa064c0e701913256bc78324909f46947f484b523591e5e422884f0f721e5c398974e84eb17c413a4c93857e1a642e4c6d50b9132460af97b4991f120cc5844298d624ecc2fa887310e2578c41b881d085132369d986e10bfa29ba214c58d085265a2644c297190f1644634442989661b1204cc0c1248610a4a588603013210c2642c1ef2175320e91392d499031a54af794b898ff120c4c54c7d8c5631ee15397648ddb05b437685f698e714344ba4c7186be66b2380c371279a1c0228ec70330ee60ea06ac51d01a924ae1b9892a98d7646407e95dd2a5d271e4e3905a85db0bb48d54529a13a14a47bb44c5808e13124bcce35030645323c2c5e508c90bf6cdc98e084871e1417e90e903c6445a100c24322690216100897901090e76c98924907393196a7086010c120aca630c77b18723cb262fc1df03d243f20cec19d1219316e1688c5a84630fb411889e885fb07ac17e4c5b92a20d6262cd8fb25e1315e01c80371ba13156046808f1b8531466288387070a404a628d0170712409a626c5d50bba195a625c13f028a3bfa624d87b20e642841c4912c988b175c2ef8656988366bc8944c3fb17e216a61ec105177d30ee2cc88fe848351bca9741f7848207da61bc13f02963ec261ac14702763f5a618c4b912a5128e34184a2984b19d47604c2180fe614a501ca03161d307e352953e982f04f47db4c11984e1dd2606d96726bd300e34a948297fb1aa4ac786c697ef1a5c3634bf3ab5e195a5f4c6133132141a5f1caad15ca2afc2078a6a934317bc30989a097c317d4af14bdd8c322f5e2fe89a097a717ec3d94237ad8e615c2ef82372ec92f364ed89e10b1a27725ddc60525c92ede2ea85dd0cb12ebeb4e80bf013211925d3cfa31cf605f486b43d587aa3ee25ccd05b1cf605dc7d14235846a3aba5c0cf7d207605dc72d4b7786e64ea4c364b5d96ba3cc470d8177200d2dd674882671e892d765ae8f1b02e6377a5aec17d02e2381a0d9c8a70366421a5adc6a906e20afcc63920686c30b441b0831e96af189cbb2415782ae4c6a1b0c1572c4a586c4a083608367229c0d9983096ab46fc1c19182969b072418d4b37809e01542304b1f855e0daa4a3c94708c90aa615482ab010d0abe15682af010d2c661b8837314f929261b98a8e948b18a4be3845e9437180cc334a0b86de63b2433d2cf0dc621ac405920110cd280e1b8837316cd03662fd80d888b7116c7df49c18bda571a139d3d504e50d1e057834706cd09f613e927a936b19f418e49a98c2618445844265a20a09941348ebc835b06b47ac499982e23d7a4cac40127a925e60bb89c092b363cc588495390960ee43b442fd83ce07b460b82fd21b5253e7c5817d1ccd23ae484994111d524b608894c485af1a3416b48c98d2a4aca451c0ed17d10456347811490b307c49624573828215ca413c6d33085207e2fa8c64857707fc15d481781ce26523f7c5f312f1103e2f8840e8827149420947df86f24c6221dc13908751eee298956a8f131ae4644478583d2330a3bdc141186d07ee0fd8b748ef318a49f747338c2e51e238ec0491a9d1c4e34e934a8e2300e4a2f406981d201a2384c61123b51c1635d89588b3b324c2ce8cf08487090c8d946cb8d9605a2255d6b309551bf67c2904302ee3992366c093088e1042204c44723cd096612c840922691b2e36d94868d1736cc0c18e80861703b418544ab8956490a33cd1e92aba454a20ecfa3030639ea1b2c41d23c639d420b91ca83df07bc1b2463d994a44548b5838721111836a8c96512dba5a7420098a68bc330442f085250a462fda2f0cbfd0a4e30322b6d2a9255e22aa2aec55d0ab617842ec99328ac715b41ca85632b11179eb6e99b72d39107620e8e61082a39aa20ec41b083a47122ddc5cf0bae0a0a079c0f301e203bc8a140f3a0ee03cc862459d82fe05c46664395872a16740ba81811c0d1676803817b1c35019607880e31dcd01060328f2500823dc2032c065212e05c481a457d8afa167480381791e611676505817f1e3515f68298f9b02e2433a2b6cedd19e5158e67a8d9f02ea33421cace7520a605cc86743139abe05d466041f783ee)) (q (ReplayFast.packedGroup 6 0x2b62080c101188714a411182f097d352e45644b7f959211ac56c4a538d52656a49ad89d32462dfa3fec6a90d622b9a3e1cacd08d62b723d8d7b7050d1e461b889d08e3b278c4b689d08d1b354472e468195b611ac565463f87ca18fa32fc4f30f21194e03e87fc8bb3148c5f445d18c42336224fc327093d018e30b806285af181416b41158d0604522aec50b25564c1432f83f90cd24f0c27f455b896a1c72293c62b0f85000e0048002834f039c49a400183060002031c36f25190116022806282fb105423f4045834e176402285430a8a17442938a530ca605f4621963682fb150c52985450bb21744329817d2c6d149e0d385d9008a150c2a285d124d6670c66a41a7834e01142a18d64834f01142a185d90d1a17440d38223048a294c28d865318a60daa0d3c5430ab617642e8926b0b5634f434087b1034e14dc2798da70aba149a66ac55b0b5658da37acbbd0de932660738cea86270c4c6714c5398de643a0beccf9193205c40be8cd53232314a677ce7319de3e620dbc99f036e0be2675c44519d535ae66d982288af115c31496750cb135a68348f4502fa389a324c649328934064a284a699f739bc680904c98bf335c67d81751b45305662f8c149ac734c42d581009ac312bc6894d5d954261f45454d3196162c345878a8b1a1b1aa4ce34ce19be63eb40bb8f068ddf1bbc9734c439886338264acc95063d3136626890d04a9028e0518166802b142428f8aa115e22c3400a8b0e8d1701ec11ad4a50f11060611a81810d15321601580230052085c4ad43999a625acc1cc4c3782be2ada4a9d41912a51936324864d014130d66868ea8982f429c7c18171208116c62d8865a836b00ac0da42ff85fe37440bd8f0e83df32140f78f2903063852471cc37186a305c842456991c615a447e4d5b9ab62ada603cc071591356e0af8af29a07018c6814d59a7964f9c05e466f96162b945868aa1156a19bc5784d578a1e40d26a9c6a92b6a1b226a8cf7f02fa42926a7c1451a25254e85c8f351d6a3efca148953217d35361b3852898bb18ac154926a893f127c62e4d4ba332111c76a4d49a3023da40c18e489a8b35148d54d47842a51226a2ce5503063dda6a1d0391eee05e48d54d419eda39340be9092827b077c09e4d2b891634acaff413d827a237269dcf5920f605fc8a84c9b9936335c0b88cfa84cb099489a90fd04d63b1a2ebc5d7272506860d09844967715ec59d44279eba060c71e4399884e0e6269ccf5b1c76060c8ad4d359a5651b20c0c18102fe36b2144c447051107f60fe8e289a67052c0a18f6e8ef71b6cc2c413f8ef604fa698c23d049e17a2631cc63161534be1f1805c9a5b45041c19174929b136c02a894c8bcf10ccbce85e7277d34ae33a867b09b9349e073844729dd34267288d092069348ebc98d2302f605e46e74d239bf2060c7864ce59ffe05e47934bbd8c12181cbb4400b977a002a630cce5036530e661c817f02ea3c4a61ccf8502e2410a5dec443088e3b8209fcc3918c204fc77c479189161e4497d463f8c7e11fa118c2310af62ef25d5cbab21820f7c8554bab87c60f748564999a052266484145738ae62eac6914d1d9a3a425261bc149186d346e68d8fb29a4b14643924d23a10a050c0a38f2c9a3f111c76f4d199a32425204dc09b21253476c3990329a373bf40be8dea9a333dbc0be8e4e9a2f456c83e817f1eb52e2e2c885991715345624598bb3099344e1f1805a9a2340947ad817120f9343674381711d3d342e8d184b91fc934260bb8f709a0f3da481781771c9134161c18b809a0752c42524d0182ee3e5267fc32b0d522dda67ec6a906560afc1b895c92abd33de1af95dc99eb0dcc65e920330c933ce1e596a299df05dc82842758c5a1ad413a43d19f2a432c0be8e6e847308e41e849438d521a544a14ceb87ae515200ac01528f5302ea67830097f70d8caee469f8d3e0cac5fe4be989062fa23f6c50d0fd91f963f291b897eb3d94722818322f925e64bc8f548a4f149c292852317e9149e5fd8527181533a66748ceb02fe05d47864cebafca3d8a674cffb210e05e47914ce7a0d605fc7a34ce582fe30aa628cf5d02fe41fa5b9cb731ec6421c0be8e4296e7642c0bf81811b9d2dc66288ffa92832dcc291852516e10c96192831f2c3625025aacb5522a52d6658e8b8516b22e1c3d58b82965761b4442873106e62ddc1c78cbd052e2c2c1958b2a99bf05b41a58dd299bb14648ff4cd986e66194943937892ef18a4b4e93c1175d18762ac861d12ed334ec36959310fa580c5374cd18a1e57e459a4ccf903a1cc4c94992d0b120a34b7b4cc982e20b8a019c0330799331ec60947c97631a5434e8bb087a34ccc1e847df8d7a1f7a21bc603086d330e1db87f1106e1144c48929899830a9c65fc62b31f932f61b99316966b20c4a5c94a716692ecea5c947717650b9e053817d05ce09523eac7d508f932ee405923524252d162918b44992717cc1488205045d320e30087230de124a62418c93191d22dea0d981490b356a405383f5086d0d160af83f90a1a17241a2466d8c3e0fec292815f0cd91e9e35687a6901f1aa44ce45c98cc217223fec85903fe5f7a3eece5f237a060c7c147858c5266ccb6e87848f1f559c219924927dd1cde29194da8e030a5c2f8873283a708241b781d289af0a9cb7b84d7315d) (q (ReplayFast.packedGroup 6 0x5894cb04221808a1a4c314860502d2498410a973b02b6270c6269465054e1a341b98a8f14fe1ed454241bb80b2147429c8509037605a41b4822112560da40b489770bed0886ad2903702e23dca0ddc0590a3a14e428481bb04421c244ccc999142b2ba42918af493332cd443592010ffa61b46ba852329662a12384cb15166a21cc3cd8acd14f260ec675422180b2147429c81bb0e121424408822110fa1cb459a896995b6187c671422192d202fc110835506da1ff437f49698a722d72384c0590a3a14e40dd897716b906ee284976903761c24495d4eb0826178460786950fa32b44cc88ace8e1314240ad892b0e122b6c574992715e91c260ad8b3510d6202c90092bd15a24ae456f4435966a21ac4059201257a10d437d41bbae76056c314801b29f225a41b581bb12561f44384852315d11f463fe8cd3243229ec5438a610fa229fa00dd73b003525a6a7c836b138524ae58a8b0116262bdc5668aeb0d2e31fa28ec0590aa61474495851f125f14243b8c8110f621dc45798aaf32be2bb2495c0450a6a18a4bb28c7b0c0a142436d8c851886147c0ad924f09521a4c408892f15ea2ba44958a8e925f1b8c43587fd10164804c3692bd150920464088b148a3b14740b488b786d214a23d8caf515d22d1455c47718ffa1dc434a94fb241e32a4556477195fa2b2439e8ae68a3b1dc428e836b0a5114763b885530a3e22dc3d88acb14ee1ff428e94b3151d1ec645b851f0a121ff417887b1017e08840678b3506da520245bcb150a3e20423b8c55302b6147c28488b7162a2bd45658ae914ee1ff41fc98bf0ee2338ca298795070e5f0a45bc15b0a3e142440887fd166a21ac4059201257a1bfc9928373107f2bbc4d18a84902335cc57b47ed8a0620fc1fc8bd48e132f646098bb50fa22d02239d32515dd11262cb8b788847288ca7d8a1484eb057c19f4263890633420aec695314621c440e8873104217bc8ef891d0e125eccc0a804b03ba11cc6bb405980b22c3402c89df00b22bc402c8b0b0d2a14240ae8ac70bf61b9c435880b246a098c13a8ae5278e1a945508afb2c622c0c316957306da635c9768ab484eb0fe421c8c8f02b65ebc55a42638a3e14bc9eb8ae482bb016458585090e4a154c28f815d161e2b9465a852d15ad0576a7d93e317d5016602c89e313b214240ae89e10d2a628c43988371042274c13a826313ae122cc2683af090e27741e389db125e2752131c893111e1a54c51887310424f8c3af8197b01e065a107c5310a5e083a0aec5090e4a154c28f826302b909d628f852f27c6275a131c695314621c440e8873106e274c22489e51a9a184c968855d0916275428f83c71afa2772107ca13320628520aeca1f0aba297202cc05915ea01642848b111596083c131827515d2122c35b984d25f60ebc25486930d4a2a94195815d160e0f1cab98681060a4564a32899884eb2c4424182752f4a323c0ad97af157109d62f8881110425f5454798510b322bfa131cacb07f2147c298852f15b61a0413a8ae8841f2b2c1fc85f116221c9458a8bdb0aa6184c354852d0a3e1bec56d8681110221f43f690c90fd64b340c6842282bb22dc24340598a1217bc02c815d15e62b0434a98a310e61fc441b8821041e237c46d97d5150a09b49498aaf2f622b42107cac10a3e14c42978ad119f22b7c13198b90b120ebc9fa8aee832f1a54c518871103a21cc41085ef0d9e18442c891df123a1c24bd99815096213a40ef955a82bb142439285530a3e250a02cc5091afe1a54c5188730fe220dc4108d510a721c9402c848b309a0ebc243815d15865d5cbea8a7e82bb61341d7815d02b6057c10783c72f5e1d7c1318aaa82bb1a543af87b480b31a54c51886b101621cc41b8059157e05740ad815f2f5e2aa20aed903157a120c21c850107ea64d41d784870ebd016634a98a310e61fac1fc896900b2056c0ae815f032e5ebc3af93e31559083ebd78ab2832f1a54c518871103a21cc410886b0bde1b3c308859123be2474384980f2f666054a9395f30296012c0ef8197041e5c7202cc3f90d2a628c435880b00b1121e3558cd480b35e942818669090e1d7c34a98a310e22074439883723be1c2466a9815029601626a8c695314621ac900880b10e61fac2f785530a3e62746a885310a5e1e7c1fc8d711b0a140a6a8c51f159a35441fc852d0a062b742358d85a19205ccc104d7f8bde14246bf85390e4a2b244b8887310d620844058d8515ce122cc0f929330a22b641e3859a9b0b0fe4647843930262ada6bfc5ef0aa635fc6c1c5310a5e2b9c6c0c96515b135fe28f8ac90aba2c4a6bec5911af71afcaf5465f8222197a6bcc67d278d35de0a58d129aeb52cc5414c01a00251848014423884658ec2814275b20611344088275160d2f6e58a861319c52f260b48bdb17924d34825494395e6250c57b4bdb97b611ac6004d7396262b349f18aea8f3f2b2455f8abd0d2a1e7a6b8c5310a3e2dfc23593e32a3535be3978875289e2bea6b2caf1001e2b926a8caeb15ee2c5456694730bde25c24baca41144225d451a4d4d93b2274c4f189d713ca148c2ae4273a4f6011407c8272998f2bdc5668cc7154d34f631b96dd04461184b8d828493274c844c98abc99f32b04bfb8ad099d752cc5484ce395ea2ba46398aca99b305a46a64cd58c22627a629cae72572) (ReplayFast.packedGroup 6 0x1cbc43a999913b515662fd8a07147e52e4435885f192227aa293ca8d150a4f8c54144698bee5b7461a43458156016439086272ba6061e0b4852918865d941b440ab8156061c4f141e78c321634af5418788d201640f380ab0a4e0d143c889e113a614242fd8c03030e5a7a1a2cd790a1227842ac969f13a6061e2458629078e0d1434a850927d221c440e8873106e17ec4ee81870dbd15664e986950d5217ec9f48c0310e221ac1b68373103a48044e6991d264a18aca59975d068a28aa293c0ab13c911a6055850908d2297c5108a41146a294c4ba848307f2148cc9386210c3213fc51789ef14a21cbc44186ff06e222845074469815614240c282e393ca047e224811e830b27944f0869508464fa44359201089264740c282e28893275c29189d8830b1a542fd93e9180621ac1b99201139a22840c241e7815614240f3852d13c6147c22443bf877e1e443548c030b6e1c72224c9e5077e18ec4ea41e78a1202ac28f81e714be28845208a5b146a294c24183f909fe1cbc44194ad0e0625cc1b889ef14a21f7c50741e78a1202ac28f81e7023f047c3c889e1180617ec211c423142d0efe50f8a3f25a628b2171ca27144a4f8c50941e78a1202ac29a82e314a6147cc6e81e70dca21ac900870311422732171c51f023d0b8650f8a3f26da28ca0f3d8dd023e1b94396887d030b4c944ee411f9446290c525873d146d034ea5c94a717dd02ae06984af00b21424055811f15962bd447e8b1112020fe4354818515b6187cc9c92cf0cda1494440887f10fa2ae43f887a9103a4b3436d93210ce20efc2c48173160e1aec23a8749154a0ebc195920705c2114422582e303ce039c6a743bf808a64a44bd4185891618a429683c7068a2c1c0b983bf06da0dc40c28ab8877f122c95f83af0d7e13620b9c58d15fd047e02c80d30156306c284811f0d521a54a5c94d110e621ac41b880b240248d40b983bf0aa61474224836d06e2149c2348aaf25a62aaa293c559196a2a145778aaf0a4e06fc4308aec8ab301142458aab0d7e243c665451d958232d455e4469808a18946bc81852592197cb6d952d06a211d4377877a88934b7c95385c50c3e2b445408ad524260f0e4d18aaa877f52e443592352402147c31d94f3264a2a0455587df15a905ce28494b910d648d4900880b10e2207443988370d521a54a68848b0c5214b41e38345030e4b7c0b98ac4830f122c29683c70c520db41b8818516322acc30c86bf25f61364af58131075e0efc2c482a90aea06fc6228282830b011436d8d790d820d4a0b9c5fb0d2a1aa4a1a92df0b8a2bbc544921329662aca08fc48b0a122b2457985fb294e0fe4969887310d62b6490086290a5a0f1c1a28b050ab2186435792df12da208c1b68ab7040635e41ac40ab9836034c02c8509162a2c4c57b8acd297217ec1fc887310ee1cc42f1844915ba05cc5d580ab02b628a436d851d071a0db46bc835306b211d410197ff161102aea5c88770e6221d43b98871103a1a544848905095e262c0c281870cd202ac9e386770d4a14745538393023e1f420b9d4b910e2207443987eb0bf61a54484890515ee122c257818d031e1c4c51481730db6608428e846907861b1c364877100b50f0e022866b0d4e0f0c4878aa68fa31b1c4d686c88e2752e443b873110d648d44058871103a1a544848905095e262c3348713070a1b1c3648b790ee31684580471392122414257833f15761b6c28e86c70d920e2c0f58b78889352e4438881d15ee122c31483c7068a2c242248a290db61474a078b008a3b0114195851c8e131aac19685970d8d1126a5c88750ee6300435594b910e2207434a8909120a12bc0c78709070a1b1c22486c88e130114a5c886b246a202c245833f15761afc4878b012c622a9a2f1c509297221ac4058695159a2bdc257851f0a7214b44c987b515ba19c451485e31756432485a90cd082e048470f8fbf2dba134ca1445e3808a1b6c56685fb078614763608aa687870cac38943458cbe006a129c0ed168d06ee094863b15922bcc5468ab70bf60d12094cabd17a62b62069c509025224ac02c851d0a7206ec09482530a12034c1e184a9142a15e42918aaf0bc62a6a1e1c50901a618a416b835306da0f0c50a94b30c831ff42f0852315e6671c54245e18ffa2a0c5d894d087872bac58a8b13154e1ab4a5c8871199e21da069c62929f25edc2548a150ffa15e42918aaf15da0dc44b693ad0c422bbc54291fb07865d8c26b80d3006915e6556864115bd12a65758b1516262bdc56684830d2a28a44c542538a124b2449e8253008a53ac2f096db181e1aa434a974129a22502129c04502d2085449e92c92e76056c30285090c5232145dd895b249e53e4254869304421ff450a8357054e5bdc626890d1a7a094a1abc6e329a221ac54198bf150908865758b1515ee120c663412983760164284812904421dc4bdb8509102225a43468c530d2a18ec3e842218c0a01140b492c92db6498430788110ffa338c9838ad10c762bca094c0590376147429c8221125e011431486050a120b5c10a92612f6e0d641ab840706da20445ae96dd04461e1423097092c4a0ebcb7f85790af60c8409487fd0dfe21fc34687ff15d226cc57a468d90fa1cb44068bb2844318a40b4801b05ae123ca7c8111095219d440882212dba6564a9784612e12)))) (q (q (ReplayFast.packedGroup 6 0x4892188c0452b110c3e022926e85fb0114ab142b5808a0ad2170c04524b90b4e022954484c70114916424f808a4a02120c045255908860229260841f011447241fb808a17a20ddc0450d21005628b8014832f268c4e6412982be2aaa086d4b92b3e2c2a04dc1331299016658594fb15c90056022810d0db2016424c84a1002a14bc35b809b062e4bea00ac10d002a142409481970a721c844f1888f13a2277c449826d2faa27320cbc55313c614244eb89e1032e285c65c820e832f14c40cb8559144d065e28f93e2825301642508499021a047e02295ec821b005402c8499021a047c09489e513c614244f087910d2a065c50b85fb18061b7cb4f83c71475065e34a879113a2065cb4f89d3078e17ec36f89dc832f62a4a2841298a12147c29689e5077e278a08fc10d002a14240dd811f1442290451a8a5b141e148c2418371269e48cca56410d808a01642508499002a1424094922d037604344ba8621032d04360dd8a530892043443e86ff06e6065a0ddc0ab00f5065ea5989cc830f294c0c3810d10fa4c120c3ca3d1616295ca7d8a30825301140ad80590942126400a8509245a0114055807b025221f499292250d7a2772094c07b259a04343f68a40821b1cb496682e108461a549f440ab8892279203dca3714be288c52193e314b9005602280590942126400a807b0a5e1adc42b92fb0622026eab985331a2901ee02280590942126400a86d90a1202ac2a9872100f605a435c82b50d220d9c16a82d30bee026c68e84692dba011c0869433025255cc33781fb0bde2dfc09388730fd620841fb818708d6111c3cf8ac0830f2b5455e8197159d04a602286d90d721a4415a97d50e1a5b641878d1129d219bc0fd8b7f138a0cac36198111191043631989468157011400a853900b2126403d82b519b101ee022805909421264af680148037149c53f4015802a01642848499003601ec08687b1162901ee03d85530e4a02ac086c6bf017f06bc26c40ab824e21ac900880b09521ff40558579257253ec568986d150a0a9c0d7845e81572b2455b8af3191e2b9a03dc3a100f62bd45658a77157202b42ff8207295e32ec3f4407b82d2154c1d080ab0e4a0da42fb8d1d12ee02fc06081af005201ec08698bd24ee1362086c1350af232dc2598d0a803701642508499002a142400d80450aa61c940868b15025248b46714129808a181430786210c3e49845478adb080e0a9c5f9410d808a154c392810d245a0114093886b2402202c438881d10e620dc3f586390db60e84912899b0d7a1a9c47581bb0252061ca5982a72e824b2422f96da83772b344828af716262bac5538b090bf6107ca579921240e139cc94859701da13a49b741a38c56639a0c3c5e129f661b4542412995922a8c579896b15cd049ea538be8821b0114165944d06b6243c1839270803701642508499002a0e84284801b008a02ac1b582d1245a4864c8489c30c82285200dc0590942126400a8509008a48b400d40d3815a108200dc3a1003602ac4cc8b5d017e0304016946e81572b3458a8af701a629e42fd80aa803701142a98725121e1a9c16586db02b65da408682cf024e2f044cd801b19c61864583401b82b62cd4439886b10ee1fac40592010e62061cc3681290036104c28e8c53159e2b4434a991e80375cec1d086290036118408880d103462914146997106360c9c1c586f903762b7c55f8a6b167a30120ddc52315e62bbc0dbcaed0d2a10a20d1c3f1133e257c19a81b6830f4af4239412986ae1a545464127959a2c5457b8aeb07f2098a086c15b1222350468c89c333560f8c68d84b5177e2b7c55f8ae9021a0fe466840ab815a4adca57401580b200540558221024e14e463e851f0a120e040d18187182e183c31481bb1819049e02285390a3e142424c812705e214a464d81a302521b0428f81a319361ec41648bc10aea04046b24129808a093c28f82410a5a07ec1cc868d0c1e1bec09486a9196a2bca120c7fd0cde2f6c309930712850886055801500b2088430280450a7212642508c43274648b429a42218a72142424c84a118860114a5992250d7a358a0fdc681161907863e18b0e8157005429c80ab116d068e5668b1515ee2c4c34a8a290f6902ae055801500b2011429c8499094248b429a834505e102ae00a80ab0a7222da055c0150a721424621809d2966336c6984015808a14e402c8499094205a40f08015245a01143028639042a5cec49e8535087a18a49e58bbb08ae256ccd9845301c2040c08881a30156254a00ac04502d2128424c8539245a4b240b4815b0a3e20443fe82410a3e142412f835b044200520f0c04502d2016425084990a72142421a922d008a18e4bb492c92e7614d421e81a304be325c1a786cb133607ec32d82fd0abe0f6ccb88569298611f46b481110fee012c0f0813f0e7107ee02297690346325c12f843d0c7224f40fd95750f1a115c4ad878112a6040c055c13f08b6253c09583d701561da221ac0452ed224f40ad851f04be0d341b586cb0d4e10d4b0085750abe256459a886b10164804cea92bd260a2bc221ac811178215d42af8959086a184c30c8b028aeb267c908422197b60884346930488bf18a4b7b845f080e56ba1a2c6292dba620c0d7885081571f8c23e4059868a278c1a280ab00b21c842a9851f31de275c4ec89d326da) (q (ReplayFast.packedGroup 6 0x2aec566860f0775040636b84f301aa4dc4188853d05c503e611980ed2ca238e206cc5312b661e3a065c51701b24dc4c6289cd030a147c29880cb080210dc21983a1060e0bc45ce83b91749032e28b80d901961554c6280f9081a03ecb288193094a4d1c041814d085a040453e882f1a8e497c24c810d23d6478477b8ff7034e47ba080c517046e0402065c0d9139a061429f84fb09f2084c0658603337a4e8c1578100819703649b88517318a03e44e681850a6214fc1099651045e139428f840d087a29f415b81c9024e0ac40658d470c5e1172117c0d9139a4dc428b98c5030a14c429f821309f213ec272851f081a10f403e8c7901fa4f9c15b82b101960e8417842138a2e01820c2c517318a152c10984fb2b060b8a06cc51701b214b427998f1045e03ec0c2422f8a2e036429684f331e2080cbe795832e0d080e0a68d34830b064c0a68d2a81b303e420080d90c5256f4390818504062dac1208b24840703e41178b6316da080c5b0422f8c5210041208b1d1636080c593418581b256f4390818517222e0c5c98b7b0407003c4e641858a2e036461983a1080210dc053872101f217e40c293b3103e21cc43585890f36480450d828d045e080c2e283c70db62d8c5b6939d16c106160c280d981b22a3c18b80f9122e1c7c1d0840b16ce0d1c5b6440b922e0e8430380d5044a145c5a4969d05c6147c2058b93173e2e8c3d58b5e88172a2c1dcca8710ca2a3218bc0d90a2e0ee438f831716490ee607c85170e4a577448b83a1081610d41a3835d322a2d6458d852307710d1e5b18b610a460d1a21acb6d322a2c9a1dcc3470772645458d440b96ce645459043b98d62120c3699897110221fc3a5834706ba645458b8a6f05ba2c8a1a3cb6510ca2da206cc6dd0a2e1c943dd831701b21b7439285312ca20acc5308a8b000a0a6c2a689cd2c12143cbd543178f761004b28840a860f2e0c5c28b8910ca2e1a178c50f05e22e4c5cf8ba30b321eba178c80d126a2a2a171c51708021f84232970724c6176c2ef84992f39043608693af172a16645cb412789ca16ac15882b70a1e049c8f942b797222e745d094db1749032e28780ca85632e0c5c28b8729b62e22065d0d323ce3bcc8e68c7507ba11dc3fb87f30fae4d5c06583a28393273449e8c5e824f04349d78b9b172a2e5c39b8b7c821b2e3c5c58b8c81f303e45478127021a03549b880a70e3e2a444c38a8a824f03e40c2410d81f2145c093810d030b56f454741278802102c06a8b24821b2984b2887bb01f22a445428517021a2a2c54786130d0a2a344078a7a8203180c31493a3056e4c2207cc0f915222a14080810d82be2732080d951150d03e628b84010f7659442058433086e0e845458a8d0d2a3234439874b2b2e2a1a06ccb830a2e10043dd8b872ca210cc21b83a1198a2e12068c15f1aad01ee07384450771006e00d85ff0a6e55bc1b689b110be1ae429b9985000a142428b8495056a036200dc517003501665488297161d006e00d85ff0a6e1b74284807b093a125427c80d1174e271c6d4952f32b2025421a807d0d7a16cc408867900b1034600d85ff0dba125424e850900f614dc272810d10d6480406880f90c9a040418b86a70d7a61b454491df151903e6086887310421b7425483170d7a2c3ccea954715210346284801b00f60434438881d0aea17fc36e84f9092a127427d85370c6e03e43268101068e268c1bc821b2d422f44068808703922d340b5978a820305a466c852905e2326c08082c907522f04ce840f98dba125424e84e509520c5c4d186a733aa1acc589401b8bfe14dc36e850909f6145c24e849509f20b8c18b86a70ba6061400d812710d6480407c852904be46b404a976932b235642ba40f98dde2c7c32c93a30c1e15d437d8810803714240c2849d092a0c5c35e86a700360b34294825f060e5d0cbb4401b85a21b6c36e835b024e03e4435857524022044381801a81f319242bf80f918de0ac22e9c6db18fa4864154857f06d50b8e28b85370dba14240b485d307020b8c64d865e8ba713e424a84fb0dba31f462e82a906d2174c32d857f2d964f6a2bfc57f0cb516c629b85fe830f1184b8993ee80f71b74055818700f515fe1648bc1133e16c21a3c21b188614a44e382f10aea5b7431b828508c22f449518baf0afe5edc1a3465f988614a44e385d7176e033c293857480b3016457840d995422a2c55a80d9158d1936572852315e119263148bd08aeb53ac2ba8413a9d6104c2918ace8c8318841b9891284431814110426d84da011c0e945ff8a3200522fbd81d23f917a699d84ec8bc75dec71545e1852e16444644579903a35ea2bac41315a115a62928ada8abf057c55c4045808a19222acc0450c99154e02287848133011404c4533808a319211bc045046d027e022809e8a4f01145dd451d808a307a1a3c045068d12ae02284aa89a3011436544a1808a5b8a0dcc045037112660228cae85b3011416c4473808a2d4a13cc04504f111a6022878088bf0114360445d808a52c222dc04508b9115e022892688a70114c9f4435808a2242214c04532f5108e02295da88430114b20441f808a256a203c04525b50fde02292fc8143011405043f1808a561a1e3c0452d8d0efe022890e87330114b594117808a045a1abc04509a10d16022949e866b0114ac54317808a) (ReplayFast.packedGroup 6 0x34fc25784791fa2130c26682c90375053e0c5855482830b6c12c83e507763f440a096a1061a132c18481cd0b0a27720a0c25907763f440a78f59028200e48a599ab095e0c2419b96cb21fa07648aa804b07b663aa1ddcf5907ca119a12cc3bb04b10f960c58d3a84b3062c12c43db81e2451a1ddc18b28ca4f6a1dcc1411eb106d68a38081029a05540a9813701f606d21ced13f17f230c20dad14b1eb20f8c11991191fa20c8c87281b5184e1d5a0dac43b05b644a4925824b03690c8e082832305be5baa1cac139020a12fc09181d90eba1d8449f8c4f0fb21f9c8aa913d074e16849b14389896a2d1a1b2c3dd175904c609886bf09ea1372148c7150ae9081610282910e650d1e559815f13b9027e30184010c524f9c1cc809f2c250c5e20d84ee860f14c42a842f78bfe153a00ec52f00390bc62c8858b17950b8e3fc832f0719005629d853700290ade35f831c85634c94424851f2845091e1b7938e80d3103c0344243a46a480429294f2848308244c186610cca22b42b740e381c603c422742378c22321a117c29b14cd051e36d845e80d3184c2f98207130e0a6c41e88a9071619141c781e507ca051c034421396b6139415f8699195a17020fac5890b2265b20f0c6950d5261820e4c5ff0a99070697993b2837b1ee4396897d1415069e13381c116962452080ca01143e27cc5ad8a22816b1ac49ce852309064a12042c1010d42146405a86f3034e0d74378860926e256f427c84fb09e60784030853f2f0a064c0e4807d01be589407b8c2117fe06f402b8243075a06bc6a4803b00624b241f783db2bf607d4042849f26dd07863048bbd1815072608086a10a3202d437981a706ba1bc430493712b7a13ec27980610a7e5e140c9807d01ee30840de9707039215d40028ac6839319e487a8b32834f040428c86a1016a1bc430486f326e256f40b481a704460304a678c21048e2b1c578850d149e415a0d3c10109e605a428c86a1016a1bc430493712b7a13ec0e481e1023614fcbc2819301ee3084b838213034e2b1a109c0050cf2104c5e441e183c2084c59980051671078659f80051685072608084f30a321a8405a86f10c124dc40e481e114da084e0b4850d20ae057c53241e196622cbc5a28b2c8393040427981690a3202d49b881a715822afc5a28aa8834f02b473c8e0b030b05e46f1412782be2692080d5bd09e6040400289de8203278408084f32b7a139405589df29b6276a080c4f30482146435080b50de218249b895bd09ca297452c89e71446292c2cc829b2bbe072443185c52be902d6279871f024e146405a815b01560904ade84e5020226f44f289e1030a21fc40e9207139d0616c4e89de8203056c12084e5034e277c0808791255221fc40e8185141a481c10989f0830b27840f0920713961a144e74101a69a284205ac1270e3e152429e95bd0a3213cc27280ab020205a48039037034e02d44ef89e50d0a09043c892a910fa1ee40c282131419061641e89ca816b412482986dd09ca0d8c05a8184834f28f45218a3f045e281a05ac22501e2103428a881b0fc61d1405a8e07048a407c1c4863f205a553482c410189ca13cc28c95bd0e3e049c29e84f9046e181c0808b4913be02ac12082b1034e290a158c61313aa1bec43f881d056e481c51f82b114650ade4fb89f505630fec2ec4237b22a02ac11b89bd22424b24bb483ad06da0d945118a1d143e573450c4237815627640c2c241046e29645188b0b030a27f2120ca53146e1ab452e4237834e184c37d887f103a08dc1fc85d91466481c4fa41a7946e29744ff8483034e481ca058506846f27cc9038a1e845f0dc4ae68a38842713944de8a050a46536c50441e1853617cc30983712d26081c207856d0f8e210ca8985a307160e3c32283fb065e1df20e4d5df0c8e218a0d3c3f507f2288c525860708620e844574185987e481a093c1270e3e2bdc27995bd034e19340938af3034e061438f85490a7a146427984e50c2615d40e48a9b16b61a641958aaf1aa664541b98a6d2ede20fa0e4cac10d0a29b414d840f155e26f41ae8b4922424864bb481b10b9e14ccb8341a7824e2bcc09395bd15e21394a6d8aec830b049c38f95bd09e613940808ad115ee2b7c5798af105ee2bb2093c71f0a9214f4ade851909e6072410981270202104c2be4127824e148c2be412796261ab40f085750dda2b3428683f90dae0c442309707030a26f40938a290b922aea0c2c6a1030a645451481a683c32b3428686a1072a158c82991e314520784c8a818508c1084e38f85490a7a1a8428c84f302d264541098c6b177a1bd4bb48803169251940809625082618f2109c4f30a3214f42a4871f0392056c24184e504264eec2ba852302022b345898aa72f4a1ab4a059206842705a41ae82c2839356f428c84f3039208bc5de8ae715ca05a4c8a8b49042508be0e4871f2b7a14642798ae715ca2bac11b8acf0cda08bc55642378dae0c4438f84f315d62b9c29e86a12b7a1464272810108c208dcc8a81848393152429e8519277607243764237955a2f8c5ad8685153108bec8a89bd042729ac54c87ab15c1072638f95bd0a3213ec2798ae715ca05a42ba9915020229ac55f829b015a14347288e3306ba4c6c54c832b1c85069e5758abb154e2c4c4948acc830b2ebc317839c824f1a145a48baf14f2))) (q (ReplayFast.packedGroup 6 0x9644a8375041226344704023b30e609c44a8055004a008c29785310e42059c1ce88ed11b2234c46388e1076e057c822440bab7a240a1f2c3e326dd084e350821287b71aa4b9143bb84220a9c31593d0873b1ae41bd839c877314c459b43a79a3e47421d1d67b2a52246a1cec2d126b90e6eb4988430f050e6602a804f00a23fbc2238e94872b12e4775438980aa014c1abc62529d10c6630f8bd6817f55a405f84a4861b27344ed89df2eb62782005c00b1ddd091e5fb8327117d090e14b824283f710040fd42438bde1b5430b820906de090c37086610cca091c50580c32fa61ef2121c2090c2e1b54439886b0f4248d4aa1983301865f4a119c5f10c3907ee30581fa843b318c07c41db8be264a4ae297f683a314ec2d841cd8be6081c42c8986838f2c3c0daca7916022a9c3d58b12833b217c4e6415186e22bcc46f8af10d524aa4440887f10fa22143cd88210f521ee4398806914da1a1464f8a9b071a0afc34c8cc927fd053e0af866d15b22b5c35486132baa26741038a970d0a29a20a0d23506721bdc4ec8791048653cc96f89d501564bd44ee413b83d207b432141358a321a8464189de80f30e6403c40f98566000206cc48b0d7e06ea060d4432712345204ec6a9042501a6309837100d24b0a02fc6bf264e07548fd863103a208741e2870512ae04cc888404b86ae138201ec675094500ce1f1957e80630fb459d857b006500060188001229605147ac4001806200041dc907a800314fc00084f3007a02748a8902322a613f4ab78f5915ee05e42244001806200047e88f5902860c1488c403d80623d640a2914b09e600047e8809d0b1e050483d4031813a017c83d814f013a017c83d804b229645440008fd1228e154418b84c71c7200f421e8151026a546401896e117f100f604e805f20f60f948a8914712921dd49ab83171c7203c469f94ef0079017e025914b09e6012c8a5853f228e00047e8809d22a2163c8118f5902f206d2025cf5909ca02742aa809d09ca152c0008fd101b202748a880391a7e11a48a383e30276408c0bc96fd020e5a143ab8759018212bc39f8e39060a57ec017830921fa012c02f96532c66076c8aa890d21c9017e87e8d3f00be03e4119825d0b765464a9c891b038e116c872819d039904ee8a380011fa20364cd5830d0a5a0e2206cc09d22a213940008fd101b25bf4811813b0b1e0c64296830d228e0e2680a8232863302742a5430d80023f442c784af029a044404e915105d614b48a3901517f22d1c206841b07b504ee04e84e50aa9036604e87590eee036483d8d3b0619036606c80011fa244640608e390ec21f9c3ae80391a7e451c1f184eb095e57ec09d8057262230545f6831511360c64127413b9a7e0c4206cc0c11c7234fc8a38311046503063b087e70eba1d14272809d22a200047e891470aaa0f8c20d814d09d624e42578ca0813b03048a584f30182452c2a2914700023f447ac96a1013a41ec07884b7204503060008fd100a213942ff853b01b212bc0008fd10b1e408c8a383e322a634fc7ac83891c7203ec18880571d8e08cc22394ef01921d3c206813b01810e260008fd10b1e408c8a38177036b454c0da8ec7088e2754cda80aa836b322c05541ad828a13aa06cc0011fa2014427285ff228e0f8c29d91531a7e03641888ec70466111c4969023011e4dcc3a78805267a13ac0a5911882773d6499e8039028a4464894824b17da1ce206cc0011fa2014427285ff029a560c0008fd100a213942ff8e390a76454c8a38ec7088e5b947ac814507c6004606c874e8003451c000907b01e204ec7ac8011035a03ae608819080233d64000907b01e200448a59705204600041dd853722a603ac25d913f07d612bc83d8d3f225205a41a7834b226a0e140da952f2ed20d6cb129118836b10bc964830e81d700041dd853722a634fc42587690ed61d443e2912906223b1c22388170a560dcca32913480233d64000907b01e20eec69f84e507c60c442ff8ec700aa0e72000d1470002408c08580110a7615148a9914b096a071206cc80509d502c6016839b016100460088f58807b0c4476340118002408c8a881790272042c8a381230eae1d749ab87450022452c2a583e32d0612bc25c913f007a44f420a89391c7203eca9c8233036a0e5201ed66d28663b1c1198740802304e40009023021605e409187610ff6451c29f91532cee144c25d840d082a44fc0d7913c80033d640089151228e00047638139020a10d2008d1470a7615148a9914b1eb212d41f18c3c8003451c69f8311202a38e421e80eb1eb204e40828001227e0f5c01e801122a100f620d818308ee60fc0914011a28e000489f83d71eb2041429d854522a6452c25d8bbe80033d6469f8311202a000489e845922a606bc71c851722a263140c180d9015500067ac81050272451c2058d3f08ba00441888e3901d600048a8853b0a8a454c1c4914a8023451c7ac8139020a117420583dd007a012411984772f2e1fdc3fa81d90eb61f5c21d83a707460b6c0d4801121ca55e4216445d887a4054763844722a614ec8a88435882610b671c81b52489104e0c195332a95102e206841707b75be471c43bba0f6053c83d83e5228e03c4b434259897204820a7d02302830f940a08259029d0c364a4914684b3273c7ac82592d42532c7e842598d4a) (q (ReplayFast.packedGroup 6 0x2ac10f801f08aa021c35f813309c507460cb819d13c608e44359201026a27940e8888905fa27320e8c19703a208540ce89e3047221ac9008873106e1d2c09a89e513ba1d9c96f986d06da27344ed858b25825d4c0df81a50b7609520cbc19d13c608e4435920110e6208409a89e5051a065c4ee86af0c3261b44e682a713be17bcb0b8642832f065c186c19d13c608e44359201026a0bf44f241d1826a27940ce89e303a2273411c886b24020bf61b9859513c1084e2c4949d2d3d074636d8311033a278c11c8873106e04d44f289a306f248644ee8767266e09144ef8281037e4b044ed41bb833a278c11c886b246a480409a89e5037653cc4e841bb833a278c09a89e5047221ac90081bb292e27320ddc19d13c604d44f2823910d6480499281d0833b06ec0ce89cb139e276c09a89e513c21aa4c3e9599139a1624aa98bcc83a3268c4ee41bb8a3227848ff813513ca1aa40ce89cf06be27443c88212833b06744b389ca833b56f4112819d13a60b2409a89e513be0a6c20789d106ba06ec4f041c38a72151c2a181c88377277c09a89e513b60c340dd9590833b272c30386a50a3656b40ce89de83770db4a01419d826a27945a489d1039a103c4e94135833a272c060872113be278409a89cf0f56276a09ac13513c606744e585fd01821c844ef829b13c25a5443988212f66277431686b50db206ec4e88489139a117c15a91fb05920dfcbea88c3091a0f0400e41bb826a278c0ce89cb0bfa030439089df05362784b4a887310425ecc4ee86b510d6202c23a83bf13ae070c4ec837b0ebe0d54ba4815b2f6a27520cec19d3032278409a89e3139e1a740dd80c1026a278cccd81d08377273c195813513c61a740ce80c110e621c4410881d0376074639089de837704d44f1981513ba06ecaa38196837716644ed419d826a278c0ce89cd0d7206ec4e7869d042218d406097d506fe147c29789d70e4214c44ef89d913aa17bc30a999b07f621cc4108cc3264e27720ddc1d113a61b6431a82fd080a1a9416481bb2ec601aa0e8c6a50db20b240dd848113b204d44f1850b294e21ac405984b269d06764e880c1026a278c447872113be09bc4ed40c1818214c40ce89df13aa04d44f1885f2bfa27344e88623041227641fd881313b5067609a89e313c21a542f7819d2bc221120cec13513c607442c49547033908e69d989da83a3275411c89d30712275c4f0813513c61a540e843898a5e030211cc0c1047214bc4eb423993c212bc09a89e313b617d434d86cf0a2e276424182390c5a4fd4984943313be001428b84a484731ab425789db0aae27544ee8bcd076e65fc8f08833106e08e4412885310c61a9447c89ce83a363fc4ec40c181820744a21839907122f348fa4399826a278c36c839913be1edc4e989e10182275c0e893e313b10e664f081d12886277431c8591329d0e264eb89dd13aa55b443641d183a2275c060d5b913be4e24245944313ba04d44f184f3309a03041d7927f13c21a9424384a5139e20cc284872d109907464ec852103a104d609a86b913b2568430389d307f2276c38f85190c12173c99887171322275428f852f13ae2784235861513960a6c31c844d2b3a00044ee83a10ca6643c5ff41d1b36a2752005c00b03a1017e005805e86ef002c2d842f780160bda0e4c00b0391005600580148037002c00d4375801617fa19fc00b1a010b5e0058c5a8553002c15442af80160aba124c00b05ad090e005889e8467002c20f420b8016255a0b5c00b02d5074e005969a8387002c4a840c380164c4a043c00b073d01c6005894a80df002c420406d8016100a035c00b128900d6005803480a3002c043404f8f460dda012c15f0bde143c4b8886b101648d419f40238d725f5401197b12d320db40128a8f14fa17bc0274025804a008cbd8861700a22ae414b8055956e262463440518d725a641b6863300a201543de980915e9015610487a10e0226140e940518d7218cc244402580465ec431997d5004a2a24583824315650096bea83e100465ec4319802515722a3c1048af530121ef43d081d301864efc1198aca804b008cbd886b92d320db4bea85ef004a29f4027ca8d2d2a032c4358a850026202c91a8274804b5ec431982970486321c55b4023afaa2b6c540802515aa008c56c4025afaa2a0435c95730c5a0dec2448aaa8047185c644400b8016008c036806b0326009428c854c804b0214005c04f00aa008c230806d00d601bc03881c30016234c481890b004a6724470400b80a2082c00588d88417013c02a802308c2234a005c1c300a20014c13802300aa013c48188ed004a0edc005820b23aa11ac28b88ca841701540278399096a0e9a011c05100462254036806b00de01c410588f5110e2364485982707720dd2105c51f00a2008c44a8055009e23d446c86130d62082c46988e10df631cc44088cb1042118c12488ed1176233c473420b80a21bdc44640518046015402888f509e6136ca03820a86eb23b446988e1041a0e74463420b920617bc036806b00de01c4297852d12162384469802525a1070e01188f480a71854105402583862252011c025009e014c9c3802308162254036806b00de01c448588bb11f634340e1c50f11c100961c48023081601b4035806f00e2242c47688c711f6186434a802511760eec0e198871165) (ReplayFast.packedGroup 6 0x4b476b87692dba1f8c3e9416b83ee14a412f80cd07d605bc44c80fd02d60ec4877416f819a07dc84e800118824f6c0ee8303220503360fb909d073a01347f48f77027200e4024816f1dae0a0412f82ed0a52467c005825b235a1ce4223874f2f2e4dbc066840d052e6564894428183ee42741ce8279809a3fa41de8f7682df05bc8cf825b83ee42741ce804d1fd23ddc09c83dd231e03ac0fb849b05d905be0fb909d073a01347f48f77027200e4024816f247507de02f854502aa49146a2416f9ace044e188825e80f70f5c03d40e9883603a445195110fea0a7423f40ab89e60bda026c3a7233e01348d681131dae111c055411380be3ddc6b383110226058e17d9038815702ac8d28f77028a467c1f1814d03265e1407b80fb00023b5c72a8163231609a426281e903ba0e248af416380020c1418a9103182a099c2624113ac1248640b740ab8a8a46ac02691ad09e6163c81c919f1ace57ec08181131a86058c8c782d30d7202aa0b1c04d235a13f41ee841502c501361d3853f009a07dc129ce5501da467a0fbc04d1ace0c44046ced701ce467a026d1a5011a395412990391eee041c140915f02960c2412d9197009a0f64b2981e903ca44a40fb90ee84b7094c81c8107074e03ec140915f02960c240a69539073e015cb2981d903da24fc8d7408d8502457c8d2814b04a60c2481c83a7029a02348cb84d3073e0bac0818f77233e0c2c20b918f073609e4b29408d8502457c8d2814b07b200dc026808d26221d7412990392a623dda046c25320720234184828104f2096c8cf4253874e163c08894c51caa134c8cb828122be5ac469991a5095e14ec8d5919f08360e6412942819ace11a433e830505020c2408881692a5a0d42184c3a70a76350a140c3bb1dae0e9c0a6830523160c24881826b139a5e1414043bb874e0ee60a6958284b7096c8c743a7874e017a07cc22501f109e68af81e504f243ba1d8c1e522bd0e9e294892d04bd0e7e1f1919e873b03c48cf4279a2be359c0ef81e903da440c8948279235d0e6e02680572cda465a1ccc43d088a405476b43898612440a13cd8d12e0609e2185c30b2a6105fe7b5817f211d0d5640e88090d4a632434789a686930f8c25a827686531a641b8832b11490c3e1ba855485af17b461d41c79452335a05fc48b017d042608481070a09067629698b2823f56f44de99150d42108ca59811f033a062c0e387fd05ae29d467a8a8c85af062c3fe8b2b1516298453d87ab150d0676a5995bd322a35acc8a95bd2966067415993c4823f0dec16b811e8417166414d85ed0f3a069417a832707161f3441097ed0c8d07462008456830f0d7416589a682a31a54af4943e81f318e414d80f88173103405c81750033006404281c882030a7439c4019abba0d7c4b3819d02d2062c28d840d0032184c05c810102a2061c34c8cff065633f455581d114f9061e31c814f1525054631c8151155d04065518af3030e062c61b995720b615248248101209d061e1b88ab682030f8cca6887d110a1ee439898d712c225745e3838d071e0fec23781e906521764a554019820233dc0c38cf712ce0974514890515ee2c4c5538abb00322c220c3c96715222c4c553972f157505d6a0385348203040467b8aba820302e49a6833902d205d4a0385750a6a04020bac0b90a361af436b87ad23f61db41e28405041626aa080c3390702611c81e40b98172040206aca551e22339205cd5dd06aa06744b3851b01aa0d7c05b80bb0c121b5c20080b9095618bc67983f1030e05a41c0851b010a032c0e4851f052e0dcc3e7912f02ea0d220c3c6e901aa08f405b80b90a36182436b8bf103261504041814d030e34d4999830e86ab57741af86d707e2182406a8401017212ac31780b7017628a40b486390b56166c02c9020869318e42d5859b207d0c360a992572f0a03dc98598ae85fb2a545648aa9107229fa080c10112ce2a52080c10106be3372080cacd15920b6c17e8a01020233f41b884e503160dd4350809c85fb1aa43098aa9133a057c560423986060bca0fac2c90d4a5bd425041d18a4a07d45fe41a98c260e6a077c6970d520dc415f832b19fa2d6c3d283492b9207440a487c710b606a41c5992901de167c3ed42138d2a0ec20e8c2bf06e219cc41641bbafaa150442f41418d3a17eca1a4135a37a0e0c8c040878d521a54359885d10b653dc3dc872d2402481427e86fe80bf06744f1813513ca05044ef823910d648044f0989d089204d44f2814113be06744f1823910d648044f084ed06da62740dd89dd0c26021c4e585fd10e620840e8805f139907460dd89dd033a278c09a814113be021c4e5823910e6208410987ee837704d44f2819d13c605044ef8613010e272c14d8c8713c105060a0830d139905060a089dd026a06ecb4f98b7015506ee0ce89e3047221ac900813513ca06ec4ea991d13c106ee4ec814113ba06ecc5b89d6837706744f1823910d64804405813513ca1ac49b689d308021bfc229879082830674043813513ca18644f1823910d6480435792a70f2248641b586a529664c9428f862b2d3e02ac00f811904c5021e0dd89cd010e27440ce89e3047221ac9008135028227920ddc13513ca06744f1808713a2276c0cbc5f50855021e0cb81bb0a3e04d40e889df0c0a0c344e699cf06f252cc31583f72d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1afca6f831e805f529401781391ec645d47668e4322f23f6422396e5020a12d4917809082730b541c18d2d1f9a0d248a4402f805e3df47f591b522d246c4625912f0072041425a83e303d24fda049cd231a0a5eaa010c5410a8e1524010819301ee037cbca803103a60b4cbc282830272348c67d817d2f56024c16a804703d20f8c0d78575017e1034bcb8039006e37720d7c54701265eac2a48cfb0a821184b8397cf035e0f8c0be8047188e5c749b79357052e205a141c5470a9203dcbca94651a9634e496480df05aa0a4431c8c570506466476a91a103d2011c1f242918e4a1294aee83ac804300842a0829100620b4c0b4973b05c34bb449b85cc8523008438f85410a8e5e5401881d305c10086bca8021001614fc148937118b10a46010852f00165e5401881d305a60a4411a81688523528414840218042152c28c83330019008604297950062074c2a2802105c35ebc14842dd9c9a060c7b642838506448a16ac14b02863e52169c031066d0b0ec238aba853b0d9c006429186ce0332141ce2b03063d22140c315243d09fe392800c84f30ba4b118b0a83f3285458a4195a6ae00ca04dc4a517e207e404d84a509e609fc3bf819502d2163c1a5836083f312943bf84f31a8614fc0fc8283235907e6b7c8d448137129404d816904fe2fc40cac4330026072a04dc4a502aa064c07d8d4506b612940aa877f0a7e13cc27c827923e2368c14082830d4a533c2508bff03f2026c0ca8acc84f31294279853f04fe1dfc13c828300250a0625284f30a7e09fc3bf91f105020a0e2f3979d05210a06a67836b1a8909fe04284a484f33e8c20e81791a52416a04dcabf0a462b02024c3951d3500be0248ca2805300a401786bf013509c600d855084bf29e4536852314d5096e7c78f551eca377c7cb89fb07c607a401b979684a7027cc2b4217aba60da205bc6b1090650e443586e50b6e16f4a12406b8c161a94a23806b042e0cfa035c60b288e095c05b806b31b108fe390998084771c84c7e42318c0a4e8c5ab8534824f049c304865c845f2bf41958a9c824f1034093818b045e049c0c58060845f5da418041dd9bfa10547004127881a046c20681dd2ed2671409341dd809a5a8c08f83ca824f434c206811baf2a021462c404d8d4a632c1ae86f10c02013455a811b009a017c35286f10c02632c1ae86a302d2049c563411b809a1a94378860115e1013602f86a50de21804c65835d0d461a140ee816902360a6c02690570a1a29b20eec6a30d0a08bc02f86a50de21804c65835d02d2046e00085ad04465e1408d41a783ba069a101c6110bc105fe0bf918883ef337c161417d811a104203cc0a100f105be390830682d705541014131891604c20b1c2d5005e044464a413d90120b7209cc08d0d9904b69a38d028253062c63041238c56135a089c60308610266a24809881eb19f49c840eb8cf61a1c3478683091611cc18f40d78cea26d2066c2ff1a1102c60468ccd0b3a03d46368d9f0bca176c36d84651b1e111c0948ad0811b001cb6e969d0c160234058823d048a0c44b2897172a320a0c06b80cd01d603d62a08da281d74c543f081d524910336003969d016209141888d37011a03346b640d7800e5464296800706225a74b8b96510cfe5b7407a89950c16368c06b89550a92167206bc007062202346b6969d0162091469b83b9019b0e1c67840b1800e02c41dc8313062102c604680072d3a0c44b28971706260c34614408d800e02341b6969d044a0c44b28860d0db61b6412e827f145201146908d5f29b20d9c68782db12424eb41d1408d800e3334188407d949e2bc2033c4af02410136532815f14d901162af8af4800f05b41dc804501ee072c0268ddd1e0600dc0858d090a9233ec264819324ae00c4691854113da024c25a80ed07c6237409e81e503d23d0c79e80072f550136022817702da0ee46f681cb0a9233ec0a2854113da0d24049404582da03dc0c9816d1c0a01f40a98d231a120134033804480fb05b40aa8cfb029a3eac04184af096a12e482980d70df9019e04081e903be079480e900f201a001e44d8006809b03b48234045826e05b40a68fab1e323814082815519f600dc46e83e3208d001e11f80072eda5f046419396806301f49c6400d801a02346b3831104a6003606691a5009a3fa46b3803100ce213c25c9197008a00340898f772a72265c0b1400d9eee01347f4813900ce3b5c01884af019a213c09180eb22be0c8c87791a50972465c01c80491ace002c6a18d4501f65be469488990c1608ec000886924be07a400694330e76440c058979d05c26212091c37705d903ae066804d00ce213c018800b267a3512033c045019a46940268fe9187a3dda022c0cd073e4692018c031009a3fa46178f76806303348d2804d1fd23ddc082804900625a9c8cf4031809a3fa47bb81050272048c3b087e70eba1f8c06691a50972465c42784af1ace019c2788279213a03ac8af988503d2077c1f691292206499c018823104e20112075c06703b2054c07591af03d6169489480ff189e14ec8c7919f02fa46aa075c153009a3fa47bb810502720fb48cf80d703a63b5c72a84130a7646aa066c04d1fd23ddc09c81f7213a0e7407580cd02d6465a066c1f705da002c8d6919f04be0334033909d073a01347f48f77020a04e422184bb112e) (ReplayFast.packedGroup 6 0xa6cace8a9c8033024428d81390dee56f400c832b015d006609c80910a3656f437b8019015f2a5c55089f907f61494c8e866d0172220443e8a9314c62084966811f2585006609c86f70d32053c057861f07f61494c8e8bfd10fa4b3408f8ab502ea577400c8362823f108c08f815b2c0e2b942cc8ae0815f1bdc56b80b914d21eac5694091827202440578569154a2b6c19586990c3e64743368bfd10fe2ae42c4881d15fe503c2cc8b07161a268c31289af151d02be04881390d52143c33394b9196a343434a8871152e2aac540881d065664a42c480af15ae18acc8682a7338102bec0a89a315a9024609c86f708020244057850f0cce003c6868aad15061b6c1f8845306d609fa057c1390d521bdc5528ae906562d1455c86db02861c9400680af06d618bc10a81fa82871004314860307ee088454791f914ed024609c86a928fe14b40488aa5160e0cac34c8619015e1de41d781732b9502be552869906561bdc3928b0d001a63cc057836b114a0fc45244091a8fe100409c850f0cce52e4686887310d620dc900809115262a7c53d863708a62ee4158409190ee1cc4438881d0a5a1aa490384e50392062c00197c5242a05341b68090827304e4588800f15ce32d456c852d0286052c27981c8829705ac00141438a5a13cc1ba8131000504e628c95bd1616184c09c8ac918e6501c5734139ab7a2c2c55186f72bba02e41b18a750536108c08f8ae702b61764c5f85cb0f2a4f3c57e41278a32049c9b88ac8820b0abcbb240eb936e017a049c50f00bd01764c6805e805f00bc0a685471be6055401785471ce600bc2a3800b1cf600bc2a38d2f1cd900be0aa809300be00bc734815b02fa05346f6813700ba39d42a08e7880bb039c144402f82b6053402f802f02f237641f180eb00ba27b2075c5411bc5024e7378ddb02f2017a019d37529aa4d9c13d8605084100be6f681791b89000e00180110a324dc408d40118006064cbca803103a60b4cbc280f7000200440178d491ed200348bb8ed11c92002c2a28c9d1276460c8bd916f088e0f8c13484c5182a07ac0f1918531a243aa017c011000200bc019800b001a24ec5aa40339a8a24ec1c187dc805f03dc0178001001a24ec01983831db500ce0008033070646ca019c00103d203dc02b844707063e0c0a180330fba0f8c2a291b6806700dc06f936f0c723084100402f8002003449d83831cbd004600080f701be66ec0088d06804305ec0c2401183d2015c049800d06ce0dac19c82d1296608941a98011062a127c67080211e3e382cb2c81830ec6072cb8e854519dd008602b810b18aa04ac3b287630ede5c740b28cef0a8a14fc0e584fd173100460f4805700221d3c3a9874d26ae1e2c3c99353004200bc6e18de31c4e05e40a1826708f65c7454682a123be2a3a017c17b02ee3a447a28b75034e246c53d8a8f03320b92010c1e900ae3c7c7518e0b2022050c05982670e7211c4150401180223a8c705901104ce2452008cc55002205dc7488b75018d00466e196a91c4d000e00897950062074c1699785000600846ec8e3f1c5e05e470082dd28ca0e0c72b402182f6060c7b68f151e9e3d7ca3283831ef1000e01080110a92064c07b80df2f2a00c40e982d32f0a00bc223800302f6060c20d80331ec224ccb68403380663c5c7b78f5128ca0e0c7bd4033806e111c023814b07c65b44bcb87f503d2077c0f293531e823cdc05982252c29000e010978505a65e5401881d30326037c07b8011005e111c0238549006637346ed8dcf03d2052c0018dc729de024cbd040039bb6052c6e681e9008e000c2578d13012723dc19588bc80070f8c2238047294a371425a800311aa4fda019d78505a65e5401881d3032603dc0088021005e151c2a480331a4634e47148e4128ca0f8c2138269102e1d3c40281ad095e12d4a528de8806700440bc803900425e1416997950062074c0c980df01ee00bc22380470a92050c0198df71c0607a41f1805b2f2e12cc20681dd31ca37fa019d7852f2a00c40e9803303da07a40ef81e51c4a38dcc688e208067050c008803900425e1416997950062074c0c980df01ee00bc22380470a9200cca52809307c6156c39d936f0d8618e46108df08127151c2a48e4f28ca309407584a68067011c2578d131c9e38c4a3283831cb100be0178db71b5a36d40bc8db11b7251941c18dba805f05ec0c18e871cfe3a14741946507063a22010c0110a82151c2a4819301ee037cbca803103a60b4cbc2802f004237040c18e8c805f3e3c0c18e6a8043011c5fa897903d226fc4f680211bbe39c401c83e32e3a016c3b184af294a59646f74021808e2fd44bc81e913da4b244df80370306106c7cb825b087a3e1c6b083c8802315042a397950062074c1699785002245f42a08547229a27b48d3946507061f92008c5470a92064c07b80df2f2a00c40e982d32f0a0084049802f095e00447be91b522d23b648d8912f0072050c02381e91a250046bc282d32f2a00c40e9819301be03dc2a485470a820084049802f095e02440889427002200cc1c18ec480670044696804705aa00cc7198ddd1cde07a401c8d128067111c023893d006e5b943a79357181205a4b9d952d02ce487c1a6831d070645248a780330aee3064050824d054500467b191751d9a390c8bc844707c6051400896e48123)) (q (ReplayFast.packedGroup 6 0x2457980c100aa2c442f78053053a360c4d840538012030457980551622143c0398077156e05a46ad905700560054029407786b60032039c00901822bcc02a8b110bde18e40068369043a5d6438d8ae70a62360202ac009024e0302029c8730f4223dc42f89b1151a09b455b4051a7fa0232027c517318900ee2c78c94806b153425384df0a6900ae37186e50cc619942df80770685008e0048725280e00245878ae500be2d14578401da666007401a86bd334e073a00ed3330799005e34a86d50b7248dcb4a400980121c840e1805f002e007401185410e1e14c4297802b009e143c5798a8500762bc2027c16900a2013c03e4051a07640d48028387070a4074815882902d9013e0158d5b02be2a1401dcad115be084c0578aee8047007402f801700121c840e1871f2faa05a40158a8b150a22e454688b50046057c287905300a61d7a015c36f005617bc01281bd15e6236c46f87c908d900ae03e898115e10076004871f003a5f54be6805f002e1c8436c8b11161a008c54782092e5e011457a8341154a1efc22f872f12fe2ba200ec01700be1c8438f870f0a6214bc5888b0d11fa2b6c5748af50f4e25fc1068aa5102a2c1c164932d11866024547401780121c7c55c805f0012005c00e85ef156e2ab4b4a887310d62084405802b006f29f4bab8ab080571ae41bf974915566484557401d80121c8455a401780121c8455a80090a5e5f5453e82970c2e0152004c71f03860dec0048327002e1e241688721005655cc29e803706a652949648083003a50b201bc6d90f12195435c86a50942020c05484a480571c7c1bd8009064e005c2e687890d721b6401b870b0056022408f896280570b441a981110056530c051940327a606e41b540378e3e0dec0048327002e17343c486b92faa5ebc015d4a50102486a00bc5cd0f12522c2978133043e55cc97697af2eee54b417089630b9e24b40f882550f19002600b82cb06f600242a095730db21ae415a81bb2f5e00dc64a802b249d00de16583450b1d005e00485410e421c7c0dd92ed2f5e5ddc2e780312f8a5e9c1b582e10f12173449681a0801301fc1bd80092ae601cc01d804f0e42070c38f801704ba086c31a92a325ee050cc8c836b16e6089413c8e4707a63b3a00bc07f06f601cc01d872103861c7c02f8b731a2e64640d98ce702523144bdc8ea70a1e09a45424009801252cc039870b06f6002410d828b254614f401d87210db2005c2d6815902220a0405181b8802f00ec2978234801314bc29e807300760dec39081c300fe00dc04a805100125c3c00b4051802e03f407940178252017a004d4a511c632ac02881d901ba005c0d98c49025230ac1f180392ce2002491d40dd8566017c5b982451a2d02560418137296a05640d98017195604a44968191012a1ddc1c393531c52272475f403783861c8401d80730a7a01fc7539083006e24b401d8788806f14bc8438e0f083642142b98f2316e600dc233906b1f6252d4a5240959d9245a48b2916718a2442c1f18e3d08360cc4074916322c20e5c00e407f8076070c674805e80e700ec1bd81c3027e038429e85310a5e249441593fd01ba036c93d88e3005a01fcb3e801703662dc4039809481c30384bd7413f827e5f520a1c143252a4fb42d9414387e6072209fd4b3291600ec298868b27e103ce5b9805e812b3fec7d89081217209648424073862e07f201dc04f2c4a0b4432a803b01b64fc41be403b809e1c7c168837b06a6013c390803b263a0dec04a870b254614bc29e865505a21ae4b0d84ad03e601cc054921a80e7070c252403b812a1c2c297853d0e42013c32a82d10d725894b0d837b03861b6410a972b06b24b249f899ab095a0f24192813f01e652d441499170372268c01d96db281a1034039805f0b36066a039c07316162c0c02f819b03de06041528597193103ce297961b0e421954168837b042a0d6496483c90d7212b4b1293f1043e222ca16978e812b013c079837b23ee177c2e795732faa5ebc16886b90087058cb12961b02ce5cec04a8c95307a3adc02140f3809e5ddc38f836a809f03cc02781432faa0deca268721038635ac159805f03ae5da4401854d05b2125c676414382860222070d7d50caa4ff2044c2cb05f1013e079837b289a1a9419c872103861b6437b8707022e059ca6180950296097408b8167012a0384044805f1ba60604063804f0ea5052e159805f1ad6075a0a1c37b289a1c840a1862d0d6a662a0a1c37b023e258c0a187070a5e04541df414392c65eb493c82ef0b99047e1bd944d0e42086c31a978c81e70deca26872103860b2c1be82b300be35ac9e240ed848a5ef2032d0c501e603b470d8065048a4262032c065218a03b4b4e8e1a80cb019486280e71d61040613a8aac81df1624178996c81af435ca678e7a816713cc29a40af8d6a1b641bf91fb03aa554cbf88cb301ae20bc12782ea812316644e0408b86d20032023c5172f3900de02383e3006e0a3c14c8195122900de045803701ce011c059935502021d0a00cc0912b7a024400c8917074204e437b80af023e03bc05c8bfa81df2ad447788f301de2bea08fc1390122146c00c8917074202bc19586070d52074408f8a8b23f26454539411f8122181c00c81d10272245c1d080af06561bdc05c8cdb0bd20dcc06540af8dee2a8430980b914c6) (q (ReplayFast.packedGroup 6 0x372008c0070022056c297852d0a3e038458a8adb1622647443e92cd015e5c9a070c52f0a5a147c287923d01c24af43978875289e14b428f8ad3323a2bf2070c50f15ba0fec281872f10ea513c5804011800e004406ec0af01722bd2057c50f015d00460038011002a3fd406e8007002a0c0206ed057021612bc29f91e7038a47b2010c0211e3e060c7054011800e00540088300817314bc296851f0a1e2bcc57b8ad10d521a5430f8be115d90046003814d09aa133cbca80310022074c28e8da318ce004a057c0070a5e2c5458886a90a5a2b6c30f8af5002a147c257866d323a2ae443f887d0db60b443d4881d259a117c06c8aff154a0064349800d0d3e0cac903801306d6167c08e8bbf23025c9c10a8ff5060a5102054c62b0c063304c7e843308620aacbc040a59846000a045c0070115028e00499b4813b001c14e4091866a5e22044cb190585021690c8a88810760ec02f4023800e0daa00ec3630019001e0038519010a4dc42aa85190235001e0048723000e022400e8023179d007600e80070012022455d401d8012001c02f8083011200740488a7901722a9c566940715d61ab4514892915ed0246003801d0012259c53c401d81220a6c2f98225000e017c04480830e46070c00486d715762c0404286d50d2e166422f8aeb0d5a028c05282b3003a554c58489a92f66571c423879709620e1419d81690139007635286d70b56308415d801c814b0a6c0b493c481470224003872300125e5401897870b6a28a40b49020813b3fe48048c212f050246112800701210226003872300122c3c003808906ba0d7c048c00903690226003805f0e46070c00486d72bba02444b3828701122ce45a78b430a1a486422f82b304be06c42a0914c81130024003808300be1c8c0e180892bba02444b3912106da1584143829b013a2f9405685e2813b0a6c16586d70b32082c3ce81a505ea0c9c1c587cb030e1a9c3568345157d024600380090112070cc8a81b481131c8c0038009161d020e391806880ff06ac90b98030455001e391800700d3013458540078386001c8ff806900fe1c8c539407f8386001c034807f01060dc42768a6f0b32158443f83390d520d5404440838386001c8ff407f8386001c8ff800700d229bcbad807994c24864532400783861bac0038b4900d2259c532805f000e259c03486d708be29ac003896700d22d14536401d88be554c5e0863123f6123424783ed2e7e01e400e400780fe020c03f86e90d52070c0048613012202e4051832b0d3202741b6837106e62c643c88aa90be201dc0ed95c715560a34c61860d02d22abc286800680ef16242c88076813b1a6419585e9114a0a5c2c48591013a01da051c07f01460dc454940a38122017c00480b900fe13b443e92cd0f722a4c54a8a9b0a1a09d204ac5890b22554c54f409180fe0d8a044ca6f0b32298c1948a6480ff1ba40348723038600246388a7300fe0dcc5318a6106561a644d18a710b2253f4211825e80ff29cc53784ed110a1cc443f881d110220dc3a586a90d2e17b42cc95911aaa573417199290aca0a3414f83e311d231dc4448571165101a603f806901071c8c0118ab480ff01a439181c300fe020c4d18b0281072a2c041987d1541020e16882250d522d241ae91210b9e17ac30380830112220447f879b0b1202445f38b9530762932048c6bd0b06662c11c40898d5261b45454083844a2e3460e85d10d7a06fccc585870b065d9c17a407f85a201a411286a90e46070c2b5861900fe0acc6ae8b4906ba44842f5860706da4a9c43f808311021e6c2b585ab01124ebc086983b17bd022689388ff051e2e32041ca4704f2061a03fc0690e4621e403f8081a75e2bea03fc6a915f656645504077b2da29f2025c2c9178247ec0ea804b022901a614d86130d5201dc034869701220c9c3ce81a50b2501a603f85f30536184c35486d10386020404184ed0ada220443e88850b221e6c41087b90e6202244c38207107601a405383f5014a25ba044c79b0be6070c5e280ef156629f435e82051926029cab3408386e22ac2040c40f156101fe03b829b038644841b685e90c261c8c0e1807722420db4276888110424a943cd829b2b22089443c82b30d4a0d74b8c832705e60694891822d0456106c5b740778536184c354807705a201fc3d5975b0d2e1664ac8809114f61e0c1b683271346211c4218a9f253a4804bb7932532d2218425981bf056e2a6203fc5f30536184c354807f153a08bc4d186990b36571a03bc29b00ee08bc55883710bd101fe54e987d150d01de3d5859903522a4a039d33b0dfd015657a85691629014e0048724809b015402f8053162601340398b11038601fc303807680ab017c040805480ff017c02a8ab700fe0206564850d15e501fe02680731622070c0298b130c0e02e40e68a7480ab01cc58880551592181c026805300be02e458981c314ea073455b8077969200645794055809a01cc58881c300a62c4c206805f00ee29d4603829b081e5fa455b835d00a901de0398b1100a62c4c02f896700a901ce31c804d00a61b74392404d80e62a8c03b805316260134588863900be00341ad8a7505360004bc38af3001e32d45738ad90a5a02aa03bcab700a62c4c0398aa3009a2c4402f866715e5013628c804c80e7017c0298b1305b6015609c8af280a7) (ReplayFast.packedGroup 6 0x196a03cc01702422b6402b8abd241221cc3cd84f909f60aa41578a81010605da02bc60315b2005c2798acf0d5a13e427d84e50242015c56e813130da2a0431582a90cae16242ba86b3103a041202bc01709f213ec004805702c5005e0908087157a005c00480050c4e08ec9fc836d051a062c56981c1071d005e0438abd0a2e048456c869515ba1aa400b86db026261b4540862b015264340d1828d15a6323403c887310d61d2c3cd807f152e117c2ba81468153021c55e851715ba2b64354813130da2a0405480170b1219440c384332a32673a0c3c1210742061a054c1210c56145c0549309074216240c3c81f15a504c643e872d030e048200bcadd02422aac00b8a81032e2b4a00bcad90d52021c55e812106e262a400b82bd057e2a5c098887d0e5a061e9d98ad28263145c3528ca525be2b5435e973f268e0d12043cad9030e2b3cc778add15a2048434a99a110d64804354807d10ee1cc4438881d10e620dc3f58acf0916234446681470d7e147c09884d9032a2b544d1955308822aac2c4893f06e2021c36380df05c66404196805a832b122c090869503ce2b4a0c3c12115b21a540c3819180122b74c8f8ad0830f12bc0908ad90d2a2b449eb851f2b7615d20a3d201246a4c94a4b94f315aa0f0c54040818cce017a03ed86d32722a0202ec14708be017457886f700be05a403e850f199a349466b405d80ba6594034405d828e162402e8187155e2ad4c558093339101762c4819100ba0204581405d95e201a434a81470dee554c5458a03041201720c8c16b00d1061e0348591010106165578a8504de2bb20c1cb19071a060c3e4811d156e0cf455141838d5264f45bb811e83032a0c4d18ae282ff1afc00f8493022200a41df836082fb04a41df802280f7002403d417b92ca017a0b1c00902c600320bbc07902ee29e20bcc93100bd01e602f8a6d001e29ac65a8a690cce143c53a94b91a1a21ac9008a610c6e299436d92f50d7e01e4a598a7100464c94352851f022e007a0bbc009000a0dec04541758a7a00320b9d28b005503b60bf80ed1ba502de1648149059902ae29180b680f701ec29780aa82e300240454075906e20842b897b3037e0a3403a416b8d52184c2f786952e7103761bd80048183488455140518c4e14d201dc37f0009009e0b480d0800b002442f8009311a001457880090d721c640058005265e24643a38a8b01e22c0c56b8ae50182143c02891bd1de609ac9b29902800b002448c80050076037401382f681bb0024a5097a70012000406087471232001406e932f02d609940df99cd02e205e402280bb123a01320b8d04104d23a8a0b5ca7d15062a2454288b5041a2a0201dc03b02d5009e0048919000a0c3c013803b807605a2013c00912320014187800b265e017cbd3802700625e542d7416b801224640028009061d00ee35c8009265e246410f82d10076528206ec0dd299a0dd20b3c023001903d607a88be820b1aa4438887f28765a52059c55101664fe2072c0b108bd02f607e985c813714448fe40578c4e0412016cd430602008411194cf01f65b74000824b017a015c016809b0026415c7cf8ef321e603940f1816731a63e7c8f6871107c6479a0b3c2db05be5f148c040218042072a02ac0110a95001e003805482cb001c0fc4163800e085a0acc007181d01160038044829f001c2af414b800e2562009c0070025052600383a88287001c665413f800e0b3a09bc00706a504ce00397b8825f001c480412d800e23f2029c00700a504a60038368824f001c5744121800e2b6a08fc007151d04760038b108237001c57a410d800e2c52081c007157103ce0038b0681e3001c58640ef800e2a92074c007159503860038a76819f001c57f40c9800e0d9a05dc34715dd02e62798374812f001c05d8245012e033a057c3810c560844181828481430c14166407b80121adc29798ef26025d649c494430b9e177c279848b01420ad4003836700f5028600499d880f75e54bd3808b0922095c07d8bc280cf102477940438c4e08ec0ff823e806b5e541e74015800e02e403380110a8214f42968015095e122c03d8035000e05a4ab483bf094a0d341a7946525925894b0d836b00a64fc41d68605266e5df402181670c4a040c088812d054a0f440e283d4806b001c245806702d2004429e80150a8202e4ab483bf094a5194297852d0142044401a84f707d2001c0d9836b055e014a050d465127a059c0038053014206ca03dc0070172019c00885410a7a005425791a1212e46640a483e301e213ac40088070ec61f8c029863908fa03240978fe280cf02e4003807b0022150429e852f0a5a005428f808d1d5e430c865900507c6019c7dc84d32176111456880af15b5019e003807b0022150400a90c30a7a432c1f18067200901ee0038015017200442a0853d00f6067c25780e102e23e541f181211e0503868268fab07c6052413b407b811a12bc2698c39033e0f5c07081711f2a01ec74540e187ae4134750807b829213ac03d88068173001c008853d002a4d1c97c9569068a001c009852f01722bd400c8b148193134c496811103de0a94a618445019102c649e80b08143192c32780a081bb53342aa40c9925a0602057c0e7088a0e940648add0eaa15743ea40118a5e14b428f801115ee2b440578af3000e18ec57a40af800e)))) (q (q (ReplayFast.packedGroup 6 0x145c58085f5008e5f3c20381d1014e04c40bb40518d5a002455d804f152228a4c02404faaa62c042c48bf7103e1acc1938e130742139407a402d8066143c0108acd005a47c49f1801515d500b628f8550804300cc049802d004200cc02785d50bba4e8cc7e9275002e47c42928521159a63bc55f404f804200b46d1804f00be00340e5800102d251941a7813500ce0bbcbe2404f809e008402f80fb0a96015411894cf01324f9c0284067a1e6000421b98891cf208a4533404f8042196c2c48bb70a7e1394016803317e210dc564804f01263202027c6a70d526614566402d804200cc285802d02aa14fc2eb8bb723e22fc473c805f1b4602b40c9817701ee149c0338016805b00cc28591ed005a147c2a5402d8a160fe4a53886b10163e7c08488730fd6640420692d926da00b2010c18b00660a34010804f0a16529c1fc8f9f10e621ac43b87eb10161cc4084838f06da0014008825123da64042a5851f27c64b64016c15b005a5a0a010c00d2f2a00c4038854b0c0600cc02f850f00aa02c412985350c4e001421494650041013e07f800d00662b24128805f03262d44287802d029a460405891ed28ca5cec36191f3184a156419f401180be2c4c008804f15ce003c579404f95e6143c072813880232c4c02f81c3009e004424581390cce1a941318ab6809f017c573800f0065011e023801700865a544359201009e2bac24584f300be02040e18375001a021c35286bf08be098c26881c6810f017c00a86bf0149020600a848b28da55a435280a50391013e292991c808f05ec00b4043800a63bc00480432ba60db401986952d2a21ac405923500be0ae428781008087574c004803307f600141b698ef15ce2adc2908178807f574c2fa8b00807b60d40bb40358d2a00cc0048af70d5200d400b861f007e1b843d9943510e621c428f857506e620dc40e86bf107e122c01e403f8bea2bb201ac629006a17f42fd8a6d080e2b0201ac03300122bdc34a86e110e621c441b881d006a2b7c29698b709162bbc35f803d83ce2bb201ac03300122bdc35486950dc221ac900986d107e18640db403395e600cc08d85fb002200d400b803d336a2bdc2fd86950dc221d43b9886b24022b7c356986d150a20fc63e94b3264a29b40ad851f04e2062c04d805e807b2b7c35686950dc221accda920115ee61b45428c7d011500d6008803302362bcc34a840d15be00f401f803515ed00fe5578695000a0db442f8a85097a017a01ecaf30066046c008803d2bfa2bda01ecadf0d2a103401ac08704310046019811b0bf62bcc00898b70a5a63bc34a98c509162bdc57785090c321b9c576887310e2163441b85788023122c01a86750d4a004400580b9014a017a008c033081a13cc02f8011017d00d60198aed31de2bdc57986a902361a542ab801731de2bdc30f805f024220d400880b910e621ac3a588b124024a9c01a9785029a62f201ac0010cb609842c48a852ea631f41138a6c8067046c5798ac1006600d40278035007a145c059403d807e00f402398fc807b145c279848b001a10cc01e824502f900fe01f930931fa090c02f851700a900fe00b862b0c4a533493f808107dd00d63018af3006a00fc00b85750a6a50cc6d4827107de09cc65f94cc807f180c9f3990503fe145cbe780fd018600fc27d8554807f180cbe793e7320a090c9a3809e806b00d428b8c32806b2b7c57b86a9002e14d495c827110fe207401f85892612196c312827d006a0fba01fc6b309ca5042019cac10d2a18e43139301000a010c11d9981006616243dd81430266051c35a803f0225051e00b8adf0d5a162446d88df15de55b41db861b2b963b8c8ec832d065e039c1ee9342826766042c4813282870e84099c81f15d904c6bf58a908227145c0898433124603f465384fb0949018e0098e5101a202b4560403b819e002409880f10076047c0a187a10266208430b85ed0c86162446780f32fbe18b40df80632946040a0a1c0dd0076017c3de811f0206602408d4045808a017a09ec3b701e504c600495fd000a0db4c7781270012040c313813d008663f408d803309061eec00b852107f604c4103820901c2330408f413d801204f4cda8016827b017cc7781270012046c0b480450026148482b800b20b504c608d810300be01143e0412189e651b2054d5531509021e009805e8103005402f407f8102017a035c01700fe01ac074810d024e017c30a808198e6046a035c07f021a049c0ac80170c72145c0408069019e17b42cc94db09ca01aa041c78301c101ae95c88811042017c30a92c311560384146806b02360d6c1fd814f0bb1020603f810d02b2005c077840d024e1ac4368812f0c7201a434c991d110221fc3a58821019e17b42cc886529b604f4c6f88ab0aca0f7c274848508de078c616407f80fe005c040886b24024ae402f8cb515bd020602f8081257221f4966992127662bb2040d3b315c101fe575801716021a6c2f78af70572017a02bca9525a62a6a00bc05701ba2b7400b83731502268c36d807f08be050a03fc05701ba2b740908acf15a201e6007805e802f005c02b80dd15ba048456b81e115b1015e090801715ae2334555805715ba002442f8a8104de2b4a02bcad102420204555401782422b6434a801709ca13cc56786ad00ae2af49048871103a1b142c480790322) (q (ReplayFast.packedGroup 6 0x1b4077806b00e726ec0cb406d808a040ca59815b00d21b6c43e92cd00921afc35283bf022e046cb9d805f090201b4bd280e880d70114081921905b6008a034c04502062204410807100d2268c0a58091010501a608f8071023a5d6c067404580d2011443e807106e2046c19c87b900921afc02f816931ae03bc164834500a6335a034c04510fa1ee403280490d7e01c408e86a9133a0dc4077883d05920384078806b023e03f40618069068a13cc9a3406b90fa1ee4c02804586720112032c04900e2188430f8619023e005c97a80f2809301c4039815b0092188408f94b30089012603a8017024e02d409e8075002e049c05a83b3075e00ec08e807f00d6139c27484e502360fec0388159257221f49668483264214d443f881d11021fc43a5807302b61aa4368812f025a1af405091fb032a05cc08f8101019e155c34b925117ee2154070810f0172012439587390e6a1fdc3c38065089e023c39382c50582040cbdb80ee80cb0d9423f8419283d012606f80c501c6036c4f48065029a012205cc32d023902d601d8075024e047403f84e709d213940388159002e4ae443e92cd0236120c990850907f614d4442873110fe1ffc44087f100e61aa4097812d0982112c228810b0256023c07387690a9a1d44988818b018e0dcc1968390814300ec03580f50d7a049c2418071002e4ae443f87ff11021fc40ac8073023a1aa4097812d0b12554c2c0811f075e522426080c5021604ac06787690b424c4203fc07100ea005c09392b9023621fc40e803b016a0ebc1db80f300d61af4038811d0d5205cc2c480a10d8901d603a80e900e201fc0934075887a049c038811d0d521b4401d812f025a103406785570d2e059408d86fb0906220443f874b106e208440e885500ea577c2cc85ed09d2139c36398df115604ecca5407580e601d407986bd01f6047434b84010a2e05e40aa83a101720384c0085f90b1204e4aa980bd2d6902e607d8401030e011203ac0fb00e6056c08d811d0d2e1004093812f00e265a42c68861281e0ebc1da81df3352145c0bc81552ca20e84a5998010ace040c0b088f080e7049c08e803b033221fc43e92cd00e6046c0b2961d2c0e0ff42e585c30b8e0fe41ff807501431a5c067407580e21b4408e86a90206046c241812f025a215416382c50e52206408d8071023a1aa4aea851480e70664039819b00e203cc30c86db10fa4b34093805f00ea0854048811b3136581c00983fb0222005a048c2d110fe2074038811d0d52052cc9480ef06b602e203ac19900e603cc4408837024e0474070807501221634067409180be01c430c887b1092005c1d7811b31361424098801280eb03cc4108837023a62e40a585f3002e1fbc08f83790c6e01d2039c19b033201cc4d1811f00e21b6c5e086a50d7a0b444428731023a1aa402f80ed01c221bc65e91f9051e06fc0c58327022a0c840508091094204fc1ba97c1278903b635286bd05a21b6c038811d0d520d6cbdb80cf022e0b5c07a80f1041d01ce03889a3023e18840cc88850e6221fc40e8127023a1aa4077807306da64a42c4805f325a0a3414b80f50286046c009989a80e7066408e887f01de1a64038881d0d52067c19397c50d9213941ba80711346047c310811d01de1a641938bfd0b12017cbe282d10d5204dcb12837300e603b40fb82972a5e03d40a1419f80be047403889a3023e0b443549611033e04dc1b980730b1e45ac146800b18a206ca0cfc0ef065604720ccc071023a1aa40cc810303364c9437d80f30c42268c08f4199833601c408e86a90331066e01d816483330dc437f40b985ae033a03cc0b900f100ce019807880a3014403c402d805a01e2023c04700f1010e02180788043008403c405580aa01e201ac03500f1019e033807880bb18e402e403f807e01e2036c06d00f102be0578078832f068c03c419586ae01e2034c06900f1064631c9786830f088403c417d931e01e20b7c16f00f1016631c805882f731f403c4179886e01e2091c12300f105de4bb807882e71d2403c4163a66a01e20afc52700f1055e1548078829718e40a54155986601e20a7c79900f1051e12480788287643403c4139920e01e209ac23300f104cec7780788263235c03c4119b0ae01e2089d76b00f104461e38078821b4e8c03c4109a60601e2080c5a700f103fe328807881fb18ac03c40fb8c5201e207ac62500f103c6302807881cb180c03c40c3854e01e2060c2ad00f102e650d922b2f9d02cec1a80c0814f029c0598a850a4a005c45a811f095e032cc5b8a7f1512142c0ae804c8167037454840a781ba2a14052ca910a462a0a04dd991150501a60e18658802300440344097b232025a025c6a5009501e605280170146026c07880790d2a2c2a04dc0f10bea2bea03ccb0f014a005c03c8ae5316e2c0c296848b01e21b844398871106e207435f809a80f303c4587807915e1029602f80f115e2143c65a8b0f00f62b946b79920813f32c40af866302e6140204dcb0b03ce2bea04cc36d0009021e088811918520c6c61295a28023004408e406d80da114a040c9a90bde08dc3d98b0880e300ec086406f82ee0382033c0fb0aa5014e31c805280ab586c9d1806f02ae0c3a028c00900a22174396806680a301540048051265a21dc033d3b31601015631280090d2a2bdc9f18acd0c06) (ReplayFast.packedGroup 6 0x2c00480dd00062a9caab88770e6221c440e869d1626384cc0a8b09134601641c5839300020db40c5809700be13cc1ba80608007184c00580070bde002402681e132ca1aa43d98373014e025400385ef009a5a5443b873110e2207428f85a30b4a014c004832b240e139417b818b07260a7c02f97c5000605347b48fdd0072156a005c0070012004c549955710d64804438881d156e002cc94807730da5cb404c8aba8017004c35486ad157601ec55640098026005455b8007001217bcb4a88731042014c009801500162aec42f80368017004c00a800b155a003e003805f001e2aba005c00900ba001a004c00b0d4a04840098015155a004c00a8aaf002600540048abb156e001c34a80ea8013006c00a800b0026001c0048ab7004200cc0b780468037005400980070bea2ac200ac0dd00360034029805f002a006c36d800b08be001c00880350a1e469c34a86db0aea10f400f8d0d2432026a00fc007002252e4438881d234e1a540068909120a2bac35680270a9a007c272832d0d91009e2a491a1096a3f8c0a681f4803f46642a6909709ca06340c79949190100560038011006a1a5400d800d0016147c0ba854100be143c00a9199212e4684a5c872d003e14d442e8909120a2bac028843d29fe1c24584401f800e2034015401b80160d6c02f801b003e147c00a8535000e004401e886b2402202c439879b0e96017c01a850f0d2a01bc2fe802d15d6120c9f184ff004e172c022814e805b017c003802b8a1e343405593250301007e003801b06b6004401e88750ee621cc3cd87eb00be00d4287806f0bfa002c023811302ee007c68686a9015600ac0c5854d09ca13cc27d84f902a22a0c0ab8379114d00ae003805f1a1a01bc2fe86db08be009c2fb8a82803f001c2fe8011008e10f42878909120a2b3401680ad3076247c069982115220e8400f85490949007e056854d1c3213ec27c818d031e055c9b782990755006e029835b00de002c015855100de0a6c07c851f000e00444d180808017006c25785090026001c00f88c1155e070c045800b1576219c00b8517091606745548ab3156e0574686817b14f9002e00585090026001c9f59443026629f455982030099007e36d845f0037017c2848013000e006c5568aaf01562aec28b8aa90bf6259400f401b8386003416d835b0a2e006a015c29b0322000200dc0070a1201bc41888750ee617f40e1801b0a8a062c005805f299e009c05691fd031239b406b8e73005e041c0a2812503261d5c07b93571a4e370a013c00715822afc4b280ab002e028c5664025800e00d45574013804a070c015833900be05a4013804b002615d429a857d13da00c4bca81d302a602da013c33902d2017c01580070192034457b8a9b00860042009c02500a6009402085410092009c037801307e205f2009c041004a150419c816900be00ac013806f0026019c046846102460e040448b8080830b2419c816900be01240158025004e01bc0b6804106220524122823d00a602bc0b1808901a9012e16486a501b2012601280070092070c02f850f016101260158af700920dc40038aed0bea4eb421580a915dd0126003802b15ee00440218a9b0d521a242c48aed276621c440e824680570024012c00700561ae402f80490a1e027c28f956f02120db401240498056217c01988db06720614003402b8056001c02f86670066001c0b580108057001c57b809315ee001c006802700de0ce40b4805f019228a42d4802b19ae2a44438817b103a00941b6804b00222c2434a843f046d010e15f869d06e20f6a01dc0090139009e01380090091009e003803b1342089419c808b15ee070c02f8129004d00ee01d8007002e0c6400885fd008e2bda01dc007002260d443592352402089419c803b06e253cc41e851f02b6017c094808b02ee070c08c8062807700ecc5b8007002260d4435923510e2207419c8aeb0d5a013c044934d107900ee0038011306a21ac91a803b06722c241b880bb107900ee112856b00b6010c01d801680b7001c14d8237009901261128339011500ee0038bdd0ad6089419c803b15ee022c0038bdd306a21ac91a880b10e61e6c3a58695040e0114566921300bd011607d80070bfa03942008517160201e407f81388087001c01d806f040e60d4439886b0bfa0c6402197bb1611010e00380090066209c120885f151100ee003806f160a00ec55b8bdd02e22c4a01dc0dd0021007600e8023800e01bc2fe80110086007e0518016803b007c00e800700de4884439879b05b62be4ba2802301090076003806f244221ac91a82db003a2acc44e80091611007e03782db003e00740048007244258c4435923516022274558401f803e001c03786ab2c6217f401a804701462c04003806f244221ac90082db30da4c9405280298046486200fc00700de17f400f80470069007e003806f0d560cac0a884e50a5a03ec16d802900be059c0118177003e070c06640078092016c0228071023a1aa4c36811f000e18dca598065254e0db437d851f02fd001e0228071023a1aa403286fb0076001a02dc07100ca04743548045254e0dc408140458092011408186db00b6117c077405b823a1a64034811f110a1cc443f881d009212bc03886a9025e04b41b9920713720f9cc9682e3052a0a4c02d406980d221fc40e811d00e2))) (q (ReplayFast.packedGroup 4 0x481c2c4851f09ca02fc0cb809a801f001c002801100be000400180350a1e52e443b873110d64804438881d0f520cac00580f1042a00245d4836d06f20e341c5818f031a0a34173800f29f6219c68689b925be1624c56400f800e0044a5c88730fd6000400180350016085436d8909120a2a44149800d087a04440af8acd07ea17ec2129943304100360008003000e00d401f8046801700040118007001201bc05988730f36000c0008005001600744d1800d15225d14580400d8ad6001c00480b310d64804438881d175261f44dc8589001a10f4c5680cb150a647c53f400d8d52000c03e883e80170024003806f016621ac9008005154e1aa4c368a7b0052000a002c00506f6000e00980031576002401d400380262adc0048a930002001c35480250006002c53e8b19001a18840a0801905f9000e0098ab70002001c0018aad004a0024549806f003a17f4c5b8046801700040098ab7000e0024549800b020a2074039400d8012004c5498ab7000e002c082881d13721aa490383e7065623044628ba914fa2c640c186412e9a0b8cc1c400b800e004c0018aad156e00245498001004a149400b98b7156658c455840038026003a000c00300a60002001c0070012002c06e8003154e555c438881d15d62c4c35699290b322c02000c007001a) (q (ReplayFast.packedGroup 3 0x647c0a38a99001a03ec296817f06b10036004800500060db4006837914f5003e0008009000a2a8c0018007006a006402f400d8012001455186a9000e2ea431094350bea2a72002c00500060b4400582150db60004004800700be004401a800f06b2087c009817b002a005c65a800d00210056078810d00aa04d406080868027000c005821505a2003c1ac815b000e0014008805f000200d428794b910d6202c36d80091752070c009800d01f604440af8acd07ea1ed421c851f02fe2baa009c00300160854168800f06b2056c00380050022017c00080350a1e52e4435880b10e220740048ba90d5234344dc8019257a) (ReplayFast.packedGroup 1 0x120014001800101ba2a9a000c001001200145518003000e00d400582151752003c02b8a95002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37075 : (runProg 6 (evenMask 217) (s37075,get4 s37075 0) p37075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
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
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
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
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h64 h74 h78 h79 h91 h96 h104 h106 h109 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37075 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,Z7299,(R u1 Z4 1)⟩,⟨(R u68 Z1016 68),(R Z4814 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1900 117),(R Z5731 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2781 117),(R Z6773 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3884,Z7437,(R u68 Z171 68)⟩,⟨Z1176,(R (R Z4926 u15 15) u79 79),Z1176,Z1176⟩,⟨Z2083,(R Z6122 u74 74),Z2083,Z2083⟩,⟨(R u121 Z2936 121),(R Z6886 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4115 u15 15) u79 79),(R Z7587 u64 64),(R Z384 u104 104)⟩,⟨(R u91 Z1370 91),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2318,Z6358,Z2318,Z2318⟩,⟨(R Z3235 u64 64),(R Z7048 u74 74),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z667,(R Z4530 u114 114),(R Z7729 u64 64),Z667⟩,⟨(R (R Z1603 u79 79) u96 96),Z5283,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2660,Z6634,Z2660,Z2660⟩,⟨Z3489,(R Z7143 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3756,Z7341,(R u65 Z23 65)⟩,⟨(R u117 Z1069 117),(R Z4847 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1947,(R Z5855 u114 114),Z1947,Z1947⟩,⟨(R u53 Z2821 53),Z6794,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4008 u78 78),Z7456,(R u65 Z218 65)⟩,⟨Z1205,(R (R Z4948 u15 15) u79 79),Z1205,Z1205⟩,⟨(R u106 Z2179 106),Z6178,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6928,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z461,Z4182,(R Z7647 u30 30),Z461⟩,⟨(R u91 Z1391 91),Z5069,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2412,Z6436,Z2412,Z2412⟩,⟨(R u112 Z3298 112),(R Z7070 u74 74),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4646 u109 109),(R Z7759 u30 30),(R u65 Z849 65)⟩,⟨Z1712,(R Z5310 u124 124),Z1712,Z1712⟩,⟨Z2681,Z6694,Z2681,Z2681⟩,⟨Z3540,(R Z7170 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3823,(R Z7369 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1114,(R (R Z4881 u78 78) u109 109),Z1114,Z1114⟩,⟨Z1981,Z5986,Z1981,Z1981⟩,⟨(R Z2880 u64 64),Z6834,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4065 u15 15) u79 79),(R Z7474 u104 104),(R Z280 u78 78)⟩,⟨(R u57 Z1244 57),(R (R (R Z4994 u15 15) u79 79) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2215,(R Z6256 u30 30),Z2215,Z2215⟩,⟨Z3066,(R Z6972 u30 30),Z3066,Z3066⟩⟩,⟨⟨(R u4 Z557 4),Z4266,(R Z7674 u104 104),(R u4 Z557 4)⟩,⟨(R Z1471 u30 30),(R Z5170 u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2490 112),(R Z6494 u30 30),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3373,(R Z7095 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R Z938 u27 27),Z4718,(R Z7796 u64 64),(R Z938 u27 27)⟩,⟨Z1797,(R Z5409 u124 124),Z1797,Z1797⟩,⟨(R u53 Z2726 53),Z6728,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3596,Z7204,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3861,(R Z7401 u30 30),(R u4 Z154 4)⟩,⟨Z1131,(R (R Z4904 u15 15) u79 79),Z1131,Z1131⟩,⟨(R Z2025 u104 104),Z6058,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u57 Z2916 57),Z6860,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4092 u15 15) u79 79) u109 109),Z7508,(R u4 Z335 4)⟩,⟨(R Z1310 u30 30),(R (R (R Z5023 u15 15) u79 79) u114 114),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2240,(R Z6310 u30 30),Z2240,Z2240⟩,⟨(R (R Z3180 u30 30) u64 64),Z7018,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z619,(R Z4411 u124 124),Z7697,Z619⟩,⟨Z1544,Z5226,Z1544,Z1544⟩,⟨Z2576,(R Z6558 u30 30),Z2576,Z2576⟩,⟨Z3420,(R Z7123 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R (R Z4748 u15 15) u78 78) u79 79) u124 124),(R Z7832 u64 64),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),(R (R Z5695 u114 114) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),(R Z6746 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3645,(R (R Z7251 u30 30) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3732,Z7305,(R u1 Z9 1)⟩,⟨(R u53 Z1038 53),(R (R Z4820 u78 78) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),(R Z5751 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2788 117),Z6777,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z175,(R Z3950 u114 114),Z7441,Z175⟩,⟨Z1180,(R (R Z4932 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u57 Z2102 57),(R Z6142 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2941 121),(R Z6892 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4119 u15 15) u79 79),(R Z7633 u30 30),(R u1 Z396 1)⟩,⟨(R u91 Z1375 91),(R (R Z5050 u15 15) u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2348,(R Z6377 u104 104),Z2348,Z2348⟩,⟨Z3244,(R Z7053 u74 74),Z3244,Z3244⟩⟩,⟨⟨(R Z678 u30 30),Z4550,(R Z7737 u30 30),(R Z678 u30 30)⟩,⟨(R u32 Z1623 32),(R Z5291 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2666,(R Z6650 u64 64),Z2666,Z2666⟩,⟨Z3500,(R Z7156 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R Z7347 u104 104),(R u65 Z28 65)⟩,⟨Z1088,(R (R Z4853 u78 78) u114 114),Z1088,Z1088⟩,⟨Z1959,(R Z5862 u114 114),Z1959,Z1959⟩,⟨(R u117 Z2835 117),Z6818,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z242,(R (R Z4038 u78 78) u124 124),Z7461,Z242⟩,⟨Z1215,(R (R Z4967 u15 15) u79 79),Z1215,Z1215⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6202,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z3000 57),(R Z6936 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z493,Z4206,(R (R Z7651 u30 30) u64 64),Z493⟩,⟨(R u32 Z1406 32),Z5083,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z6456 u30 30),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3321,(R Z7075 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z879,(R (R Z4681 u114 114) u124 124),(R Z7764 u30 30),Z879⟩,⟨(R u106 Z1743 106),(R Z5367 u114 114),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2699,(R Z6708 u64 64),Z2699,Z2699⟩,⟨Z3566,Z7176,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3829,(R Z7385 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1118,(R (R (R Z4891 u78 78) u114 114) u124 124),Z1118,Z1118⟩,⟨Z1995,(R Z6006 u104 104),Z1995,Z1995⟩,⟨Z2892,(R Z6838 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4073 u15 15) u79 79),(R (R Z7478 u64 64) u104 104),(R Z303 u15 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2223,Z6274,Z2223,Z2223⟩,⟨(R Z3075 u64 64),Z6983,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4291 u114 114),Z7678,(R u4 Z564 4)⟩,⟨Z1475,Z5183,Z1475,Z1475⟩,⟨(R u112 Z2499 112),(R Z6509 u104 104),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3380,(R (R Z7108 u30 30) u74 74),Z3380,Z3380⟩⟩,⟨⟨(R u91 Z948 91),(R Z4727 u124 124),(R (R Z7807 u64 64) u104 104),(R u91 Z948 91)⟩,⟨Z1813,(R Z5565 u109 109),Z1813,Z1813⟩,⟨(R u53 Z2732 53),(R Z6733 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3615,Z7230,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3868,(R Z7422 u64 64),(R u4 Z158 4)⟩,⟨Z1137,(R (R Z4910 u15 15) u79 79),Z1137,Z1137⟩,⟨Z2031,(R Z6078 u104 104),Z2031,Z2031⟩,⟨(R u57 Z2921 57),(R Z6870 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4102 u15 15) u79 79),Z7520,(R u4 Z345 4)⟩,⟨Z1315,(R (R Z5027 u15 15) u79 79),Z1315,Z1315⟩,⟨Z2252,Z6322,Z2252,Z2252⟩,⟨Z3197,(R (R Z7026 u64 64) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4482 u109 109),Z7701,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5232 u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2585,Z6570,Z2585,Z2585⟩,⟨Z3427,(R (R Z7127 u64 64) u74 74),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z987 4),(R Z4773 u78 78),(R (R Z7841 u64 64) u104 104),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),(R Z5699 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),Z6753,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3671,(R (R Z7256 u30 30) u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R Z7331 u64 64),(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),(R Z4825 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1931,(R Z5815 u124 124),Z1931,Z1931⟩,⟨(R u53 Z2807 53),(R Z6783 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z188 1),(R (R (R Z3974 u15 15) u78 78) u79 79),(R Z7446 u30 30),(R u1 Z188 1)⟩,⟨Z1186,(R (R Z4936 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u121 Z2123 121),(R Z6154 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2945 121),(R (R Z6900 u64 64) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4142,Z7638,(R u65 Z424 65)⟩,⟨(R u91 Z1379 91),(R (R (R Z5054 u15 15) u79 79) u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2368,Z6390,Z2368,Z2368⟩,⟨Z3256,(R Z7059 u74 74),Z3256,Z3256⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4606,(R (R Z7748 u30 30) u104 104),(R (R Z780 u15 15) u48 48)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5301 u114 114),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2671,(R Z6662 u104 104),Z2671,Z2671⟩,⟨Z3506,(R (R Z7161 u74 74) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R (R Z7356 u30 30) u104 104),(R u65 Z32 65)⟩,⟨(R Z1102 u30 30),(R Z4872 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1971 u104 104),(R Z5872 u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2845 117),Z6824,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z250,(R (R Z4050 u15 15) u79 79),Z7465,Z250⟩,⟨(R Z1229 u96 96),(R (R (R Z4973 u15 15) u79 79) u114 114),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2191,Z6218,Z2191,Z2191⟩,⟨(R u57 Z3011 57),Z6943,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4230 u114 114),Z7657,(R u91 Z529 91)⟩,⟨(R Z1418 u27 27),(R Z5130 u109 109),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 Z2435 112),(R Z6470 u104 104),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3339,(R Z7079 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z895,(R Z4690 u114 114),(R Z7783 u104 104),Z895⟩,⟨Z1771,(R Z5387 u124 124),Z1771,Z1771⟩,⟨(R (R Z2716 u114 114) u124 124),Z6715,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3585,Z7191,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3833,(R Z7391 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1123,(R Z4896 u78 78),Z1123,Z1123⟩,⟨Z2003,Z6022,Z2003,Z2003⟩,⟨Z2903,(R Z6844 u30 30),Z2903,Z2903⟩⟩,⟨⟨Z317,(R (R Z4079 u15 15) u79 79),Z7484,Z317⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5004 u15 15) u79 79) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2230,Z6284,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4306,(R Z7684 u64 64),(R u68 Z581 68)⟩,⟨Z1495,(R Z5191 u124 124),Z1495,Z1495⟩,⟨(R u112 (R Z2504 u104 104) 112),Z6522,(R u112 (R Z2504 u104 104) 112),(R u112 (R Z2504 u104 104) 112)⟩,⟨Z3386,(R Z7113 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z956,(R (R (R Z4737 u15 15) u78 78) u79 79),(R Z7818 u104 104),Z956⟩,⟨Z1817,(R Z5655 u109 109),Z1817,Z1817⟩,⟨(R u117 Z2738 117),(R (R Z6738 u30 30) u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3620,(R Z7237 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3876,(R Z7428 u104 104),(R u68 Z163 68)⟩,⟨Z1156,(R (R Z4916 u15 15) u79 79),Z1156,Z1156⟩,⟨Z2042,(R Z6098 u64 64),Z2042,Z2042⟩,⟨(R u57 Z2928 57),Z6875,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4106 u15 15) u79 79),Z7562,(R u4 Z352 4)⟩,⟨Z1329,(R (R (R Z5032 u15 15) u79 79) u109 109),Z1329,Z1329⟩,⟨(R (R Z2268 u42 42) u48 48),Z6336,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3205,Z7032,Z3205,Z3205⟩⟩,⟨⟨Z653,Z4494,Z7710,Z653⟩,⟨(R u32 Z1557 32),Z5259,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2635,Z6602,Z2635,Z2635⟩,⟨Z3451,(R (R Z7133 u30 30) u74 74),Z3451,Z3451⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4785 u78 78),(R Z7850 u64 64),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R Z5719 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2756 53),Z6762,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3684,(R Z7281 u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3745,Z7335,(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R (R Z4843 u78 78) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1938,(R (R Z5836 u109 109) u124 124),Z1938,Z1938⟩,⟨(R u53 Z2817 53),Z6789,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3984 u78 78),(R Z7450 u30 30),(R u65 Z208 65)⟩,⟨(R u32 Z1193 32),(R (R Z4943 u15 15) u79 79),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u106 Z2167 106),(R (R Z6166 u64 64) u74 74),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2950 57),Z6913,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4166 u114 114),(R Z7642 u64 64),(R u65 Z431 65)⟩,⟨(R u91 Z1387 91),Z5059,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6422,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3260,(R Z7064 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R u1 Z825 1),(R Z4630 u109 109),(R (R Z7755 u30 30) u104 104),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),Z5305,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,Z6682,Z2677,Z2677⟩,⟨Z3530,(R (R Z7166 u64 64) u74 74),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3801,(R (R Z7361 u30 30) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1107,(R (R (R Z4877 u78 78) u109 109) u114 114),Z1107,Z1107⟩,⟨Z1975,Z5970,Z1975,Z1975⟩,⟨Z2859,(R Z6828 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z270,(R (R Z4055 u15 15) u79 79),Z7469,Z270⟩,⟨(R Z1233 u96 96),(R (R Z4977 u15 15) u79 79),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2198,Z6238,Z2198,Z2198⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6964,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4243 u124 124),Z7663,(R u4 Z548 4)⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨(R u112 Z2483 112),Z6482,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3353,(R Z7084 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R Z914 u114 114),(R Z4698 u124 124),Z7791,(R Z914 u114 114)⟩,⟨Z1787,(R Z5404 u114 114),Z1787,Z1787⟩,⟨(R u53 Z2722 53),(R Z6721 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3591,Z7198,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3854,Z7395,(R u4 Z146 4)⟩,⟨Z1127,(R Z4900 u78 78),Z1127,Z1127⟩,⟨Z2021,Z6038,Z2021,Z2021⟩,⟨(R Z2909 u104 104),Z6851,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z330,(R (R Z4088 u15 15) u79 79),(R Z7488 u64 64),Z330⟩,⟨(R u121 Z1280 121),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z6294,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7005,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z595 u74 74),(R Z4398 u114 114),(R (R Z7691 u30 30) u104 104),(R Z595 u74 74)⟩,⟨Z1499,(R Z5200 u109 109),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6538 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,(R (R Z7117 u64 64) u74 74),Z3413,Z3413⟩⟩,⟨⟨Z970,(R (R (R (R Z4743 u15 15) u78 78) u79 79) u109 109),(R (R Z7822 u64 64) u104 104),Z970⟩,⟨(R u4 Z1827 4),(R Z5685 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),(R (R Z6742 u74 74) u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3637,Z7244,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3880,Z7432,(R u68 Z167 68)⟩,⟨Z1162,(R (R Z4920 u15 15) u79 79),Z1162,Z1162⟩,⟨Z2053,(R Z6110 u74 74),Z2053,Z2053⟩,⟨(R u121 Z2932 121),(R Z6880 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4110 u15 15) u79 79) u124 124),(R Z7568 u30 30),(R u68 Z366 68)⟩,⟨(R Z1338 u74 74),(R (R (R Z5042 u15 15) u79 79) u114 114),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6346 u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3231,(R Z7038 u74 74),Z3231,Z3231⟩⟩,⟨⟨Z659,Z4506,Z7723,Z659⟩,⟨(R u91 Z1590 91),(R Z5277 u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2647,Z6618,Z2647,Z2647⟩,⟨Z3471,(R (R Z7139 u74 74) u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4793 u78 78) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z5723,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),Z6768,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3692,Z7295,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,(R Z7301 u104 104),(R u1 Z5 1)⟩,⟨Z1023,(R Z4815 u78 78),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R Z5742 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2782 117),Z6774,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3885,(R Z7438 u104 104),(R u68 Z172 68)⟩,⟨Z1177,(R (R Z4928 u15 15) u79 79),Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R Z6126 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2937 121),(R Z6889 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z387,(R (R Z4116 u15 15) u79 79),(R (R Z7596 u30 30) u64 64),Z387⟩,⟨(R u91 Z1372 91),(R (R Z5047 u15 15) u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2319,(R Z6362 u30 30),Z2319,Z2319⟩,⟨Z3237,(R Z7049 u74 74),Z3237,Z3237⟩⟩,⟨⟨Z670,Z4538,(R Z7731 u64 64),Z670⟩,⟨(R u32 Z1611 32),(R (R Z5286 u109 109) u114 114),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2661,Z6638,Z2661,Z2661⟩,⟨Z3493,(R (R Z7144 u64 64) u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3757,(R Z7342 u64 64),(R u65 Z24 65)⟩,⟨Z1070,(R Z4848 u78 78),Z1070,Z1070⟩,⟨Z1948,(R Z5856 u114 114),Z1948,Z1948⟩,⟨(R u53 Z2822 53),(R Z6796 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4018 u78 78) u109 109),Z7457,(R u65 Z219 65)⟩,⟨Z1209,(R (R (R Z4949 u15 15) u79 79) u124 124),Z1209,Z1209⟩,⟨(R u106 Z2183 106),Z6186,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2979 121),(R Z6931 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4186,(R Z7648 u30 30),(R Z462 u42 42)⟩,⟨(R u91 Z1392 91),(R Z5070 u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2413,Z6442,Z2413,Z2413⟩,⟨(R u112 Z3304 112),(R Z7071 u74 74),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨Z859,(R Z4674 u114 114),(R Z7760 u30 30),Z859⟩,⟨(R Z1734 u42 42),(R Z5311 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2683,(R Z6700 u64 64),Z2683,Z2683⟩,⟨Z3550,(R (R Z7171 u64 64) u74 74),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3826,Z7379,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1115,(R (R Z4882 u78 78) u109 109),Z1115,Z1115⟩,⟨Z1982,(R Z5990 u30 30),Z1982,Z1982⟩,⟨(R Z2881 u64 64),Z6835,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z281,(R (R Z4066 u15 15) u79 79),(R Z7475 u104 104),Z281⟩,⟨(R u57 Z1245 57),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2219,Z6262,Z2219,Z2219⟩,⟨Z3072,(R Z6976 u104 104),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z560 4),Z4278,(R Z7675 u104 104),(R u4 Z560 4)⟩,⟨(R Z1472 u30 30),(R Z5171 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2492 112),Z6498,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3375,(R Z7103 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z940,(R Z4722 u124 124),Z7801,Z940⟩,⟨Z1803,(R Z5412 u124 124),Z1803,Z1803⟩,⟨(R u53 Z2728 53),(R Z6730 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3611,(R Z7205 u30 30),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3862,Z7407,(R u4 Z155 4)⟩,⟨Z1132,(R (R Z4905 u15 15) u79 79),Z1132,Z1132⟩,⟨(R Z2026 u104 104),Z6070,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2917 57),(R Z6862 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4097 u15 15) u79 79) u114 114),Z7510,(R u4 Z339 4)⟩,⟨(R Z1311 u30 30),(R (R Z5024 u15 15) u79 79),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2241,(R Z6312 u30 30),Z2241,Z2241⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7021 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z621 u15 15),Z4414,Z7698,(R Z621 u15 15)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5227 u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2581,(R Z6562 u30 30),Z2581,Z2581⟩,⟨Z3422,(R Z7124 u74 74),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4749 u15 15) u78 78) u79 79),(R Z7837 u104 104),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),(R Z5696 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),(R (R Z6747 u64 64) u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3647,(R Z7253 u30 30),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R Z7306 u64 64),(R u1 Z11 1)⟩,⟨(R u53 Z1041 53),(R Z4822 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1919 u109 109),(R Z5792 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2789 117),(R Z6778 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3951 u114 114),Z7442,(R u1 Z176 1)⟩,⟨Z1181,(R (R Z4933 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6145 u74 74) u104 104),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2942 121),(R Z6897 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4120 u15 15) u79 79),Z7634,(R u1 Z398 1)⟩,⟨(R u91 Z1376 91),(R (R (R Z5051 u15 15) u79 79) u124 124),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2356,(R Z6378 u104 104),Z2356,Z2356⟩,⟨Z3245,(R Z7056 u74 74),Z3245,Z3245⟩⟩,⟨⟨Z758,(R Z4590 u109 109),(R (R Z7740 u30 30) u64 64),Z758⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5298 u114 114),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2667,(R Z6654 u104 104),Z2667,Z2667⟩,⟨Z3501,(R (R Z7157 u64 64) u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,Z7349,(R u65 Z29 65)⟩,⟨(R Z1097 u30 30),(R Z4854 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1968,(R Z5866 u124 124),Z1968,Z1968⟩,⟨(R u117 Z2836 117),(R Z6819 u30 30),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z243,(R (R Z4039 u78 78) u124 124),(R Z7462 u104 104),Z243⟩,⟨Z1218,(R (R Z4968 u15 15) u79 79),Z1218,Z1218⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6206,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u57 Z3001 57),Z6938,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4210,(R Z7654 u104 104),(R (R Z514 u15 15) u27 27)⟩,⟨(R u32 Z1407 32),Z5084,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6458,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3325,(R (R Z7076 u74 74) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z882,(R (R Z4682 u114 114) u124 124),(R (R Z7765 u30 30) u64 64),Z882⟩,⟨(R u106 Z1749 106),Z5368,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6710 u64 64),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3568,Z7184,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3830,(R (R Z7387 u64 64) u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1119,(R (R Z4893 u78 78) u114 114),Z1119,Z1119⟩,⟨Z1998,Z6010,Z1998,Z1998⟩,⟨Z2894,(R Z6839 u30 30),Z2894,Z2894⟩⟩,⟨⟨Z304,(R (R Z4076 u15 15) u79 79),Z7479,Z304⟩,⟨(R u121 Z1268 121),(R (R Z5000 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,Z6278,Z2224,Z2224⟩,⟨(R Z3077 u64 64),(R Z6986 u104 104),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4298,(R Z7681 u64 64),(R u4 Z566 4)⟩,⟨Z1476,Z5186,Z1476,Z1476⟩,⟨(R u112 (R Z2501 u104 104) 112),(R Z6510 u104 104),(R u112 (R Z2501 u104 104) 112),(R u112 (R Z2501 u104 104) 112)⟩,⟨Z3382,(R Z7109 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z950,(R (R (R Z4733 u15 15) u78 78) u79 79),Z7812,Z950⟩,⟨Z1814,(R (R Z5574 u114 114) u124 124),Z1814,Z1814⟩,⟨(R u53 Z2735 53),(R Z6734 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3616,(R Z7232 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3873,Z7423,(R u68 Z160 68)⟩,⟨Z1146,(R (R Z4912 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2033,Z6082,Z2033,Z2033⟩,⟨(R u57 Z2922 57),(R Z6871 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4103 u15 15) u79 79),(R Z7521 u64 64),(R u4 Z346 4)⟩,⟨Z1316,(R (R Z5028 u15 15) u79 79),Z1316,Z1316⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6326 u104 104),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3199,Z7028,Z3199,Z3199⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4489 u114 114),Z7702,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5233,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2613,(R Z6577 u104 104),Z2613,Z2613⟩,⟨Z3430,(R (R Z7128 u30 30) u74 74),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4776 u78 78) u109 109),(R (R Z7842 u64 64) u104 104),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z5704,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,(R Z6754 u30 30),Z2753,Z2753⟩,⟨Z3675,Z7261,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,Z7332,(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),(R Z4838 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1933,(R (R Z5826 u109 109) u114 114),Z1933,Z1933⟩,⟨(R u53 Z2808 53),Z6784,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z3975 u15 15) u78 78) u79 79),(R (R Z7447 u30 30) u104 104),(R u65 Z202 65)⟩,⟨(R u32 Z1187 32),(R (R Z4938 u15 15) u79 79),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2125 121),(R Z6156 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,Z6902,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z427 65),Z4146,Z7639,(R u65 Z427 65)⟩,⟨(R u91 Z1381 91),(R (R (R Z5055 u15 15) u79 79) u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2370 u42 42) u48 48),Z6394,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3257,(R Z7061 u74 74),Z3257,Z3257⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4610 u124 124),(R Z7749 u30 30),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5302 u114 114),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2672,(R Z6666 u104 104),Z2672,Z2672⟩,⟨Z3517,(R (R (R Z7162 u64 64) u74 74) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R Z7357 u30 30),(R u65 Z33 65)⟩,⟨Z1103,(R (R Z4873 u78 78) u124 124),Z1103,Z1103⟩,⟨(R Z1972 u104 104),(R Z5958 u74 74),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2846 117),Z6825,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z251,(R (R Z4052 u15 15) u79 79),Z7466,Z251⟩,⟨(R Z1230 u96 96),(R (R Z4974 u15 15) u79 79),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2194,Z6222,Z2194,Z2194⟩,⟨(R u57 Z3013 57),Z6944,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4234,Z7658,(R u91 Z535 91)⟩,⟨(R u91 Z1422 91),Z5134,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2444,Z6474,Z2444,Z2444⟩,⟨Z3341,(R Z7080 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z901,(R Z4692 u114 114),(R (R Z7786 u64 64) u104 104),Z901⟩,⟨Z1776,(R (R Z5394 u109 109) u124 124),Z1776,Z1776⟩,⟨(R Z2717 u124 124),Z6716,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3586,(R Z7192 u30 30),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3835,Z7392,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1124,(R Z4897 u78 78),Z1124,Z1124⟩,⟨Z2014,(R Z6026 u64 64),Z2014,Z2014⟩,⟨(R Z2906 u104 104),(R Z6845 u30 30),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z323,(R (R Z4080 u15 15) u79 79),(R Z7485 u64 64),Z323⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5006 u15 15) u79 79) u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2233,Z6286,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6995 u30 30) u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4374,(R Z7686 u64 64),(R u68 Z589 68)⟩,⟨Z1496,Z5192,Z1496,Z1496⟩,⟨(R u112 (R Z2505 u104 104) 112),Z6526,(R u112 (R Z2505 u104 104) 112),(R u112 (R Z2505 u104 104) 112)⟩,⟨Z3388,(R Z7114 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R u91 Z958 91),(R (R (R Z4739 u15 15) u78 78) u79 79),(R Z7819 u104 104),(R u91 Z958 91)⟩,⟨Z1818,Z5661,Z1818,Z1818⟩,⟨(R u117 Z2739 117),(R Z6739 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3632,(R Z7238 u30 30),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3877,Z7429,(R u68 Z164 68)⟩,⟨Z1158,(R (R Z4917 u15 15) u79 79),Z1158,Z1158⟩,⟨Z2046,(R Z6100 u64 64),Z2046,Z2046⟩,⟨(R u57 Z2929 57),(R Z6877 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4107 u15 15) u79 79),(R Z7563 u64 64),(R u4 Z353 4)⟩,⟨(R Z1335 u74 74),(R (R (R (R Z5033 u15 15) u79 79) u109 109) u124 124),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6338,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3207,(R Z7033 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z654,Z4498,(R Z7711 u64 64),Z654⟩,⟨(R u32 Z1562 32),(R Z5260 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2636,(R Z6606 u104 104),Z2636,Z2636⟩,⟨Z3456,(R (R Z7134 u30 30) u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4787 u78 78),(R Z7851 u64 64),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),Z5720,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),(R Z6763 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3689,(R (R Z7282 u64 64) u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,(R Z7337 u104 104),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),(R Z4844 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1939,(R Z5837 u109 109),Z1939,Z1939⟩,⟨(R u53 Z2818 53),Z6790,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3986 u78 78),(R Z7451 u30 30),(R u65 Z212 65)⟩,⟨(R u32 Z1197 32),(R (R (R Z4944 u15 15) u79 79) u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u106 Z2173 106),(R (R Z6168 u64 64) u74 74),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2951 57),Z6914,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4170,(R Z7644 u30 30),(R Z436 u74 74)⟩,⟨(R u91 Z1388 91),Z5064,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 Z2388 112),(R Z6425 u104 104),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3261,(R Z7065 u74 74),Z3261,Z3261⟩⟩,⟨⟨(R u65 Z840 65),(R Z4634 u109 109),(R (R Z7756 u30 30) u104 104),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z5306,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2678,(R Z6686 u64 64),Z2678,Z2678⟩,⟨Z3531,(R Z7167 u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3803,Z7366,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1108,(R (R Z4878 u78 78) u109 109),Z1108,Z1108⟩,⟨(R Z1976 u104 104),Z5974,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2871,(R Z6829 u30 30),Z2871,Z2871⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4056 u15 15) u79 79),Z7470,(R Z275 u78 78)⟩,⟨(R Z1234 u96 96),(R (R Z4978 u15 15) u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2207,Z6242,Z2207,Z2207⟩,⟨(R u121 Z3039 121),(R Z6965 u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4246,Z7665,(R u4 Z551 4)⟩,⟨Z1459,Z5147,Z1459,Z1459⟩,⟨(R u112 Z2484 112),Z6486,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3355,(R Z7087 u74 74),Z3355,Z3355⟩⟩,⟨⟨(R Z915 u114 114),(R Z4699 u124 124),Z7792,(R Z915 u114 114)⟩,⟨Z1788,(R (R Z5405 u114 114) u124 124),Z1788,Z1788⟩,⟨(R u53 Z2723 53),Z6722,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3593,Z7199,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3858,(R Z7396 u64 64),(R u4 Z147 4)⟩,⟨Z1128,(R (R Z4901 u78 78) u124 124),Z1128,Z1128⟩,⟨Z2022,Z6042,Z2022,Z2022⟩,⟨(R Z2910 u104 104),Z6852,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4089 u15 15) u79 79) u109 109),Z7501,(R Z332 u79 79)⟩,⟨Z1288,(R (R Z5010 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2237,Z6298,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7008 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z599,Z4406,(R Z7693 u30 30),Z599⟩,⟨Z1531,(R Z5202 u114 114),Z1531,Z1531⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6546 u30 30) u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,(R (R Z7118 u30 30) u74 74),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),Z7827,(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),(R Z5686 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),(R Z6743 u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3641,Z7246,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3881,(R Z7433 u64 64),(R u68 Z168 68)⟩,⟨Z1163,(R (R Z4921 u15 15) u79 79),Z1163,Z1163⟩,⟨(R Z2054 u48 48),(R Z6114 u74 74),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2933 121),(R Z6882 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4112 u15 15) u79 79) u124 124),Z7576,(R u68 Z371 68)⟩,⟨(R Z1339 u74 74),(R (R (R Z5043 u15 15) u79 79) u114 114),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6348 u64 64),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R Z3232 u64 64),(R Z7042 u74 74),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z661,Z4510,(R Z7726 u64 64),Z661⟩,⟨(R u91 Z1592 91),(R Z5279 u114 114),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2649,Z6622,Z2649,Z2649⟩,⟨Z3472,(R Z7140 u74 74),Z3472,Z3472⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4794 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),(R Z5728 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),(R Z6769 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3696,Z7296,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3727,Z7303,(R u1 Z7 1)⟩,⟨(R u53 Z1027 53),(R Z4817 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),Z5743,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2783 117),Z6775,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3886,Z7439,(R u68 Z173 68)⟩,⟨Z1178,(R (R (R Z4929 u15 15) u79 79) u109 109),Z1178,Z1178⟩,⟨(R u57 Z2097 57),(R (R Z6130 u30 30) u74 74),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2938 121),(R Z6890 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4117 u15 15) u79 79),(R Z7604 u64 64),(R u1 Z389 1)⟩,⟨(R u91 Z1373 91),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2320,Z6370,Z2320,Z2320⟩,⟨Z3242,(R Z7051 u74 74),Z3242,Z3242⟩⟩,⟨⟨(R Z675 u30 30),(R Z4542 u124 124),(R Z7732 u64 64),(R Z675 u30 30)⟩,⟨(R u32 Z1612 32),(R Z5288 u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2663,Z6642,Z2663,Z2663⟩,⟨Z3495,(R Z7154 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R Z7343 u30 30),(R u65 Z25 65)⟩,⟨Z1076,(R Z4850 u78 78),Z1076,Z1076⟩,⟨Z1949,(R (R Z5860 u114 114) u124 124),Z1949,Z1949⟩,⟨(R u117 Z2833 117),Z6806,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z225,(R (R Z4026 u78 78) u114 114),Z7458,Z225⟩,⟨Z1211,(R (R Z4950 u15 15) u79 79),Z1211,Z1211⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6190,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6934,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4190,(R Z7649 u30 30),(R Z464 u42 42)⟩,⟨(R u91 Z1393 91),Z5071,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,Z6450,Z2415,Z2415⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7072 u30 30) u74 74),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z864,(R Z4676 u114 114),(R (R Z7762 u30 30) u64 64),Z864⟩,⟨Z1735,Z5312,Z1735,Z1735⟩,⟨Z2684,Z6702,Z2684,Z2684⟩,⟨Z3563,(R (R Z7172 u64 64) u74 74),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3827,(R Z7382 u64 64),Z88⟩,⟨Z1116,(R (R Z4889 u78 78) u114 114),Z1116,Z1116⟩,⟨Z1984,Z5998,Z1984,Z1984⟩,⟨(R Z2883 u64 64),Z6836,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z291,(R (R Z4067 u15 15) u79 79),(R Z7476 u104 104),Z291⟩,⟨(R u57 Z1253 57),(R (R Z4997 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2220,Z6266,Z2220,Z2220⟩,⟨(R Z3073 u64 64),Z6978,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4282 u109 109),(R Z7676 u104 104),(R u4 Z561 4)⟩,⟨Z1473,(R Z5179 u114 114),Z1473,Z1473⟩,⟨(R u112 Z2493 112),Z6502,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3376,(R (R Z7106 u64 64) u74 74),Z3376,Z3376⟩⟩,⟨⟨(R Z941 u27 27),(R Z4723 u124 124),(R Z7805 u104 104),(R Z941 u27 27)⟩,⟨Z1805,(R Z5526 u114 114),Z1805,Z1805⟩,⟨(R u53 Z2729 53),(R Z6731 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3613,Z7227,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3864,Z7409,(R u4 Z156 4)⟩,⟨Z1134,(R (R Z4907 u15 15) u79 79),Z1134,Z1134⟩,⟨(R Z2027 u104 104),Z6074,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u57 Z2918 57),Z6865,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4098 u15 15) u79 79) u114 114),(R Z7511 u64 64),(R u4 Z340 4)⟩,⟨(R Z1313 u30 30),(R (R Z5025 u15 15) u79 79),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2242,Z6314,Z2242,Z2242⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7023 u104 104),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z625 u15 15),Z4470,(R Z7699 u104 104),(R Z625 u15 15)⟩,⟨(R Z1548 u96 96),(R Z5229 u114 114),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2582,(R (R Z6566 u30 30) u64 64),Z2582,Z2582⟩,⟨Z3424,(R Z7125 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4750 u15 15) u78 78) u79 79),(R Z7838 u104 104),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),(R Z5697 u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),Z6749,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3649,(R Z7254 u30 30),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,Z7316,(R u1 Z12 1)⟩,⟨(R u53 Z1043 53),(R (R Z4823 u78 78) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1924,(R (R Z5793 u109 109) u124 124),Z1924,Z1924⟩,⟨(R Z2805 u114 114),Z6781,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u1 Z180 1),Z3954,(R Z7443 u64 64),(R u1 Z180 1)⟩,⟨Z1182,(R (R (R Z4934 u15 15) u79 79) u124 124),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6146 u74 74) u104 104),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2943 121),(R Z6898 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4122,Z7635,(R u1 Z402 1)⟩,⟨(R u91 Z1377 91),(R (R Z5052 u15 15) u79 79),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2357,Z6382,Z2357,Z2357⟩,⟨Z3246,(R Z7057 u74 74),Z3246,Z3246⟩⟩,⟨⟨(R u32 Z770 32),(R Z4598 u114 114),(R (R Z7742 u30 30) u104 104),(R u32 Z770 32)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5299 u114 114),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2668,(R Z6658 u104 104),Z2668,Z2668⟩,⟨Z3503,(R (R Z7159 u74 74) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,Z7350,(R u65 Z30 65)⟩,⟨(R Z1098 u30 30),(R (R Z4856 u78 78) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1969,(R Z5867 u124 124),Z1969,Z1969⟩,⟨(R u117 Z2843 117),Z6821,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z248,(R Z4042 u78 78),Z7463,Z248⟩,⟨Z1221,(R (R Z4970 u15 15) u79 79),Z1221,Z1221⟩,⟨(R u106 (R Z2188 u74 74) 106),(R Z6210 u104 104),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u57 Z3002 57),(R Z6940 u104 104),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4218,Z7655,(R Z515 u15 15)⟩,⟨(R u32 Z1412 32),Z5103,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2432 112),Z6462,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3331,(R Z7077 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z885,(R (R Z4683 u114 114) u124 124),(R (R Z7767 u30 30) u64 64),Z885⟩,⟨(R Z1761 u114 114),Z5369,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6713 u74 74),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3570,(R Z7187 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3831,Z7388,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1120,(R Z4894 u78 78),Z1120,Z1120⟩,⟨Z2000,Z6014,Z2000,Z2000⟩,⟨Z2898,(R (R Z6842 u30 30) u104 104),Z2898,Z2898⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4077 u15 15) u79 79),(R Z7482 u64 64),(R Z306 u15 15)⟩,⟨(R u121 Z1270 121),(R (R Z5001 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,Z6280,Z2225,Z2225⟩,⟨(R Z3078 u64 64),Z6988,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4302 u124 124),Z7682,(R u68 Z577 68)⟩,⟨Z1479,Z5188,Z1479,Z1479⟩,⟨(R u112 (R Z2502 u104 104) 112),Z6514,(R u112 (R Z2502 u104 104) 112),(R u112 (R Z2502 u104 104) 112)⟩,⟨Z3384,(R Z7110 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R u91 Z952 91),(R (R (R Z4734 u15 15) u78 78) u79 79),(R Z7814 u64 64),(R u91 Z952 91)⟩,⟨Z1815,(R Z5576 u114 114),Z1815,Z1815⟩,⟨(R u53 Z2736 53),(R Z6736 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3617,Z7234,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3874,(R Z7424 u30 30),(R u68 Z161 68)⟩,⟨Z1151,(R (R (R Z4913 u15 15) u79 79) u109 109),Z1151,Z1151⟩,⟨Z2036,Z6088,Z2036,Z2036⟩,⟨(R u57 Z2926 57),(R (R Z6873 u64 64) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4104 u15 15) u79 79),(R (R Z7525 u30 30) u104 104),(R u4 Z347 4)⟩,⟨Z1319,(R (R (R (R Z5030 u15 15) u79 79) u109 109) u114 114),Z1319,Z1319⟩,⟨(R Z2266 u42 42),Z6330,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3200,(R Z7030 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4490 u114 114),Z7703,(R (R Z650 u78 78) u109 109)⟩,⟨Z1553,Z5234,Z1553,Z1553⟩,⟨Z2623,Z6588,Z2623,Z2623⟩,⟨Z3441,(R (R (R Z7131 u30 30) u74 74) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u4 Z990 4),(R Z4780 u78 78),(R Z7845 u64 64),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R Z5705 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),Z6760,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3677,Z7263,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,(R Z7333 u30 30),(R u1 Z16 1)⟩,⟨(R u117 Z1058 117),(R Z4840 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1935,(R (R Z5829 u109 109) u124 124),Z1935,Z1935⟩,⟨(R u53 Z2809 53),Z6786,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z3976 u15 15) u78 78) u79 79),(R Z7448 u30 30),(R u65 Z206 65)⟩,⟨(R u32 Z1190 32),(R (R Z4940 u15 15) u79 79),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u106 Z2163 106),(R Z6158 u74 74),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2947 57),Z6910,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4154,Z7640,(R u65 Z428 65)⟩,⟨(R u91 Z1384 91),(R (R Z5056 u15 15) u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2374 u42 42) u48 48),Z6402,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3258,(R (R Z7062 u74 74) u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u1 Z814 1),Z4614,(R Z7751 u30 30),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5303,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2673,(R (R Z6670 u64 64) u104 104),Z2673,Z2673⟩,⟨Z3527,(R Z7163 u74 74),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R Z7358 u30 30),(R u65 Z34 65)⟩,⟨Z1104,(R Z4874 u78 78),Z1104,Z1104⟩,⟨(R Z1973 u104 104),Z5962,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2847 117),Z6826,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z254,(R (R Z4053 u15 15) u79 79),(R Z7467 u64 64),Z254⟩,⟨Z1231,(R (R Z4975 u15 15) u79 79),Z1231,Z1231⟩,⟨Z2196,Z6226,Z2196,Z2196⟩,⟨(R u121 Z3036 121),(R Z6945 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4238,(R Z7659 u64 64),(R Z541 u79 79)⟩,⟨(R u91 Z1423 91),(R Z5135 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6478,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3351,(R (R Z7081 u64 64) u74 74),Z3351,Z3351⟩⟩,⟨⟨Z911,Z4694,Z7787,Z911⟩,⟨Z1779,(R Z5395 u109 109),Z1779,Z1779⟩,⟨(R (R Z2718 u114 114) u124 124),Z6719,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3587,(R Z7196 u104 104),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3837,Z7393,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1125,(R (R Z4898 u78 78) u124 124),Z1125,Z1125⟩,⟨Z2016,(R Z6030 u74 74),Z2016,Z2016⟩,⟨Z2907,(R (R Z6847 u30 30) u64 64),Z2907,Z2907⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4085 u15 15) u79 79),Z7486,(R Z328 u79 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5007 u15 15) u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2234,(R Z6290 u64 64),Z2234,Z2234⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6997 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4386,(R Z7687 u64 64),(R u68 Z590 68)⟩,⟨Z1497,Z5197,Z1497,Z1497⟩,⟨(R u112 (R Z2506 u104 104) 112),(R Z6530 u64 64),(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3390,(R Z7115 u74 74),Z3390,Z3390⟩⟩,⟨⟨(R u91 Z961 91),(R (R (R Z4740 u15 15) u78 78) u79 79),(R Z7820 u104 104),(R u91 Z961 91)⟩,⟨(R u4 Z1822 4),Z5678,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R Z6740 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3633,(R Z7242 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3878,Z7430,(R u68 Z165 68)⟩,⟨Z1160,(R (R (R Z4918 u15 15) u79 79) u124 124),Z1160,Z1160⟩,⟨(R Z2051 u48 48),(R Z6102 u74 74),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2930 121),Z6878,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4108 u15 15) u79 79),(R Z7565 u64 64),(R u68 Z361 68)⟩,⟨Z1336,(R (R (R Z5034 u15 15) u79 79) u109 109),Z1336,Z1336⟩,⟨(R u106 Z2272 106),Z6340,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3209,(R Z7035 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z656,(R Z4502 u124 124),(R Z7719 u104 104),Z656⟩,⟨Z1568,Z5263,Z1568,Z1568⟩,⟨Z2639,Z6610,Z2639,Z2639⟩,⟨Z3469,(R (R Z7135 u30 30) u74 74),Z3469,Z3469⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4790 u78 78),(R Z7852 u64 64),(R u68 Z1006 68)⟩,⟨Z1871,Z5721,Z1871,Z1871⟩,⟨(R u53 Z2758 53),Z6764,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3690,(R Z7289 u64 64),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,Z7339,(R u65 Z21 65)⟩,⟨(R u117 Z1065 117),(R Z4845 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1942,(R Z5853 u114 114),Z1942,Z1942⟩,⟨(R u53 Z2819 53),Z6791,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3988 u78 78),(R (R Z7452 u30 30) u64 64),(R u65 Z213 65)⟩,⟨(R u32 Z1200 32),(R (R (R Z4946 u15 15) u79 79) u114 114),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2174 106),Z6170,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2953 57),(R Z6916 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z446,Z4174,(R Z7645 u30 30),Z446⟩,⟨(R u91 Z1389 91),(R Z5065 u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u106 Z2391 106),(R Z6426 u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3263,(R Z7066 u74 74),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4638 u109 109) u124 124),(R (R Z7757 u30 30) u104 104),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z5308,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2679,Z6690,Z2679,Z2679⟩,⟨Z3534,(R Z7168 u74 74),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3806,Z7367,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1110,(R (R Z4879 u78 78) u109 109),Z1110,Z1110⟩,⟨Z1977,Z5978,Z1977,Z1977⟩,⟨Z2875,Z6830,Z2875,Z2875⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4057 u15 15) u79 79),Z7472,(R Z276 u78 78)⟩,⟨Z1235,(R (R Z4991 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2210,Z6246,Z2210,Z2210⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6970 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4250,(R Z7666 u64 64),(R u4 Z554 4)⟩,⟨(R Z1469 u30 30),(R Z5159 u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2486 112),(R Z6490 u64 64),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3357,(R Z7091 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R Z916 u114 114),Z4702,(R Z7793 u64 64),(R Z916 u114 114)⟩,⟨Z1790,(R Z5407 u114 114),Z1790,Z1790⟩,⟨(R u53 Z2724 53),(R Z6725 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3594,Z7200,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3859,(R Z7397 u64 64),(R u4 Z152 4)⟩,⟨Z1129,(R (R Z4902 u78 78) u124 124),Z1129,Z1129⟩,⟨Z2023,Z6046,Z2023,Z2023⟩,⟨(R Z2911 u104 104),Z6853,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R Z333 u79 79),(R (R (R Z4090 u15 15) u79 79) u109 109),(R Z7502 u30 30),(R Z333 u79 79)⟩,⟨Z1290,(R (R Z5011 u15 15) u79 79),Z1290,Z1290⟩,⟨Z2238,Z6302,Z2238,Z2238⟩,⟨Z3158,(R Z7015 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z608,(R Z4409 u124 124),(R Z7695 u30 30),Z608⟩,⟨Z1533,Z5203,Z1533,Z1533⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6554 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,(R Z7119 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4746 u15 15) u78 78) u79 79),(R Z7829 u64 64),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),(R Z5693 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),(R Z6744 u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3642,(R Z7247 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3882,(R Z7434 u30 30),(R u68 Z169 68)⟩,⟨Z1165,(R (R Z4923 u15 15) u79 79),Z1165,Z1165⟩,⟨(R Z2055 u48 48),(R Z6118 u74 74),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2934 121),(R Z6883 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4113 u15 15) u79 79),(R Z7577 u64 64),(R u68 Z372 68)⟩,⟨(R Z1340 u74 74),(R (R (R (R Z5044 u15 15) u79 79) u114 114) u124 124),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2299,Z6350,Z2299,Z2299⟩,⟨(R Z3233 u64 64),(R (R Z7043 u30 30) u74 74),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z663,Z4520,Z7727,Z663⟩,⟨Z1594,Z5280,Z1594,Z1594⟩,⟨Z2658,(R Z6626 u64 64),Z2658,Z2658⟩,⟨Z3475,(R Z7141 u74 74),Z3475,Z3475⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4795 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1888 53),(R (R Z5729 u109 109) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2762 53),Z6771,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3716,(R Z7297 u30 30),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3729,Z7304,(R u1 Z8 1)⟩,⟨(R u53 Z1032 53),(R (R Z4818 u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),Z5746,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2787 117),Z6776,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z3898 u15 15) u79 79),Z7440,(R u68 Z174 68)⟩,⟨Z1179,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1179,Z1179⟩,⟨(R u57 Z2100 57),(R Z6138 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2940 121),(R (R Z6891 u30 30) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4118 u15 15) u79 79),Z7628,(R u1 Z392 1)⟩,⟨(R u91 Z1374 91),(R (R Z5049 u15 15) u79 79),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2321,Z6374,Z2321,Z2321⟩,⟨Z3243,(R (R Z7052 u64 64) u74 74),Z3243,Z3243⟩⟩,⟨⟨(R Z676 u30 30),Z4546,(R (R Z7735 u30 30) u104 104),(R Z676 u30 30)⟩,⟨(R u32 Z1614 32),(R (R Z5289 u109 109) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2665,Z6646,Z2665,Z2665⟩,⟨Z3498,(R Z7155 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,Z7344,(R u65 Z26 65)⟩,⟨Z1077,(R (R Z4851 u78 78) u109 109),Z1077,Z1077⟩,⟨Z1957,(R (R Z5861 u114 114) u124 124),Z1957,Z1957⟩,⟨(R u117 Z2834 117),(R Z6817 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z228,(R Z4034 u78 78),(R Z7460 u64 64),Z228⟩,⟨Z1212,(R (R Z4951 u15 15) u79 79),Z1212,Z1212⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z6194 u30 30),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨Z2999,Z6935,Z2999,Z2999⟩⟩,⟨⟨(R Z466 u42 42),Z4198,(R Z7650 u30 30),(R Z466 u42 42)⟩,⟨Z1394,Z5072,Z1394,Z1394⟩,⟨Z2418,(R Z6454 u30 30),Z2418,Z2418⟩,⟨Z3317,(R Z7073 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z871,(R Z4678 u114 114),(R Z7763 u30 30),Z871⟩,⟨(R Z1738 u42 42),(R Z5360 u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2698,(R Z6706 u64 64),Z2698,Z2698⟩,⟨Z3564,Z7173,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3828,(R Z7384 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1117,(R (R Z4890 u78 78) u114 114),Z1117,Z1117⟩,⟨Z1986,Z6002,Z1986,Z1986⟩,⟨(R Z2885 u64 64),Z6837,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4068 u15 15) u79 79),(R Z7477 u104 104),(R Z302 u15 15)⟩,⟨(R u57 Z1254 57),(R (R Z4998 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2222,(R Z6270 u104 104),Z2222,Z2222⟩,⟨(R Z3074 u64 64),(R Z6981 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4290 u114 114),(R (R Z7677 u64 64) u104 104),(R u4 Z563 4)⟩,⟨Z1474,(R Z5182 u114 114),Z1474,Z1474⟩,⟨(R u112 Z2496 112),Z6506,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3378,(R Z7107 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R Z942 u27 27),(R Z4726 u124 124),(R Z7806 u104 104),(R Z942 u27 27)⟩,⟨Z1808,(R Z5539 u124 124),Z1808,Z1808⟩,⟨(R u53 Z2731 53),(R Z6732 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3614,(R Z7228 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3866,Z7411,(R u4 Z157 4)⟩,⟨Z1135,(R (R Z4909 u15 15) u79 79),Z1135,Z1135⟩,⟨(R Z2028 u104 104),(R Z6077 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 Z2920 57),(R Z6868 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4100 u15 15) u79 79) u114 114),Z7518,(R u4 Z341 4)⟩,⟨(R Z1314 u30 30),(R (R (R Z5026 u15 15) u79 79) u124 124),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2250,Z6318,Z2250,Z2250⟩,⟨(R Z3183 u30 30),(R Z7024 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4478,Z7700,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5231,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2584,(R (R Z6568 u30 30) u64 64),Z2584,Z2584⟩,⟨Z3425,(R Z7126 u74 74),Z3425,Z3425⟩⟩,⟨⟨(R u4 Z986 4),(R Z4767 u78 78),(R (R Z7839 u64 64) u104 104),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),Z5698,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),Z6752,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3651,(R Z7255 u30 30),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,Z7328,(R u1 Z13 1)⟩,⟨Z1044,(R Z4824 u78 78),Z1044,Z1044⟩,⟨Z1928,(R Z5794 u109 109),Z1928,Z1928⟩,⟨Z2806,Z6782,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z3973 u15 15) u78 78) u79 79),(R Z7444 u30 30),(R u1 Z186 1)⟩,⟨(R u32 Z1184 32),(R (R Z4935 u15 15) u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6150 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2944 121),(R Z6899 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4126,(R Z7637 u104 104),(R u1 Z404 1)⟩,⟨(R u91 Z1378 91),(R (R Z5053 u15 15) u79 79),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2358,Z6388,Z2358,Z2358⟩,⟨Z3247,(R (R Z7058 u30 30) u74 74),Z3247,Z3247⟩⟩,⟨⟨(R u32 Z772 32),Z4602,(R (R Z7747 u30 30) u64 64),(R u32 Z772 32)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5300 u114 114) u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2670,(R Z6660 u104 104),Z2670,Z2670⟩,⟨Z3505,(R (R Z7160 u74 74) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R Z7352 u64 64),(R u65 Z31 65)⟩,⟨(R Z1100 u30 30),(R Z4857 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1970,Z5868,Z1970,Z1970⟩,⟨(R u117 Z2844 117),(R Z6823 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z249,(R Z4046 u78 78),Z7464,Z249⟩,⟨Z1224,(R (R (R Z4971 u15 15) u79 79) u109 109),Z1224,Z1224⟩,⟨Z2189,Z6214,Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z6942,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4222 u109 109),Z7656,(R (R Z518 u15 15) u27 27)⟩,⟨(R u32 Z1413 32),Z5129,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 Z2433 112),Z6466,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3337,(R Z7078 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z888,(R Z4686 u114 114),(R (R Z7768 u30 30) u64 64),Z888⟩,⟨Z1765,(R Z5370 u124 124),Z1765,Z1765⟩,⟨(R Z2715 u114 114),Z6714,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3581,Z7190,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3832,Z7389,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1122,(R (R Z4895 u78 78) u124 124),Z1122,Z1122⟩,⟨Z2001,Z6018,Z2001,Z2001⟩,⟨Z2900,(R Z6843 u30 30),Z2900,Z2900⟩⟩,⟨⟨Z311,(R (R Z4078 u15 15) u79 79),Z7483,Z311⟩,⟨(R u121 Z1271 121),(R (R Z5003 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2228,Z6282,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6990,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4303 u124 124),Z7683,(R u68 Z580 68)⟩,⟨Z1481,Z5189,Z1481,Z1481⟩,⟨(R u112 Z2503 112),Z6518,(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨Z3385,(R (R Z7112 u74 74) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u91 Z954 91),(R (R (R Z4735 u15 15) u78 78) u79 79),(R Z7817 u64 64),(R u91 Z954 91)⟩,⟨Z1816,Z5583,Z1816,Z1816⟩,⟨(R u117 Z2737 117),(R Z6737 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3619,Z7236,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3875,Z7427,(R u68 Z162 68)⟩,⟨Z1153,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1153,Z1153⟩,⟨Z2040,Z6094,Z2040,Z2040⟩,⟨(R u57 Z2927 57),Z6874,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4105 u15 15) u79 79),(R (R Z7530 u30 30) u64 64),(R u4 Z351 4)⟩,⟨Z1325,(R (R (R Z5031 u15 15) u79 79) u109 109),Z1325,Z1325⟩,⟨(R Z2267 u48 48),Z6334,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3204,Z7031,Z3204,Z3204⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4491 u114 114),(R Z7704 u64 64),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 Z1555 32),(R Z5252 u114 114),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2634,Z6594,Z2634,Z2634⟩,⟨Z3443,(R (R Z7132 u30 30) u74 74),Z3443,Z3443⟩⟩,⟨⟨(R u68 Z999 68),(R Z4782 u78 78),(R Z7848 u64 64),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R Z5706 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),Z6761,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3683,(R Z7272 u104 104),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3742,Z7334,(R u1 Z17 1)⟩,⟨(R u117 Z1059 117),(R (R Z4841 u78 78) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,(R (R Z5835 u109 109) u124 124),Z1937,Z1937⟩,⟨(R u53 Z2810 53),(R Z6787 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3982 u78 78),(R Z7449 u30 30),(R u65 Z207 65)⟩,⟨(R u32 Z1191 32),(R (R Z4941 u15 15) u79 79),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2164 106),(R Z6162 u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2948 57),(R Z6911 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4158 u109 109),Z7641,(R u65 Z430 65)⟩,⟨(R u91 Z1386 91),Z5057,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6418,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3259,(R Z7063 u74 74),Z3259,Z3259⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4626 u109 109) u114 114),(R (R Z7753 u30 30) u64 64),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R Z5304 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2675,Z6678,Z2675,Z2675⟩,⟨Z3528,(R Z7164 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3789,(R Z7359 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1105,(R Z4875 u78 78),Z1105,Z1105⟩,⟨(R Z1974 u104 104),Z5966,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2848 117),Z6827,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z264,(R (R Z4054 u15 15) u79 79),(R Z7468 u104 104),Z264⟩,⟨(R Z1232 u96 96),(R (R (R Z4976 u15 15) u79 79) u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2197,Z6234,Z2197,Z2197⟩,⟨(R u121 Z3037 121),(R Z6958 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z546,(R Z4242 u124 124),(R Z7661 u104 104),Z546⟩,⟨(R (R Z1446 u96 96) u124 124),Z5136,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 Z2481 112),Z6480,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3352,(R Z7083 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R Z913 u114 114),(R Z4697 u124 124),(R Z7790 u64 64),(R Z913 u114 114)⟩,⟨Z1782,(R Z5403 u114 114),Z1782,Z1782⟩,⟨(R u53 Z2721 53),Z6720,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3589,Z7197,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3841,(R Z7394 u64 64),(R u4 Z145 4)⟩,⟨Z1126,(R Z4899 u78 78),Z1126,Z1126⟩,⟨Z2018,Z6034,Z2018,Z2018⟩,⟨(R Z2908 u104 104),(R Z6850 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4086 u15 15) u79 79),(R Z7487 u64 64),(R Z329 u79 79)⟩,⟨(R u121 Z1279 121),(R (R Z5008 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,(R Z6292 u64 64),Z2235,Z2235⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7000 u30 30) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4390 u109 109),(R Z7689 u30 30),(R u68 Z592 68)⟩,⟨Z1498,Z5199,Z1498,Z1498⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6534 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3412,(R Z7116 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z966,(R (R (R Z4742 u15 15) u78 78) u79 79),(R Z7821 u104 104),Z966⟩,⟨(R u4 Z1825 4),(R (R Z5684 u109 109) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),(R Z6741 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3635,Z7243,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3879,Z7431,(R u68 Z166 68)⟩,⟨Z1161,(R (R Z4919 u15 15) u79 79),Z1161,Z1161⟩,⟨(R Z2052 u48 48),(R Z6106 u74 74),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2931 121),Z6879,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4109 u15 15) u79 79) u124 124),Z7567,(R u68 Z365 68)⟩,⟨(R Z1337 u74 74),(R (R (R Z5035 u15 15) u79 79) u109 109),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u112 Z2275 112),Z6342,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,(R Z7036 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z657,(R Z4503 u124 124),(R (R Z7722 u64 64) u104 104),Z657⟩,⟨(R (R Z1579 u15 15) u27 27),Z5266,(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨Z2646,Z6614,Z2646,Z2646⟩,⟨Z3470,(R (R (R Z7136 u30 30) u64 64) u74 74),Z3470,Z3470⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4791 u78 78) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R Z5722 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),Z6767,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3691,(R Z7292 u64 64),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,Z7340,(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),(R (R Z4846 u78 78) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1945,(R (R Z5854 u114 114) u124 124),Z1945,Z1945⟩,⟨(R u53 Z2820 53),(R Z6792 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4002 u78 78),(R Z7455 u104 104),(R u65 Z214 65)⟩,⟨(R u32 Z1202 32),(R (R Z4947 u15 15) u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 Z2176 106),Z6174,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2955 57),(R Z6922 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z452,(R Z4178 u124 124),(R (R Z7646 u30 30) u104 104),Z452⟩,⟨(R u91 Z1390 91),Z5068,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,Z6430,Z2401,Z2401⟩,⟨(R u112 Z3293 112),(R (R Z7067 u64 64) u74 74),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4642 u109 109),(R (R (R Z7758 u30 30) u64 64) u104 104),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5309,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,Z6692,Z2680,Z2680⟩,⟨Z3536,(R (R Z7169 u64 64) u74 74),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3809,Z7368,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1113,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1113,Z1113⟩,⟨Z1978,Z5982,Z1978,Z1978⟩,⟨Z2878,(R Z6833 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4058 u15 15) u79 79),(R Z7473 u64 64),(R Z279 u78 78)⟩,⟨(R u57 Z1242 57),(R (R Z4993 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,Z6250,Z2212,Z2212⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6971,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4258,(R Z7672 u64 64),(R u4 Z555 4)⟩,⟨(R Z1470 u30 30),(R Z5168 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 Z2487 112),(R Z6492 u64 64),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3359,(R Z7093 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z917,Z4714,(R Z7795 u64 64),Z917⟩,⟨Z1796,Z5408,Z1796,Z1796⟩,⟨(R u53 Z2725 53),Z6727,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3595,(R Z7201 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3860,Z7399,(R u4 Z153 4)⟩,⟨Z1130,(R Z4903 u78 78),Z1130,Z1130⟩,⟨(R Z2024 u104 104),Z6050,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2914 57),(R Z6855 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z334,(R (R (R Z4091 u15 15) u79 79) u109 109),Z7503,Z334⟩,⟨Z1302,(R (R (R Z5021 u15 15) u79 79) u109 109),Z1302,Z1302⟩,⟨Z2239,Z6306,Z2239,Z2239⟩,⟨(R Z3179 u64 64),Z7017,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z609,(R Z4410 u124 124),(R (R Z7696 u30 30) u64 64),Z609⟩,⟨Z1535,Z5207,Z1535,Z1535⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6556 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3418,(R (R Z7122 u74 74) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4747 u15 15) u78 78) u79 79),(R Z7831 u64 64),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),(R Z5694 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),(R Z6745 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3644,(R Z7250 u30 30),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3883,Z7435,(R u68 Z170 68)⟩,⟨Z1172,(R (R Z4925 u15 15) u79 79),Z1172,Z1172⟩,⟨(R Z2056 u48 48),(R Z6121 u74 74),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2935 121),(R Z6885 u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4114 u15 15) u79 79),Z7586,(R u68 Z377 68)⟩,⟨(R u91 Z1368 91),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2316,Z6354,Z2316,Z2316⟩,⟨(R Z3234 u64 64),(R Z7044 u74 74),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z665,(R Z4529 u114 114),Z7728,Z665⟩,⟨(R u91 Z1597 91),(R Z5282 u124 124),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2659,(R Z6630 u104 104),Z2659,Z2659⟩,⟨Z3488,(R Z7142 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4798 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1891 53),(R Z5730 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2763 53),Z6772,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3719,Z7298,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37075 ok37075)
