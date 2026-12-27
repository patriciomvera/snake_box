import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s32391 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408231) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 963857187447767070) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 117655261151318) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 8191291194421656813580) (lf 614443) (lf 614443))) (node (node (lf 7379454317793767374980) (lf 86870479077406) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 1116987273641459756) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 1022408384407977998) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1007735) (lf 990876586591076372) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 117656804573248) (lf 14161207443) (lf 14161207443)) (node (lf 1405158271937216536) (lf 1116988373153300526) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 66526963769431) (lf 1022421580024102948) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304358887615) (lf 7674638252865355120666) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4228112411) (lf 138547525812314) (lf 4228112411) (lf 4228112411)) (node (lf 17114325151) (lf 136347495645248) (lf 17114325151) (lf 17114325151)) (node (lf 6510338129) (lf 140752723689542) (lf 6510338129) (lf 6510338129)) (node (lf 3244337) (lf 8117504237917893689392) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 927828392173748254) (lf 12416524453) (lf 12416524453)) (node (lf 927853687049044106) (lf 1035953265466703962) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941613) (lf 5682272792713718054926) (lf 1941613) (lf 1941613))) (node (node (lf 5167751181) (lf 94562295316487) (lf 5167751181) (lf 5167751181)) (node (lf 131403384938639) (lf 9371909854331165917228) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461164236816) (lf 124805710135316) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121147495) (lf 936852081955274772) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 139646903238720) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 1026922976333267002) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 1022439172344627238) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227907) (lf 8191210137324945391642) (lf 3227907) (lf 3227907))) (node (node (lf 105014031999119) (lf 136348368306272) (lf 105014031999119) (lf 105014031999119)) (node (lf 13356277955) (lf 136347495825472) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1044959923018727518) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506497) (lf 8560145035292481929272) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 1144001175227203614) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 1144050653250650208) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 8191102044336818536462) (lf 15906480301) (lf 15906480301))) (node (node (lf 96217938911371) (lf 95666571837486) (lf 96217938911371) (lf 96217938911371)) (node (lf 91880723694654925561987088) (lf 837765194645454894) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832787653) (lf 1022401787874983958) (lf 14832787653) (lf 14832787653)) (node (lf 140754200363192) (lf 140752387293204) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 6107160603) (lf 113258758144078) (lf 6107160603) (lf 6107160603)) (node (lf 68723570860077) (lf 102261024571450) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 1022435875017654328) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 8117360116132747804708) (lf 3326223) (lf 3326223))) (node (node (lf 532497) (lf 1144039658738401380) (lf 532497) (lf 532497)) (node (lf 8412634141899923931268) (lf 1144026463994642508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1044962122311188646) (lf 882782497342128140) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3457357) (lf 1153042463637340222) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598033) (lf 783713205641134110) (lf 598033) (lf 598033)) (node (lf 103915728511117) (lf 9150368781461153497132) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 1022420478901846028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718383) (lf 7969930266636251168782) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 102258876825607) (lf 5435957261) (lf 5435957261)) (node (lf 12617973924) (lf 918829987938271278) (lf 12617973924) (lf 12617973924)) (node (lf 122610110882003) (lf 1022424877887946778) (lf 122610110882003) (lf 122610110882003)) (node (lf 114852565098911132447113276) (lf 8117423158830949711894) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 499739) (lf 117656804655190) (lf 499739) (lf 499739)) (node (lf 69823350956079) (lf 963883575726948416) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451359) (lf 1022439173955239998) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227941) (lf 8191183127821809025072) (lf 3227941) (lf 3227941))) (node (node (lf 11611218085) (lf 7527046288075924013086) (lf 11611218085) (lf 11611218085)) (node (lf 8486466157489704943750) (lf 113257214640206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 6936768482219049484300) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342681) (lf 8191327260602071187536) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 1035914782559436830) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 9150611998930776129622) (lf 15638143177) (lf 15638143177)) (node (lf 2056429) (lf 8191345237617185357836) (lf 2056429) (lf 2056429))) (node (node (lf 9597722763) (lf 86870479208478) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 918828888023990316) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092016033906830) (lf 1022424877082640398) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811091) (lf 882795691481792532) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 8926265408) (lf 1237015) (lf 1237015)) (node (lf 1515689) (lf 1116988373153349678) (lf 1515689) (lf 1515689)) (node (lf 12691900407449987383320) (lf 1022435873675477028) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1153061709118554302) (lf 1153018271965249562) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 6375596055) (lf 125353251864672) (lf 6375596055) (lf 6375596055)) (node (lf 35738356260913) (lf 126450683084864) (lf 35738356260913) (lf 35738356260913)) (node (lf 12986944728738600517712) (lf 1130525566220091472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309881) (lf 8191327243009885143088) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 963857189192777758) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 125351842578528) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 8117243010447808053262) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552868493) (lf 927836090164428844) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651726) (lf 1026915279752134700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912791199888) (lf 124807723646996) (lf 114912791199888) (lf 114912791199888)) (node (lf 7986798679) (lf 990896377800671252) (lf 7986798679) (lf 7986798679))) (node (node (lf 204821) (lf 112159112298572) (lf 204821) (lf 204821)) (node (lf 103916399583387) (lf 1135009369000771642) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555817037) (lf 1022420481317765168) (lf 53332555817037) (lf 53332555817037)) (node (lf 3383707) (lf 8117504225823265783834) (lf 3383707) (lf 3383707))) (node (node (lf 855771350710796430) (lf 138547525812320) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14161633475) (lf 1144052852273938496) (lf 14161633475) (lf 14161633475)) (node (lf 1044961022799544484) (lf 140754334580840) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3195205) (lf 8117459208518689669180) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 9298185920734395400222) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 1144039658134306916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211023) (lf 8117360104038119899150) (lf 7584211023) (lf 7584211023))) (node (node (lf 6420178585566483398790) (lf 95666437832750) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91882494649641645356941328) (lf 927837185984954414) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14497235140) (lf 1022424877619511318) (lf 14497235140) (lf 14497235140)) (node (lf 1040507) (lf 7674539171474529533974) (lf 1040507) (lf 1040507))) (node (node (lf 50031738740763) (lf 1035941170838618119) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389140541) (lf 1116994970223116346) (lf 8389140541) (lf 8389140541)) (node (lf 53332690034719) (lf 140752723574840) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293461) (lf 8117360117232259432486) (lf 3293461) (lf 3293461))) (node (node (lf 2617548835) (lf 1117019160351539302) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 1144026463994773580) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 1044912086343385100) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457359) (lf 8560181070686570725444) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384583) (lf 86865713807367) (lf 1384583) (lf 1384583)) (node (lf 130304812884133) (lf 7527109346167288709164) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609573945543) (lf 1022435872064864268) (lf 122609573945543) (lf 122609573945543)) (node (lf 62129856716849) (lf 1153040261392826382) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731956877) (lf 102263507599418) (lf 9731956877) (lf 9731956877)) (node (lf 12617973924) (lf 927837187193028654) (lf 12617973924) (lf 12617973924)) (node (lf 122610110881943) (lf 1022435873004388378) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104127525053) (lf 8117504223624242528278) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6241345557) (lf 1117010364258517078) (lf 6241345557) (lf 6241345557)) (node (lf 69823216705567) (lf 1035941170838618176) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202699579599) (lf 1022431477776384068) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260711) (lf 7674692308155511570480) (lf 3260711) (lf 3260711))) (node (node (lf 8412490009117514285188) (lf 783713200876404766) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 9150611994532729618510) (lf 5973286983) (lf 5973286983)) (node (lf 1049465172316979368) (lf 7674674273965792755724) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473755) (lf 1153042464845299792) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548875) (lf 3457387) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 1144001175226941470) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 1135024762163953750) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 1153049057351761932) (lf 2056431) (lf 2056431))) (node (node (lf 10403045515) (lf 1134993976576671774) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510351) (lf 9150503889449974857772) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192783) (lf 1022439170734014478) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056419) (lf 855775192826560532) (lf 2056419) (lf 2056419))) (node (node (lf 10256777031044682629126) (lf 126452763508800) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622809) (lf 9371981913024715604014) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043081) (lf 140752723410980) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304291885304) (lf 7010609509406131847194) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 17044242358287) (lf 126452763508832) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362592305) (lf 139646433230912) (lf 4362592305) (lf 4362592305)) (node (lf 1892579) (lf 140754334384208) (lf 1892579) (lf 1892579)) (node (lf 3473723) (lf 1153042462697816112) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 86868935524382) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301387) (lf 126451354222688) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389501005) (lf 6936669404126758780942) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891648401540) (lf 94567060602924) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189365801) (lf 1135001672419639340) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107619411) (lf 124809065988116) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164312) (lf 990906273405468692) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 729113) (lf 1117004866700378188) (lf 729113) (lf 729113)) (node (lf 9224227824150619963546) (lf 918836586081779770) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869901) (lf 1022438073504071728) (lf 6241869901) (lf 6241869901)) (node (lf 3260681) (lf 8117540254620284813338) (lf 3260681) (lf 3260681))) (node (node (lf 999903581552427150) (lf 139647037456480) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681079912863791333380) (lf 963882476886474828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 7674485122781442850828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 1153040264479834172) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 1134993975838375966) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 124803965157388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 1153022669206519822) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842271574514024582) (lf 95666438012974) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318457409704) (lf 1026916379263500334) (lf 97318457409704) (lf 97318457409704)) (node (lf 52232775721031) (lf 1022439171270885398) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089211) (lf 7010510428015306260502) (lf 2089211) (lf 2089211))) (node (node (lf 837756402512576650) (lf 1135020364721520718) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139100906021037) (lf 9150611983537613340730) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701903) (lf 1022431477239513148) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277079) (lf 8117423167627042734118) (lf 3277079) (lf 3277079))) (node (node (lf 1017906985415508131) (lf 139646903238768) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 98531217821735768226848774) (lf 963883577471844430) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642341) (lf 6936669403027247153164) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293521) (lf 1153049061109858372) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1384581) (lf 927828393583034398) (lf 1384581) (lf 1384581)) (node (lf 8707655931444491223180) (lf 9297996777246626889772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945487) (lf 1044959917515800588) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312605488510992432) (lf 1153049057485979662) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940557) (lf 1026922978548154426) (lf 14026940557) (lf 14026940557)) (node (lf 12819161239) (lf 9371873826633658515502) (lf 12819161239) (lf 12819161239)) (node (lf 118211661586583) (lf 1022439171539320858) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548160517701820) (lf 1153042460952985622) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 761877) (lf 8926265434) (lf 761877) (lf 761877)) (node (lf 12819325103) (lf 1144027563506122816) (lf 12819325103) (lf 12819325103)) (node (lf 139652943757518) (lf 1044959921273897028) (lf 139652943757518) (lf 139652943757518)) (node (lf 3457325) (lf 7674701315354766327856) (lf 3457325) (lf 3457325))) (node (node (lf 10847144904496058220550) (lf 783713204097630238) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973352521) (lf 1135020364117442638) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 8191201122429109239820) (lf 909421) (lf 909421)) (node (lf 3375457) (lf 8191345279398627213400) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 7896134291938117009438) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 7516979290) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 855761998686879758) (lf 1859755) (lf 1859755))) (node (node (lf 13624369291) (lf 783720902222528556) (lf 13624369291) (lf 13624369291)) (node (lf 131404458762415) (lf 927836088755142700) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192721) (lf 140754333843470) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389599349) (lf 990888681219162132) (lf 8389599349) (lf 8389599349))) (node (node (lf 118208171532435) (lf 9060614208) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638576115755) (lf 927843783054721082) (lf 34638576115755) (lf 34638576115755)) (node (lf 1117012018962432152) (lf 1022424878693253158) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17249059064) (lf 8191201130125690634266) (lf 17249059064) (lf 17249059064))) (node (node (lf 122606218076311) (lf 8926396512) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362543153) (lf 1144039658134208576) (lf 4362543153) (lf 4362543153)) (node (lf 57731139018789) (lf 1022439175968505948) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 7674692312553558081592) (lf 3350935) (lf 3350935)))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 11611234443) (lf 1035914782559698974) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301381) (lf 136347495825504) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 8559982882616152113166) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370651179753903570950) (lf 837765197128482862) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 62126769446959) (lf 1144008871808729132) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134467) (lf 138003608223764) (lf 14430134467) (lf 14430134467)) (node (lf 141303956185273) (lf 140751984590868) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14564139161) (lf 963883579015348302) (lf 14564139161) (lf 14564139161)) (node (lf 35738222026797) (lf 9150512904345811009594) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389402717) (lf 1022420481854636088) (lf 8389402717) (lf 8389402717)) (node (lf 3162383) (lf 1153042461221421082) (lf 3162383) (lf 3162383))) (node (node (lf 794655) (lf 1117018059967332357) (lf 794655) (lf 794655)) (node (lf 125907840311491) (lf 1026932871938179148) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 738667307118788620) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 1153049060572987452) (lf 3293511) (lf 3293511)))) (node (node (node (lf 204807) (lf 125353386082309) (lf 204807) (lf 204807)) (node (lf 103915460059301) (lf 7600842279266732589100) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232238784583) (lf 1022408384273760268) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718439) (lf 8191210130727875624974) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473615) (lf 1135002772535476270) (lf 3288473615) (lf 3288473615)) (node (lf 97318323159184) (lf 1135002771931004974) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232641372183) (lf 1022408385213284378) (lf 52232641372183) (lf 52232641372183)) (node (lf 14020088513050675347548) (lf 7010555464011580047382) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 102264984453258) (lf 117656804606038) (lf 102264984453258) (lf 102264984453258)) (node (lf 35738356244527) (lf 112156226453568) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364451415) (lf 1044959920737026108) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244321) (lf 8117504232420335550502) (lf 3244321) (lf 3244321))) (node (node (lf 10773348921001831055364) (lf 1144050653250650119) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7896134315035445444742) (lf 1117005965339344974) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 8559982881516640485388) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490135) (lf 1153042464174211142) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1646737) (lf 86870479028254) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 94564040310828) (lf 1433647) (lf 1433647)) (node (lf 122609439662223) (lf 1022399588314824718) (lf 122609439662223) (lf 122609439662223)) (node (lf 974965) (lf 140747554865172) (lf 974965) (lf 974965))) (node (node (lf 1543675923) (lf 1135009369739460666) (lf 1543675923) (lf 1543675923)) (node (lf 104465954029718) (lf 9371909855430677545006) (lf 104465954029718) (lf 104465954029718)) (node (lf 972895731106496662) (lf 1022408385884373028) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14093884496544902398014) (lf 8117306067439661121562) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6241296397) (lf 126452763508826) (lf 6241296397) (lf 6241296397)) (node (lf 140200551866543) (lf 1144031961552699456) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690051161) (lf 1022438074980466758) (lf 53332690051161) (lf 53332690051161)) (node (lf 3408175) (lf 1153025970023153712) (lf 3408175) (lf 3408175))) (node (node (lf 127005338427555) (lf 837756399626174494) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 117655261102166) (lf 14027399367) (lf 14027399367)) (node (lf 909387) (lf 8191237151226128269324) (lf 909387) (lf 909387)) (node (lf 3514795) (lf 8560289170271767347292) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 86867458916382) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 1117010363385905238) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 1153035863212032012) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1138699) (lf 1026907585385365534) (lf 1138699) (lf 1138699)) (node (lf 34637904994319) (lf 1135001672419377196) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781587041621250719886) (lf 1022413881966198798) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974947) (lf 999883785980035092) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 6040322053) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058262794264) (lf 1135002771931217966) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526426882121) (lf 1022424878559035428) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304358756543) (lf 8117360110635189665818) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6375596059) (lf 139646903238746) (lf 6375596059) (lf 6375596059)) (node (lf 140200551768223) (lf 138546787336256) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510321753) (lf 1022435876628267088) (lf 6510321753) (lf 6510321753)) (node (lf 3309873) (lf 8191291214212866113584) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 9371873817837565493278) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 1144039658134208602) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 6124994650483552600078) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000834017446539126980612) (lf 94567060209708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010555477762724118670) (lf 94564443177004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858316945) (lf 124806381305876) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121147479) (lf 990895278289027092) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 927853682350473292) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 1035930175722225722) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584816600607743361050) (lf 1044959919260631078) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3416479) (lf 1153025968546758682) (lf 3416479) (lf 3416479))) (node (node (lf 122606218043535) (lf 136347495694343) (lf 122606218043535) (lf 122606218043535)) (node (lf 13624713411) (lf 138546787516480) (lf 13624713411) (lf 13624713411)) (node (lf 1062977070778040516) (lf 140752723886174) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522881) (lf 1153025970560024632) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1613957) (lf 3473789) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 8486529181489698734110) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 1144052852273938528) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1153012773601722382) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 918829990421299246) (lf 113810124955787) (lf 113810124955787)) (node (lf 91882494582086001678942224) (lf 837765195719196718) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832836805) (lf 1022407285433204758) (lf 14832836805) (lf 14832836805)) (node (lf 140754200232120) (lf 140753058463764) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 3959644179) (lf 1026933971449659397) (lf 3959644179) (lf 3959644179)) (node (lf 8389107771) (lf 1026922976333529146) (lf 8389107771) (lf 8389107771)) (node (lf 53332690034775) (lf 1022438074040942648) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 1153035864822644772) (lf 3178773) (lf 3178773))) (node (node (lf 794641) (lf 126451354222597) (lf 794641) (lf 794641)) (node (lf 1630279) (lf 8486529206778466173004) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 936825693675880460) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490125) (lf 1153043563148984382) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760605869320014184452) (lf 837756401169678366) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812916909) (lf 9297942734051098345516) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465358) (lf 1022424876948422668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 8117504219226196017166) (lf 16040714415) (lf 16040714415))) (node (node (lf 401425) (lf 918836587491065914) (lf 401425) (lf 401425)) (node (lf 1540280) (lf 918829989012013102) (lf 1540280) (lf 1540280)) (node (lf 119311441748167) (lf 1022425977399590938) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224653533) (lf 8191210135125922136086) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 761883) (lf 1026938371710943318) (lf 761883) (lf 761883)) (node (lf 69823350956063) (lf 113255738097728) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364418639) (lf 1044959920871243838) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309861) (lf 8560118009296671146032) (lf 3309861) (lf 3309861))) (node (node (lf 125905692598437) (lf 774706003769131038) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 1117005965339394126) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 7010555458514021908492) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359067) (lf 1153040265822011472) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286727) (lf 3342697) (lf 286727) (lf 286727)) (node (lf 3288670245) (lf 86868935311390) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 9371972927815693402198) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 8560280119092047478796) (lf 1941707) (lf 1941707))) (node (node (lf 10403029131) (lf 1116979577932939294) (lf 10403029131) (lf 10403029131)) (node (lf 91277957880799342247591950) (lf 918828888426643500) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1712209) (lf 1022425976594284558) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 990882084149297172) (lf 811059) (lf 811059))) (node (node (lf 10256524826167014998022) (lf 9060483136) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1515673) (lf 1135002771931267118) (lf 1515673) (lf 1515673)) (node (lf 14564384969) (lf 1022438072698765348) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118423230) (lf 6936804518712649908250) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 4228112399) (lf 125351037239303) (lf 4228112399) (lf 4228112399)) (node (lf 4362592317) (lf 7516979264) (lf 4362592317) (lf 4362592317)) (node (lf 827491) (lf 1044959922079203408) (lf 827491) (lf 827491)) (node (lf 3359035) (lf 8560262124484747264048) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9371909846634584522782) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 1117018059967332448) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501029) (lf 8191029986742780477454) (lf 8389501029) (lf 8389501029))) (node (node (lf 774698310208405636) (lf 94566926254124) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715618958) (lf 1035922479141093420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912791167120) (lf 138001863180308) (lf 114912791167120) (lf 114912791167120)) (node (lf 2039929) (lf 140750239547412) (lf 2039929) (lf 2039929))) (node (node (lf 3825410069) (lf 1026932874152804428) (lf 3825410069) (lf 3825410069)) (node (lf 105015911211163) (lf 1144016568389730362) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057755) (lf 1022424879364341808) (lf 68725987057755) (lf 68725987057755)) (node (lf 3178761) (lf 8191291202118238208026) (lf 3178761) (lf 3178761))) (node (node (lf 999886538786652302) (lf 139646433230853) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8338874188302428700867) (lf 927853679867445324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062975421309026468) (lf 6124958620587021942796) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260741) (lf 8191291220809935880252) (lf 3260741) (lf 3260741)))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 9150620975343705309214) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 9298276031209849946212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210991) (lf 8191147080333092323342) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600770206283894702214) (lf 95666437881902) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524526761) (lf 963865983540789294) (lf 97318524526761) (lf 97318524526761)) (node (lf 14765670596) (lf 1022425977131155478) (lf 14765670596) (lf 14765670596)) (node (lf 1007707) (lf 8117261029244364079126) (lf 1007707) (lf 1007707))) (node (node (lf 50031738707979) (lf 113258624057422) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107757) (lf 1135009369001033786) (lf 8389107757) (lf 8389107757)) (node (lf 53332690001999) (lf 140754334187576) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162391) (lf 8191147093527231856678) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 1135033558861054054) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 963883575995449422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 140746883760140) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490127) (lf 1153030369411907652) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646727) (lf 86870478815262) (lf 1646727) (lf 1646727)) (node (lf 130304812884109) (lf 7600896322462261133356) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967751) (lf 1022438071088152588) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695761) (lf 8191345238716696985614) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11879456911) (lf 102261024309253) (lf 11879456911) (lf 11879456911)) (node (lf 12819308711) (lf 8486430111093989425198) (lf 12819308711) (lf 12819308711)) (node (lf 119311441649815) (lf 1130522264061280282) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606910172) (lf 8191291199919214952470) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6241345549) (lf 1135024762768031830) (lf 6241345549) (lf 6241345549)) (node (lf 69823216607263) (lf 113257214492736) (lf 69823216607263) (lf 69823216607263)) (node (lf 122609976598687) (lf 1022435875822960708) (lf 122609976598687) (lf 122609976598687)) (node (lf 3309863) (lf 8191201142220318539824) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 7600842271570151194654) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 1035941171509903438) (lf 7047028807) (lf 7047028807)) (node (lf 9150634525732254580904) (lf 7010609501709550452748) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490139) (lf 8560289163674697580624) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3506539) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 7600977379558972555294) (lf 7046832169) (lf 7046832169)) (node (lf 6107521091) (lf 1144031961552912470) (lf 6107521091) (lf 6107521091)) (node (lf 1958091) (lf 693632409685622798) (lf 1958091) (lf 1958091))) (node (node (lf 11476787339) (lf 1144001175697211422) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 9298077842039919706156) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418185) (lf 1130525561790906382) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056403) (lf 140748628738068) (lf 2056403) (lf 2056403))) (node (node (lf 10671562903) (lf 7516717061) (lf 10671562903) (lf 10671562903)) (node (lf 16711622825) (lf 1135002771931398190) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043033) (lf 1022413883576811558) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304291885304) (lf 7674692296060883664922) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 34636696838159) (lf 126450683084807) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738222010417) (lf 1035953265466703936) (lf 35738222010417) (lf 35738222010417)) (node (lf 1859779) (lf 1044959922616074328) (lf 1859779) (lf 1859779)) (node (lf 3506491) (lf 8560289146082511536176) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 1134993975838195742) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 1117019159478976608) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 7010456380421731205134) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 1116987274514333740) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 1144008871808598060) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761491) (lf 124809334456340) (lf 1761491) (lf 1761491)) (node (lf 13872496543863466164280) (lf 999913472794427412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5973155865) (lf 1135019265209892940) (lf 5973155865) (lf 5973155865)) (node (lf 1126003273486385306) (lf 927843784262795322) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8389369947) (lf 1044959919931719728) (lf 8389369947) (lf 8389369947)) (node (lf 3293449) (lf 1153040262198132762) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140077751713934) (lf 1035953267547095140) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940559313576148996) (lf 112156629221452) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 8117206980551277395980) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211591) (lf 8560280145480326545468) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 1144001175227334686) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 1022399588180606988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 8560136005003482988558) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 95666572230702) (lf 1187857) (lf 1187857)) (node (lf 797232803100295312) (lf 1035923578652459054) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775720983) (lf 1044959918186889238) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056379) (lf 7305658333195195957270) (lf 2056379) (lf 2056379))) (node (node (lf 86871821664394) (lf 1144027563976278094) (lf 86871821664394) (lf 86871821664394)) (node (lf 16980091053) (lf 1144016568390123578) (lf 16980091053) (lf 16980091053)) (node (lf 53332689936415) (lf 1022435875286089788) (lf 53332689936415) (lf 53332689936415)) (node (lf 3293463) (lf 8191210143922015158310) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 139647037456496) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 9371909873022863589454) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227529) (lf 7674539165976971395084) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342673) (lf 8191291226307494019142) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646725) (lf 927828393717252126) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486540) (lf 918828887084367916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967695) (lf 140752723214348) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510795824) (lf 828744798566531092) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027202705) (lf 102263507779642) (lf 14027202705) (lf 14027202705)) (node (lf 12752191654) (lf 963865983809404974) (lf 12752191654) (lf 12752191654)) (node (lf 122609976533143) (lf 1130525562596212762) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089087) (lf 8560289131788860375062) (lf 2089087) (lf 2089087))) (node (node (lf 499725) (lf 6443188231) (lf 499725) (lf 499725)) (node (lf 12819325087) (lf 117653784674368) (lf 12819325087) (lf 12819325087)) (node (lf 122609909481630) (lf 140752723673156) (lf 122609909481630) (lf 122609909481630)) (node (lf 3506477) (lf 8117423173124600873008) (lf 3506477) (lf 3506477))) (node (node (lf 10847144907794660253702) (lf 9371729702649489375262) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047094345) (lf 117654187360342) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 1153024868095590412) (lf 893027) (lf 893027)) (node (lf 3408225) (lf 1153042465382170712) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 927828390697353246) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 136347495694426) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 990869989521260558) (lf 2056395) (lf 2056395))) (node (node (lf 7453250302387237781643) (lf 837764097616855084) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221903) (lf 963864884297777196) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553310987325458780586000) (lf 124804636262420) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131109) (lf 140749299908628) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 136348368306240) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 963872580610555962) (lf 32439015923739) (lf 32439015923739)) (node (lf 52233044189211) (lf 1022425978204897318) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249042680) (lf 8560136011600552755226) (lf 17249042680) (lf 17249042680))) (node (node (lf 105014032031887) (lf 7516979207) (lf 105014032031887) (lf 105014032031887)) (node (lf 11806208975238779568176) (lf 126451354222656) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 107598678076773038304280644) (lf 1044959922884509788) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375425) (lf 1153024871048380472) (lf 3375425) (lf 3375425)))) (node (node (node (lf 303109) (lf 3375485) (lf 303109) (lf 303109)) (node (lf 11745452195) (lf 86868935573534) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 138546787516512) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 1153006176531857422) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723237347941498886) (lf 95661806960645) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695672361) (lf 837765192497971246) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134419) (lf 127558583386132) (lf 14430134419) (lf 14430134419)) (node (lf 141303956054201) (lf 999920069864292372) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 118759605084310) (lf 113258623877198) (lf 118759605084310) (lf 118759605084310)) (node (lf 4362575931) (lf 963872580879171642) (lf 4362575931) (lf 4362575931)) (node (lf 8389369933) (lf 1022424879901212728) (lf 8389369933) (lf 8389369933)) (node (lf 3244303) (lf 1153043560733065242) (lf 3244303) (lf 3244303))) (node (node (lf 6510092319) (lf 1117018060839911524) (lf 6510092319) (lf 6510092319)) (node (lf 13758963909) (lf 112157703012428) (lf 13758963909) (lf 13758963909)) (node (lf 128108608413863) (lf 792710503452540940) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 8117504245614475083838) (lf 3342663) (lf 3342663)))) (node (node (node (lf 335879) (lf 126452897726469) (lf 335879) (lf 335879)) (node (lf 103915460059277) (lf 7895990184446622285868) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523106831) (lf 792710506875322380) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 1153025967741452302) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957263) (lf 1144009971790233646) (lf 5435957263) (lf 5435957263)) (node (lf 3959840803) (lf 1144009971319963694) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151174) (lf 1022418280818081818) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675347516) (lf 8191147084731138834454) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 837756402512576650) (lf 117654187327493) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244511) (lf 112156629106752) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909938719) (lf 140752723607612) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326241) (lf 8191291208715307974694) (lf 3326241) (lf 3326241))) (node (node (lf 11611185315) (lf 1144052852743716988) (lf 11611185315) (lf 11611185315)) (node (lf 8486430125394151096454) (lf 1135020364117262414) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 1153006176397639692) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178841) (lf 1153043563685855302) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384601) (lf 86867861291013) (lf 1384601) (lf 1384601)) (node (lf 34637904994347) (lf 94564442964012) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405532684431) (lf 1022401787338113038) (lf 131405532684431) (lf 131405532684431)) (node (lf 958563) (lf 792718200033984532) (lf 958563) (lf 958563))) (node (node (lf 1812127763) (lf 1144016568860000314) (lf 1812127763) (lf 1812127763)) (node (lf 12752044182) (lf 95663954804782) (lf 12752044182) (lf 12752044182)) (node (lf 999917878962077846) (lf 1022413883442593828) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 14093884496544365527102) (lf 6789194537325686030362) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1302559) (lf 8926396506) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 6443188288) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510338141) (lf 1022439174492110918) (lf 6510338141) (lf 6510338141)) (node (lf 3457327) (lf 1153029268558086192) (lf 3457327) (lf 3457327))) (node (node (lf 15503515811) (lf 9297996769550045495326) (lf 15503515811) (lf 15503515811)) (node (lf 14564270279) (lf 1144031961552732246) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 1153029266142167052) (lf 909355) (lf 909355)) (node (lf 3391845) (lf 1153043565162250332) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 86867861569566) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 1135024762163822678) (lf 14564335817) (lf 14564335817)) (node (lf 1958125) (lf 8117540246923703418892) (lf 1958125) (lf 1958125))) (node (node (lf 1006739467) (lf 1035914784774340638) (lf 1006739467) (lf 1006739467)) (node (lf 61027123601455) (lf 1144008871808335916) (lf 61027123601455) (lf 61027123601455)) (node (lf 8781650092566125297806) (lf 1022418280012775438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974931) (lf 1044919782924828692) (lf 974931) (lf 974931))) (node (node (lf 115459056910483) (lf 8926216256) (lf 115459056910483) (lf 115459056910483)) (node (lf 11511308769138242289688) (lf 1035923578652721198) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 12691792317210438467608) (lf 1022425978070679588) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140203773386943) (lf 8191147086930162090010) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2080563215) (lf 139647037456474) (lf 2080563215) (lf 2080563215)) (node (lf 1144019321196232862) (lf 139646433181760) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6510321745) (lf 1022438075651555408) (lf 6510321745) (lf 6510321745)) (node (lf 3227961) (lf 1153035865627951152) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 963857187716382750) (lf 12416589993) (lf 12416589993)) (node (lf 44535388921869) (lf 139646433362010) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389533805) (lf 6493929531958414721038) (lf 8389533805) (lf 8389533805))) (node (node (lf 112709673787531) (lf 918828890909671468) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959783715651750) (lf 94565516918828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912791199944) (lf 124806918242324) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523800679) (lf 999902477677985812) (lf 8523800679) (lf 8523800679))) (node (node (lf 204823) (lf 963882479369502796) (lf 204823) (lf 204823)) (node (lf 94905178124557991190806554) (lf 102262098100282) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825607806998102042) (lf 140752723427366) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3514795) (lf 8117450182627737239578) (lf 3514795) (lf 3514795))) (node (node (lf 122608365592727) (lf 136348502524000) (lf 122608365592727) (lf 122608365592727)) (node (lf 13624729795) (lf 139646433361984) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040484) (lf 140754334498910) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3547567) (lf 1153043562746331192) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 1026907583976079390) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 9150621013826612281444) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211047) (lf 7010555459613533536270) (lf 7584211047) (lf 7584211047))) (node (node (lf 113811198697611) (lf 927837189676056622) (lf 113811198697611) (lf 113811198697611)) (node (lf 91882494649641645491191824) (lf 9371783754641110941742) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 120960776290500) (lf 1022408384944848918) (lf 120960776290500) (lf 120960776290500)) (node (lf 136904768684216) (lf 6493947550754970746902) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 3959644171) (lf 1026933973664432206) (lf 3959644171) (lf 3959644171)) (node (lf 4362575917) (lf 1035930175722487866) (lf 4362575917) (lf 4362575917)) (node (lf 53332690034767) (lf 1022439173552586808) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195157) (lf 8191345250811324891172) (lf 3195157) (lf 3195157))) (node (node (lf 794689) (lf 126452763590758) (lf 794689) (lf 794689)) (node (lf 56630687899719) (lf 1035940071998275660) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 990868890009632780) (lf 1908841) (lf 1908841)) (node (lf 3408207) (lf 1153049060707205182) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1187975) (lf 86865713807365) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 9371729710346070769708) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609573945547) (lf 1022425976460066828) (lf 122609573945547) (lf 122609573945547)) (node (lf 1144045712428351662) (lf 1153035863346249742) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 663569) (lf 927843786745823290) (lf 663569) (lf 663569)) (node (lf 1507492) (lf 7896134300734210031662) (lf 1507492) (lf 1507492)) (node (lf 119311441748119) (lf 1022431474957811738) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224653501) (lf 1153025968278323222) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1812111373) (lf 1035945570965700694) (lf 1812111373) (lf 1812111373)) (node (lf 34638576082975) (lf 113256140750912) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825364418591) (lf 140754334236734) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162407) (lf 1153022671488221232) (lf 3162407) (lf 3162407))) (node (node (lf 15369314469) (lf 774706004842872862) (lf 15369314469) (lf 15369314469)) (node (lf 4899528773) (lf 1135020364117311566) (lf 4899528773) (lf 4899528773)) (node (lf 1117020816129425608) (lf 8117360102938608271372) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391835) (lf 8191345275000580702288) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3359083) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 1116979577060065310) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 9298194958719975735382) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 1153042460281896972) (lf 1941675) (lf 1941675))) (node (node (lf 11476770955) (lf 1116979578067157022) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 8486421102795223040044) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412365) (lf 1022431474152505358) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 999889283538255892) (lf 679987) (lf 679987))) (node (node (lf 84023517438318590189256710) (lf 125353251864640) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2039993) (lf 1144009971320225838) (lf 2039993) (lf 2039993)) (node (lf 16711885015) (lf 1022439172210409508) (lf 16711885015) (lf 16711885015)) (node (lf 1148555359906676926) (lf 7674674281662374150170) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6375596047) (lf 125353386082400) (lf 6375596047) (lf 6375596047)) (node (lf 35738356228145) (lf 136347495694400) (lf 35738356228145) (lf 35738356228145)) (node (lf 843875) (lf 140751447810128) (lf 843875) (lf 843875)) (node (lf 3391803) (lf 8191345257408394657840) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 86867861782558) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 1135032458745249888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 1153003977508569102) (lf 7315693645) (lf 7315693645))) (node (node (lf 918813498284261508) (lf 1026915281966759980) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 94565516967980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912656949392) (lf 124807857881108) (lf 114912656949392) (lf 114912656949392)) (node (lf 66528306077785) (lf 140750642249748) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5972893717) (lf 1035940073407561804) (lf 5972893717) (lf 5972893717)) (node (lf 1126004373065261226) (lf 7600977394952135344186) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6510321755) (lf 1022431476434206768) (lf 6510321755) (lf 6510321755)) (node (lf 3211529) (lf 8560226083593100328986) (lf 3211529) (lf 3211529))) (node (node (lf 999903581552459926) (lf 139646903238752) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 8412643151291691417676) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 6493893502061884063756) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 1153035866433257532) (lf 3293509) (lf 3293509)))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 9298194927933650157598) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707800064226900869260) (lf 9298276032309361573990) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 8560081961807954444302) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842263877932630150) (lf 1026916381478387758) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524526737) (lf 95663551938606) (lf 97318524526737) (lf 97318524526737)) (node (lf 14765719748) (lf 1022431474689376278) (lf 14765719748) (lf 14765719748)) (node (lf 1007675) (lf 8191048005539336503318) (lf 1007675) (lf 1007675))) (node (node (lf 102815008776339) (lf 113258758275150) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107373) (lf 1144016568389992506) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701911) (lf 1022424880169648188) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211543) (lf 8560081975002093977638) (lf 3211543) (lf 3211543))) (node (node (lf 11476967587) (lf 1144040758115811430) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 963883576398102606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 1153003977374351372) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178833) (lf 1153035866970128452) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1187973) (lf 918821194328277022) (lf 1187973) (lf 1187973)) (node (lf 6936768500368374268044) (lf 837764095133827116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 1022439170599796748) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454063665) (lf 1153042460416114702) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 102263507648570) (lf 14026940559) (lf 14026940559)) (node (lf 12819308695) (lf 927837188266770478) (lf 12819308695) (lf 12819308695)) (node (lf 122609976631495) (lf 1022438072027676698) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153060609606910140) (lf 1153035863883120662) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 172045) (lf 1144031962157006934) (lf 172045) (lf 172045)) (node (lf 11732417495893935505438) (lf 1117005965339246656) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 140202699579551) (lf 1022438074846249028) (lf 140202699579551) (lf 140202699579551)) (node (lf 3375405) (lf 8560136023695180660784) (lf 3375405) (lf 3375405))) (node (node (lf 10846892702916925472774) (lf 783713202621235230) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416069) (lf 9298194954321929224270) (lf 5436416069) (lf 5436416069)) (node (lf 1117020816129196200) (lf 7674692288364302270476) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3539291) (lf 1153043564356943952) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548883) (lf 3539307) (lf 548883) (lf 548883)) (node (lf 7046897705) (lf 918821191845249054) (lf 7046897705) (lf 7046897705)) (node (lf 6107521035) (lf 125351037239386) (lf 6107521035) (lf 6107521035)) (node (lf 1958059) (lf 747675606019375118) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 1144001175831429150) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 9371864818334892130348) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 1044959917650018318) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 846773490995822612) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 8926396480) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 1144009971320356910) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 1022420480646676518) (lf 16711885001) (lf 16711885001)) (node (lf 141304291885304) (lf 7969840201240773361690) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 87421577519247) (lf 126452897726560) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362575929) (lf 125351842578496) (lf 4362575929) (lf 4362575929)) (node (lf 1859747) (lf 140752723837016) (lf 1859747) (lf 1859747)) (node (lf 3522875) (lf 1153043562209460272) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 1144001175227154462) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 1135033558256894048) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 8117261024846317568014) (lf 7315497005) (lf 7315497005))) (node (node (lf 43433863667727) (lf 1135001673023848492) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189365777) (lf 1026915280557473836) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728707) (lf 138003473989652) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466033208) (lf 140751447654420) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416393367) (lf 1144026464464650316) (lf 12416393367) (lf 12416393367)) (node (lf 1126004372998013082) (lf 8412643141396086767674) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725987057741) (lf 140752723509296) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326217) (lf 8191345245313766752282) (lf 3326217) (lf 3326217))) (node (node (lf 253977) (lf 1035953267681312868) (lf 253977) (lf 253977)) (node (lf 11953940561512800755716) (lf 112157702963276) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563297027211302) (lf 1152999579327774732) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227975) (lf 1153042463503122492) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 103915728511147) (lf 783720897457799212) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 1022401787203895308) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 1153024868229808142) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973581) (lf 1116988374025961518) (lf 1140973581) (lf 1140973581)) (node (lf 97318457409680) (lf 95665028333614) (lf 97318457409680) (lf 97318457409680)) (node (lf 65426915254343) (lf 140754333909014) (lf 65426915254343) (lf 65426915254343)) (node (lf 2072701) (lf 1153012774138593302) (lf 2072701) (lf 2072701))) (node (node (lf 102265185853586) (lf 1144027564110495822) (lf 102265185853586) (lf 102265185853586)) (node (lf 138551150198956) (lf 927853678659469376) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825498701855) (lf 1022438074309378108) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 1153025969352065062) (lf 3326231) (lf 3326231))) (node (node (lf 10773096719422698307588) (lf 1135043454465704056) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127007486173379) (lf 113256140849230) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227497) (lf 8117261023746805940236) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424599) (lf 1153035867104346182) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253521) (lf 963857190736281630) (lf 1253521) (lf 1253521)) (node (lf 8707709974640019669132) (lf 927836086473326636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 113813078204559) (lf 140754333827084) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488242360368) (lf 936831191234035732) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 936845489248256140) (lf 1116994971095728186) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12752191638) (lf 963865984212058158) (lf 12752191638) (lf 12752191638)) (node (lf 999917878962176198) (lf 1044959918455324698) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 14093884496544902529118) (lf 1153043560464629782) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 761869) (lf 9060483162) (lf 761869) (lf 761869)) (node (lf 17114325179) (lf 117654187327552) (lf 17114325179) (lf 17114325179)) (node (lf 139652943757470) (lf 140754334285892) (lf 139652943757470) (lf 139652943757470)) (node (lf 3522861) (lf 8191210149419573297200) (lf 3522861) (lf 3522861))) (node (node (lf 11745435815) (lf 837756396404949022) (lf 11745435815) (lf 11745435815)) (node (lf 7047159881) (lf 1026938369496268886) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 8117423153333391573004) (lf 893003) (lf 893003)) (node (lf 3473761) (lf 1153043564893814872) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 927828391100006430) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 138546787385434) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 999877188910219278) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 94562295316485) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 963864884700430380) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553901283135817486237712) (lf 124804904730644) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566565) (lf 140749836845076) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429708439) (lf 136347495432199) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124558541550665770) (lf 102260621705274) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 1022431475763118118) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162371) (lf 1153024869035114522) (lf 3162371) (lf 3162371))) (node (node (lf 122606218076303) (lf 9060614240) (lf 122606218076303) (lf 122606218076303)) (node (lf 4765294659) (lf 1117019159478976576) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 140752723869788) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408193) (lf 7674701319752812838968) (lf 3408193) (lf 3408193)))) (node (node (node (lf 565253) (lf 3391869) (lf 565253) (lf 565253)) (node (lf 12550791339) (lf 1116979577060327454) (lf 12550791339) (lf 12550791339)) (node (lf 130306960662733) (lf 139646433362016) (lf 130306960662733) (lf 130306960662733)) (node (lf 16980484301) (lf 1153011674090078222) (lf 16980484301) (lf 16980484301))) (node (node (lf 81605370723245044590043142) (lf 95666437619758) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 62126769446957) (lf 7600896323561772761134) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832836819) (lf 17181728788) (lf 14832836819) (lf 14832836819)) (node (lf 136904835801273) (lf 1044956066809085972) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 113258758094926) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 963872581281824826) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353229) (lf 1022425979412856888) (lf 16980353229) (lf 16980353229)) (node (lf 3260687) (lf 1153049058291286042) (lf 3260687) (lf 3260687))) (node (node (lf 532505) (lf 1135032459349426276) (lf 532505) (lf 532505)) (node (lf 125907840344261) (lf 1117004865827766348) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071984270166999238) (lf 846753699786293260) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3375437) (lf 8191291221909447508030) (lf 3375437) (lf 3375437)))) (node (node (node (lf 204817) (lf 774706006386376734) (lf 204817) (lf 204817)) (node (lf 103915728511141) (lf 783720899202629676) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784527) (lf 1022413881831981068) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911023) (lf 1153029266276384782) (lf 16040911023) (lf 16040911023))) (node (node (lf 139277) (lf 102258876825605) (lf 139277) (lf 139277)) (node (lf 3959840787) (lf 7600977388355065577518) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151126) (lf 1022420479841370138) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675216444) (lf 1153018271696814102) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 221205) (lf 117656670437462) (lf 221205) (lf 221205)) (node (lf 69823350956091) (lf 112157702848576) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 140754334220348) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178789) (lf 1153049059096592422) (lf 3178789) (lf 3178789))) (node (node (lf 125905692565667) (lf 1144052852877934716) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466154191170060422) (lf 1144027563506221134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835916005) (lf 8191093036038052151308) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227993) (lf 1153049061244076102) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1646745) (lf 86870344859678) (lf 1646745) (lf 1646745)) (node (lf 26941189349391) (lf 1026915279751872556) (lf 26941189349391) (lf 26941189349391)) (node (lf 131406606491791) (lf 1130488178395004942) (lf 131406606491791) (lf 131406606491791)) (node (lf 958547) (lf 846761396367736852) (lf 958547) (lf 958547))) (node (node (lf 3422740499) (lf 113258757996608) (lf 3422740499) (lf 3422740499)) (node (lf 1515577) (lf 1026916379263713326) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 1022418281489170468) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 115457101795695841518534718) (lf 6936768489915630878746) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2080595991) (lf 9060614234) (lf 2080595991) (lf 2080595991)) (node (lf 12819226783) (lf 126450683035712) (lf 12819226783) (lf 12819226783)) (node (lf 53332690018385) (lf 1130525565549002822) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506479) (lf 1153030368069730352) (lf 3506479) (lf 3506479))) (node (node (lf 15503581351) (lf 918821190502973470) (lf 15503581351) (lf 15503581351)) (node (lf 15638012103) (lf 1026938369496318038) (lf 15638012103) (lf 15638012103)) (node (lf 811083) (lf 1153030365653811212) (lf 811083) (lf 811083)) (node (lf 3424613) (lf 1153049062720471132) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 90119) (lf 3506535) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 1026907583170478110) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 1144031961552781398) (lf 15638077641) (lf 15638077641)) (node (lf 1941731) (lf 1153040261258608652) (lf 1941731) (lf 1941731))) (node (node (lf 1812062219) (lf 86870344990750) (lf 1812062219) (lf 1812062219)) (node (lf 34637770711055) (lf 7600977387255553949740) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 1022421578547707918) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974899) (lf 140747823333396) (lf 974899) (lf 974899))) (node (node (lf 1243006692703223812) (lf 6040322055) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11511308769138242289688) (lf 95665028595758) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 12691900403601495359512) (lf 1022431475628900388) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153061709118554334) (lf 8560081968405024210970) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 4228112407) (lf 125351037239301) (lf 4228112407) (lf 4228112407)) (node (lf 35738356260921) (lf 125351037239360) (lf 35738356260921) (lf 35738356260921)) (node (lf 6510288977) (lf 1022439175163199568) (lf 6510288977) (lf 6510288977)) (node (lf 3277113) (lf 8117540266714912718896) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 963857188119035934) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 1035953265466703968) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 7010438366023221690382) (lf 7584194637) (lf 7584194637))) (node (node (lf 112711552835723) (lf 918828891043889196) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 1144008871808548908) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 941365585509941392) (lf 124807186710548) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800663) (lf 140750105313300) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 112159112249420) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559963) (lf 1116994970222854202) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810525) (lf 1022418282294476848) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 8560181047596826542106) (lf 3547567) (lf 3547567))) (node (node (lf 122608365592719) (lf 138547391594592) (lf 122608365592719) (lf 122608365592719)) (node (lf 14161600707) (lf 1144050653250650176) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 140753059471464) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178821) (lf 8560145037491505184828) (lf 3178821) (lf 3178821)))) (node (node (node (lf 122887) (lf 3539325) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 9150611968144450551838) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 9298194966416557129828) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523751535) (lf 7674638246268285353998) (lf 8523751535) (lf 8523751535))) (node (node (lf 113811198828687) (lf 963865986695086126) (lf 113811198828687) (lf 113811198828687)) (node (lf 91882494649641645491159056) (lf 918829986595995694) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14765719762) (lf 1022418280549646358) (lf 14765719762) (lf 14765719762)) (node (lf 1024123) (lf 7010456384819777716246) (lf 1024123) (lf 1024123))) (node (node (lf 6107389979) (lf 1035941172919189582) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311917) (lf 102262098362426) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701915) (lf 1044959920468590648) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 1153049058962374692) (lf 3277077) (lf 3277077))) (node (node (lf 10625756967207314849808) (lf 1117019159478976517) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 47834057990211) (lf 9150621000632472748108) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454243941) (lf 999876089398591500) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440975) (lf 7674737355146901635140) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1253511) (lf 86870344597534) (lf 1253511) (lf 1253511)) (node (lf 103915460010125) (lf 837764092986343468) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 1022431474018287628) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913457) (lf 8191327224318187470862) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436219409) (lf 963872583764852794) (lf 5436219409) (lf 5436219409)) (node (lf 1540260) (lf 927837186790375470) (lf 1540260) (lf 1540260)) (node (lf 122610110881991) (lf 1130517866014703642) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224522429) (lf 8191246163922941165590) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 4093861909) (lf 117656670568534) (lf 4093861909) (lf 4093861909)) (node (lf 69823216705583) (lf 1026933971449659456) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364353055) (lf 1022425980218163268) (lf 69825364353055) (lf 69825364353055)) (node (lf 3211559) (lf 7010609521500759752752) (lf 3211559) (lf 3211559))) (node (node (lf 15369347237) (lf 9297933719155262193694) (lf 15369347237) (lf 15369347237)) (node (lf 5436416071) (lf 1144027563506270286) (lf 5436416071) (lf 5436416071)) (node (lf 1117020816129425576) (lf 1153018271025725452) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440987) (lf 8560280156475442823248) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 1134993975837982750) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 9371981935014948159574) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 1153043559793541132) (lf 1958115) (lf 1958115))) (node (node (lf 13624254603) (lf 1134993976442454046) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155307) (lf 918828889500385324) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843434573) (lf 1022435872199081998) (lf 62127843434573) (lf 62127843434573)) (node (lf 111830139851395718072385586) (lf 140748494503956) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777027746147745798) (lf 126450682822661) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622825) (lf 9298194936729743179822) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 1044959919126413348) (lf 14564384921) (lf 14564384921)) (node (lf 141304359002361) (lf 1153022670011826202) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6375858207) (lf 126450683084805) (lf 6375858207) (lf 6375858207)) (node (lf 4362592313) (lf 138546787385408) (lf 4362592313) (lf 4362592313)) (node (lf 1876195) (lf 140752723771472) (lf 1876195) (lf 1876195)) (node (lf 3440955) (lf 8560280138883256778800) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 1026907583170691102) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939107644646129676) (lf 1144039658134208608) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 6493947546356924235790) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828891447050372) (lf 94566926385196) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 1116987273641721900) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 124808529051668) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 140750776483860) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 466969) (lf 112159112429644) (lf 466969) (lf 466969)) (node (lf 1126004373065261210) (lf 918836585008037946) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 68725718605901) (lf 1022435874480783408) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227913) (lf 1153035864151556122) (lf 3227913) (lf 3227913))) (node (node (lf 999903581552459918) (lf 139646433230855) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953832472922519257092) (lf 9150512914241415659596) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273252903) (lf 7010402336126691033100) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 8117540273311982485564) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1171591) (lf 3441023) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 9371981904228622581790) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 1022395190134030348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 1153018271159943182) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842271574581174406) (lf 1035923580733145134) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 797232803100295312) (lf 95663954591790) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 1022438071759241238) (lf 1761367) (lf 1761367)) (node (lf 2072827) (lf 1153006177068728342) (lf 2072827) (lf 2072827))) (node (node (lf 102815008776331) (lf 1117005966212005966) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091067) (lf 8486529196882861523002) (lf 16980091067) (lf 16980091067)) (node (lf 53332690001951) (lf 1022425979681292348) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227927) (lf 8117414160427787976742) (lf 3227927) (lf 3227927))) (node (node (lf 11476983971) (lf 138547391594608) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 8486466157483194499150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 6493947545257412608012) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244369) (lf 1153043563551637572) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253509) (lf 918821194462494750) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488486564) (lf 837764096207568940) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131406606508239) (lf 1130525561656688652) (lf 131406606508239) (lf 131406606508239)) (node (lf 13577312605488510992464) (lf 1153043559927758862) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456909) (lf 102261024309255) (lf 11879456909) (lf 11879456909)) (node (lf 12416508055) (lf 9150512897748741242926) (lf 12416508055) (lf 12416508055)) (node (lf 122609976631447) (lf 1130524463084568602) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153060609606779068) (lf 8191345243114743496726) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 499733) (lf 6443188229) (lf 499733) (lf 499733)) (node (lf 96114251527134608856825886) (lf 1135020364117164096) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202699514015) (lf 1022439174357893188) (lf 140202699514015) (lf 140202699514015)) (node (lf 3391789) (lf 1153024870511509552) (lf 3391789) (lf 3391789))) (node (node (lf 88859811084653856798556166) (lf 783713203023888414) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 9371981930616901648462) (lf 7047028805) (lf 7047028805)) (node (lf 1117020815994978472) (lf 8117414146134136815628) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3318163) (lf 1153049061915164752) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 918821192918990878) (lf 11342766245) (lf 11342766245)) (node (lf 13893214411) (lf 126450683084890) (lf 13893214411) (lf 13893214411)) (node (lf 1859787) (lf 846754799297921038) (lf 1859787) (lf 1859787))) (node (node (lf 11476885643) (lf 783720902088310828) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155279) (lf 927836087681400876) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192777) (lf 140752723230734) (lf 62128917192777) (lf 62128917192777)) (node (lf 16779067602) (lf 936845484885409812) (lf 16779067602) (lf 16779067602))) (node (node (lf 10671546515) (lf 7516717063) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399003) (lf 918836583665762362) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711884953) (lf 1022421580158320678) (lf 16711884953) (lf 16711884953)) (node (lf 17249059068) (lf 8117414153830718210074) (lf 17249059068) (lf 17249059068))) (node (node (lf 105014032031895) (lf 7516979205) (lf 105014032031895) (lf 105014032031895)) (node (lf 4362575921) (lf 1117018059967332416) (lf 4362575921) (lf 4362575921)) (node (lf 1876069) (lf 140754334449752) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 1153049059767681072) (lf 3309887) (lf 3309887)))) (node (node (node (lf 106501) (lf 3187075) (lf 106501) (lf 106501)) (node (lf 12550774955) (lf 1026907583170740254) (lf 12550774955) (lf 12550774955)) (node (lf 121509793849485) (lf 1144040757645852768) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484325) (lf 8191048001141289992206) (lf 16980484325) (lf 16980484325))) (node (node (lf 81604190059559036492267526) (lf 1144008872278605868) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695688749) (lf 1135001672419770412) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728659) (lf 124809468690452) (lf 1728659) (lf 1728659)) (node (lf 141303956185305) (lf 990910671452045332) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563877015) (lf 963883578881130574) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 927843785336537146) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 140754334122032) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 8560280126788628873242) (lf 3195149) (lf 3195149))) (node (node (lf 532511) (lf 125353251962980) (lf 532511) (lf 532511)) (node (lf 13758931139) (lf 1135019264605634636) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777095) (lf 693631310173995020) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 1153043563014766652) (lf 3260743) (lf 3260743)))) (node (node (node (lf 139271) (lf 8926265351) (lf 139271) (lf 139271)) (node (lf 97318390292621) (lf 7527055302971760164908) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523139599) (lf 1022407284762116108) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449731119) (lf 8117423154432903200782) (lf 7449731119) (lf 7449731119))) (node (node (lf 139279) (lf 1116988373152940039) (lf 139279) (lf 139279)) (node (lf 97318457376912) (lf 1116988373153087534) (lf 97318457376912) (lf 97318457376912)) (node (lf 48934106488855) (lf 1022407285701640218) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329366109) (lf 6936768487716607623190) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 102265185853578) (lf 117656670388310) (lf 102265185853578) (lf 102265185853578)) (node (lf 1564735) (lf 963882476215304256) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 1022439173821022268) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178785) (lf 7969930279830390702118) (lf 3178785) (lf 3178785))) (node (node (lf 88255274378863047984037892) (lf 1144050653720461432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 113257214591054) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738633) (lf 8191048000041778364428) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473751) (lf 8191327255104513048646) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1384593) (lf 86870344810526) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488437388) (lf 963864884029161516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439694991) (lf 124804099375118) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312604388730732592) (lf 972859988789870612) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1204243) (lf 1135009369605242938) (lf 1204243) (lf 1204243)) (node (lf 12349390998) (lf 963865985285799982) (lf 12349390998) (lf 12349390998)) (node (lf 999917878962176150) (lf 140754333941786) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 14093884496544902529086) (lf 1153049058022850582) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 761917) (lf 125353251864666) (lf 761917) (lf 761917)) (node (lf 105015911243935) (lf 117655261069376) (lf 105015911243935) (lf 105015911243935)) (node (lf 139652943691934) (lf 1022431477910601798) (lf 139652943691934) (lf 139652943691934)) (node (lf 3359023) (lf 8560145030894435418160) (lf 3359023) (lf 3359023))) (node (node (lf 11745419427) (lf 837756398552432670) (lf 11745419427) (lf 11745419427)) (node (lf 13490512069) (lf 1035945568885227606) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 1153025967607234572) (lf 892971) (lf 892971)) (node (lf 3490145) (lf 1153049062452035672) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 8486430102297896402974) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 139646433230938) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023323630321834) (lf 140747017977870) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3020038157) (lf 94566925991980) (lf 3020038157) (lf 3020038157)) (node (lf 105015105872015) (lf 963864885774172204) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901350691461298454544) (lf 124805575901204) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523817079) (lf 855787287454646292) (lf 8523817079) (lf 8523817079))) (node (node (lf 7895918115861830975622) (lf 138547391594560) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550665754) (lf 102261024358458) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 1022438072832983078) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195139) (lf 8117423161029972967450) (lf 3195139) (lf 3195139))) (node (node (lf 122608365592731) (lf 136347495694341) (lf 122608365592731) (lf 122608365592731)) (node (lf 5033746499) (lf 1144040757645852736) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076771388835266596) (lf 140754334482524) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473729) (lf 8191210153817619808312) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1155205) (lf 3416479) (lf 1155205) (lf 1155205)) (node (lf 11745452171) (lf 1134993975838244894) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301325) (lf 1135043453861691488) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484269) (lf 8117315068041846112270) (lf 16980484269) (lf 16980484269))) (node (node (lf 113810124972175) (lf 95661806960647) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695672337) (lf 837765194242801710) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564352197) (lf 17181925396) (lf 14564352197) (lf 14564352197)) (node (lf 140754200363224) (lf 140752253059092) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 3959676955) (lf 113258623926350) (lf 3959676955) (lf 3959676955)) (node (lf 4094124077) (lf 963872582355566650) (lf 4094124077) (lf 4094124077)) (node (lf 16913244364) (lf 1022431476971077688) (lf 16913244364) (lf 16913244364)) (node (lf 3293455) (lf 8560036937906308562980) (lf 3293455) (lf 3293455))) (node (node (lf 794649) (lf 1144039658604183652) (lf 794649) (lf 794649)) (node (lf 15369609413) (lf 1135019264605683788) (lf 15369609413) (lf 15369609413)) (node (lf 1071984270166999206) (lf 855760899175251980) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391821) (lf 8191345265104976052286) (lf 3391821) (lf 3391821)))) (node (node (node (lf 335889) (lf 783713205506916382) (lf 335889) (lf 335889)) (node (lf 97318390243469) (lf 783720899605282860) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104501263) (lf 1022418279878557708) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718415) (lf 1153030365788028942) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473613) (lf 102263507386426) (lf 3288473613) (lf 3288473613)) (node (lf 12685090981) (lf 918829987535618094) (lf 12685090981) (lf 12685090981)) (node (lf 103367511432038389123694614) (lf 1022421579353014298) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088513050138345532) (lf 1153024868766679062) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 221197) (lf 117654187327495) (lf 221197) (lf 221197)) (node (lf 35738356146207) (lf 1135019264605519936) (lf 35738356146207) (lf 35738356146207)) (node (lf 52232909873183) (lf 1022424880303865918) (lf 52232909873183) (lf 52232909873183)) (node (lf 3195173) (lf 7674674293757002055728) (lf 3195173) (lf 3195173))) (node (node (lf 15369281699) (lf 774706001621647390) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489772093574) (lf 1035941170838765646) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608659657) (lf 7010510422517748121612) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277145) (lf 8117540284307098763344) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646761) (lf 86867861291015) (lf 1646761) (lf 1646761)) (node (lf 34637904994343) (lf 94565516705836) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297862) (lf 1022407284896333838) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958515) (lf 936833390257324052) (lf 958515) (lf 958515))) (node (node (lf 10403111059) (lf 117656670355520) (lf 10403111059) (lf 10403111059)) (node (lf 66524816023593) (lf 95665028546606) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777753) (lf 1022420480512458788) (lf 1777753) (lf 1777753)) (node (lf 141304358887647) (lf 7010555466210603302938) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2080595983) (lf 136348368306266) (lf 2080595983) (lf 2080595983)) (node (lf 17114325167) (lf 7516930112) (lf 17114325167) (lf 17114325167)) (node (lf 6510338137) (lf 1044959921408114758) (lf 6510338137) (lf 6510338137)) (node (lf 3522863) (lf 7969930285327948841008) (lf 3522863) (lf 3522863))) (node (node (lf 8486285992611741450374) (lf 927828389891932190) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 1035945568885276758) (lf 14027399365) (lf 14027399365)) (node (lf 811051) (lf 8117504218126684389388) (lf 811051) (lf 811051)) (node (lf 3457381) (lf 1153049062854688862) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p32391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c3f7873ea28f03e408651438da2450c5e9d1470a8615142a38bd2a28f451c5f38557180d451e2ac855d1799450e3689143183e45165ea856317e5450e3688bcb22832fec2a58bdc979715342a88bcaa27f2e445bd855916e90c1616383050f0a1e0289ecc43227730742ac8c04a2730f74244482980a2014c17d468f906620a434747dd90561f7239cc8370e7141be35484db20de16c239bc8390e6d44de0d282f6a26b047417b4bf58a8e2fd24c6c989131a0202899c06303ae44c6008872ca25f1424398c0630e621f7a895d12b0e5d44b63ee912b90561f3a894c6d306a9449e02782ac8ec320ac3b049c1937e2704040512581da0202803d00707351fae09c808082af1a9c2ac84b10a3e1fac3fc879310a60c842fd86fc82ab055c0138154a0d319543539068a23b0c8488e8524a2470bec17980ff026a047a890c3a70742131288fc633068e1b7a85bc6d10cc242da88ec7950f4a1fb288dc6d10cb21c223eac8330fa91f2e3fc87caa23303cc04050358d9a051c2989034a22f1e943ca48059042201288ac2b305192126424878b0def1b2437b86870639444e816883aa22319c415782a4a20f182430283810e1940ce366835b0292441c18f86012065443e25885430a39443636681490a921482885c0f3095a442603f82d8a20f0d6c8055105907e1fca838c58d20e1440e352864d0de9440607580caa1ff0f242d850d98fee436287ec5c70ce143ee27982faa1f3105c22450f78e62018a87ac7590f0b20ac3c250f3844617b23c4c7ef0f1143c625884dca1df1ca437a50ed8c8e1bd2408c8110c051c8e391883ca0cf123c33947298a661b2c424884d0e521c8c41d87e520ce17d436f50898d96103c3189088a1d71ca441d86daa1d308f430f50e78832187a872c0c70909438e1df8448a1bb1b2c3fb90dd21b1430e86187d4a1c308dc19650df8da60de4330870ca1bb1f8c37a87290cf220ec36c50db90961f8a86cc6cb0a42147c2fc909c8df71b2437d50d787ae400a86ac6530df51fde3638849109a1ca4391883b0fca4352392c7250fed40563699014a1ab148428f85f50cfa1b62869c0ff02a54346121814f219f0dcc84c50cd8a7e3fea196c6d30659432e3698373065d40361b0900ca17318cc85c86f4a19312d425b80328eef1b4c1bd870c85ab41843bb42d185aa01dc16850c78da60dd438650c5823a0bea861c833109d430620f841d006542fe36486a50c9a1bda2dac58d0b6942f62c8865b07ae170a85dc417211542e63bf86dea16f0de438450b586fe1c22859c5910b2a07fa406c729101a180a858c6031076212c40650af8e4a1faa856c55d0d9242ac36c883b0e521f8c4249024a157157420886530d9219e433e86f509521472854c83f0fc9106620d8419006512a625487e4a14f00bc0a950a58d2e428e04c83a9020600ca850c29305ad427e83b884ea13b1a1437a509b8b26165401950998da60cd284bc6a70ac61bd23e0c8210f8142563389093907a20fc40d5091a00a2062847c62920e619c4846c77710962062845c64120a1422642687230fca2124394883b0a5e1b6433e851ca10f191c842c6c90ded420e15e8672a103163c31b85a4a0ff3aac0b68df6a0fb031c11e8377055141ee11e82a8a0f3047417a477fa0c22122393c7270efd41de4198802a0eb08c41445073845a0adc144480f901e180a838c3c90b6941be40288210fad41b607782d6a0d7180c3f4882110210cb61b9832ca0d31b2c1188367028e40ae81586fca0cf1b2c299851d0cfa1b7213ec5f70c0219cc13e84628deb1b2437a47bd8a3a10b43f1884b0f79419611882b90511418e3f19061909620ea3bdc8210ef5417e06880cf004e01d408f4731902e1cc282ec69702020bd282dc3a107b502ae01f8261015541662708696a0af072c0f443a580aa0e9420b83d8a0ab163c2c983c0a0a7086410b826ea0a31b4c11b861ea09f04e42049048a09b196c825c4170c3d4126029821b010113b62768696a08f0fe423484aaa08b01541fe8080a087098416c50418206054a81fc591207b1b4434b503b84ce1d7a81cc64104dd1d7e01f80aa802320e43af40078022001c000806307961cac3d8c8370f6140de363878b0f261ca4392883b0fd6147c290867d0bea1b8281ac32320671a342915031846e09d41378333011603bc05648278d9e18dc376478f880e02022f9c5f30dc220ec394878b104e0c742ff868e8be717cc2fb868f063a20a4419878ea05f198c244502d90961e2a810d0210b1112a6391884c894b129403c84a8836704740d9502ba0360c82814c1c51735168e2c785a2a04f1d3c415873aa04b1b2432984110dea1a1428e47a38e4e1e8a811c1490649408680287f087730ee4019501f83ce40762c783bf0b55405e369832c8f1b1b2480b87291076404c3c68723109a1be437d86790be21b6a809c31f0cfe404a80dc84d203320fc3c650178d921e2c424831f0d0e1be280ac23d0659404e19085f70db5404620185eca01f1b243f187e50e521c8c41d884d0db217c437a500d8d921be442687230fca103c31a900d0d121472806c6c90caa08b437b8603109a203e41f880ea0171b2c0a48320a0130acc32a836107361bdc803c79b200b212c42450038b2219740fe85c2a003152c20683c908c1179e03a807b05b117962f2807f0bcd) (ReplayFast.packedGroup 6 0x3228eac723105d474e11485e8a3a31a6c2e486b2a39f08a42f651cd908a1b828e5c5270a39472626d91c78faa1f9a8e2c7830e59470e8dc8520a383181c34b51bf812203428dec72d0f060b1a8ddc1e705c146e683186e0a1c718e487151b78c7a1baa8dac091220146ce04880caa36314a42078816a35f198438351958a5246528d6c535235718c436c51a98c720efc2d151a7a0c61b72800c48d2001468e11891a2a34b1a64318852f2332418c36c51a386861b848d0d1130641467e31e86eca33b18f429e86eaa337139c28c5199896214bc8cac40f0a39463e0c38e2ca30b089c2f45159882214728a9c72d0f060b228a7c62b0dc1451e28086b0a27308c41925123844e17b288fc65f0e0d1f1e3e3911d8faa136a887c0eb019d12063098480a1ff0e841ee471d8e3a1c8285cc6c722a542d6366911c84fb195c13e47bd8d961ef2818c6d3206117ce36385f2a11f013c8ca5073804244e2837c58d20dd418636390b8a06b103c81a505f9052448a0abc6cd02ad410e15b908ea0271b1c80950098d924022820c6a921fd40962ae9024a0471b3481150018c9e400241fc58d231d20e636890b4906f05c48c243358da60cd2419c16f21d520c60249146905716348ac482180a6453a40fc6c920c1205e365910e902b1b1c88f48138c9641ca408c05120bd1fee04590408ff303bc82143218d9a0c822cdc58b0b3516c62c685b083af00ec0eb41d9807607620eac03b03a90ec601e83b0875f00f41d743b3807a0eca051c0370145043e024810e821b0124086411180920442085c0490215041e01c8106816f011c05b40bb808e02ea05cc047017102f602380bc83df012c0f741f1809607c20f6c04b03d90ed601e83b483e7012c0f943cd809a0f321e7c04d079d0f2e02683ca87a301341e846f98d921be22d9c58d0b651dbe41f876e8f7f20fc3df47b7907e1fea3d5c8170f551da640b87688e7b205c39e47b5902e1eda00bc82b002d1d3e415874e8f4b20ac3da47758f4a1dd23ecc7f90fb11f0e3fc87c29017208440847fd9042207a3f7c83310611ebe41987fc8f331e643d747e18f32202a3e9c7990fc11eee3cc87d28f531e643dd47978fde1e5a3c1c7ef0f051dae3f7876a8ec71fbc3b1471f90721c7a3b2c8390f511c7641b871c8e6b20dc3b24603902a180a399c8130c05018e39a80628e5b1ccc031472b8e5a018a390c72b00c5005e39080168e3f1c7c00b502b86ce19543648147046240aa3cac7950f4a215437e47e58ac20da40a4831f0d1a1b2419086010d0e17ec37e884d107e1f9429250d58d92435218ec6cd06390c963668324863f1b3418f43238d9a0c8a36cc6c70db11b8636386e08dbf1b1c36f46fd8d921bf2290c6cb0a41149636585248a3b1b2c28e451f8d96147a291c6cb0a4516762c5859c8b3f162c2cf5101809e4402055c0ef0155416e02a905aa0fb198c83e50978ca6425a82bc21720ad465e045903a83ff014c0ff43dd80aa0f721f0c05507c10f6e02a83da87b301541ec43df80aa0f7a385c6d10e151c2636887088e0f1b44383470d8da21c320f4c04103d11bbe36786ee815f00fc05740ad807e02b20e8c59503a10eae2c983aa819b013c06640d1809e03422e1c5910b85047e028811e819f013c06740c9809e0322065c04f019502c601f80b08b4b163c2d245a98b1e16a22e0c5910b8116fe2c885be8b7b16442de43c180860f02197c6d3065d0cc6369833086671b4c19945a78b1e169a2d5c58f0b551bc636786f08ddb1b3c37646eb8d9e1baa859c0532165415602190548e3b1c7400b51958192024c55bc0950c3d298e55b8a6315b20adc5414a6385720af45314ab797462c4c1598ab6a3270f742c99191874e1a5a25dc697020a44da25cc4b9097600ca7d8cfad0b0e3ec289bc6190c2e026c84d4fa9a26e0bca7cdcf9b07323dba7a7cfa90b5e3d3a8c7c64d0b6545f61b990c489f7015427d4f5587323e92188ce5b05023d52187c311061d045608a917ca31b3a741cc918b9e12057c6f34e9d9d3a057478751898a1a1b0a587c6550c9a2c3a89cc02b083e44e28c3c4b309913aa66fa816d1d5146160ae816d1ba9460e09b81350d8546062608696a2ff105c242517d8a2613ea8bdc829005a03fc0ff82fa861f0c3c0404e099c1205c40ba8dc69c133aec0b68e08a2f300840118152a2ef45dc50781b9171d45de0db81c5147d45d628a86be8f171b1c3c5510584620d9c8ba483da20a20f28bac65510931b1c42451738d3a18ac36dc6c70db545c68758e7c8ee320843b8516f879235ea8b6c04105cd1b7636386dca2d7095430f50618962156428f48498db6418442447c990421f228b4c5590de943ae0ae816d1ba11e2e875878aa2cf211c3d1839a89c7138c34b51658082458e18682e4a2c3080c691433585220a5c19a515f80da01c4167484b8086132426584ff0a4e16223f1c7e310961fc42c44803900620cc3e3515d8a1a13d23ffc8210ffd42e629585472171456e36886d3052e0e128acc64d0b611cbe415872f00c5455e24f912ba256018a8aac9e906ce27d2898c063226207528a9c69d0c56162c17282e303a60cdc2ce86db22a31ff44198840a29f0a4c0ff514d89ce13ac0d8514b8fb61d2e41b874aa28720143f44d7d8da235f2856c52b21591d1641c87449afb15c48a18d7ca293)) (q (ReplayFast.packedGroup 6 0x4d4e29591faa083163482053518a564d3e36c906322b14d3632f856f0eed0d1e1a390932661475636c91d50d614d2e1ba9098a69316c435883c309fe13d22e6c20f0b994d1e32f870ca68b210c3fe866ea2d31a9c8b453438ba21ac29a0c63d267f14f4378533d89664a02826c59120994cee88b885521094ce62e3864526611ede3db86b0a66f1acc99ac7ef10394cce15e824ea66318a415e8670a65f20343b6532d8a564564995d0af108a1b7a994d0630a3d4c9e3e18822a64b0e0438653238c8e189c24a866ea6430d74117831ca4571adc8d452078b8a0abc33851db8b8a46a256fd2ed240e0cca55fc625157e45cc34e83490db214cc5664ad18fde167435981d323b52afe5688abf06920d0c55d4abf95a2189436f86db0a6614ec33c86250c8e2b7c55f8afd159a46a41ae922b0b8a421415e9309a6222142568d3090c4a2b4419b931d0dbd2b469848ad1263b14cc57d522b877e18e49158a5c95a3189436f86d906920d2c33c8a550c4a191c11b901706ae421442887fd263a171433882af15a24c7e0f3863b04dd4c7698e81e715a14c769748ad0a613189498485390dbe1b641a4869915ad4a8e951884ea63717442ce87b70d654c6625985188b3717442cd47b78f6e20ba8fbd1f7106920963ba8824a62f18e422484510b4603c42f185e101014c5613b827303b608e401953138a720d0c36f53118ffa19c2987c71724854c3618682f4a61314e4984530b8da64c12984c6250dbe0cdc92d5307892a14d42c453058b1e1a5a80fc641203d4c0e1df84caa46718ec9195301a12219ba814d02918614bfe1c0811ea5fb129425680ed09114bee14381eca4f70f741ec83a524f54be60808696a5ef0224074875f015a032c06492c9882e198c96452f58f521d02979c65d05494bc607c810688a71814309844c8897114c305844aa5df111c21b861ea5db090419952eb8b5e07ba974c63b0b491cd63a58735021607b40bd827901914b1620384ac8eab102496244878f521d52240c481090d4b9e32c870c85871cb43c182c2a5cb161c7fa52e390720b5a2e6c04b007607242e681ef0e6a1d7439085d303ad4b862f692df80f6146296ec4bd0d2d4b6e1c0870aa5b303cc25652d780ea146296ac43f09594b4e07884aaa5a34af4256526f80f649ba967c83905a14b361fe83dea2ff197c8bf52cb8c0a184c22752c98c8248f2572cae50a86152c5734ae595e6151457251338cda3ffa2e6c03b0b9a171c89952c780fe01dc25552c58d7a17b2954c62525514b0e1f5872ea58319740fe85bea57f18fc37852bd8866110430f52bb8452102435e85ee825b04b407c84d7021d4ae63578302a56f12fc34b45a18b4217ba95ac08b01594ace04b8152a5634a5439d41f38ed607ca065c08901d2032a37bd005205a1bda3cec79d0f36406480286f6a55f1b34957880b0f22214437b52af8d061a2c956d0852557406c18e52a9a12a1b62953d0c124f54a9611081e88e9f0614092929701f61cec3a7810c995700e401e8caa85930e5c16452a38fde1aca907c559241d4a8635185010a86136a94fd0c909914a7612d875ea53715342ac8c14a5331a1c18e5297810e02e294ac74f02154a4e10281f2a5230fc46c5528f839207c2946c15502094a2e075829722b6423a944d22901794a1e118828ca1ff0fdc87f52858fde213a941c1c903a9302e12f81e897eb302c5fa8bfca5031b4c34b4331846e0cc293fc77f0dbd49f632d81fb0b8549ee32d861ea4f3022c0a952778122054a93ac48d15c549ce34c86dca4e30dd4928925294df0cec1a28a6ea4df01d416b526d86e249ae11e9098885f103c2174507a1ee141a934c655160d47068e086eca4cf1a7c37c517b85ea0bec10d917a8a0f1f7c28352658c7e0d4437652638d4e1be2930c1fd05f549661b19258a4bf03fc08f517ba2f607fc0148152a4bb1a142fc851ca4b70c34171525990a6211437d86f90be2495e33c86d896632cdc2468b30a4ab15cc32f925386ea1c22928c6152131493e31f86eca49b0c348c452478fda42bc88b8853248d492e32d83d70b79492620485eea48f0da437d86f90bf61a1c192524586d6195437d48398cc220e2921c30d0d85490618682e0a47f08cc154523d8466187a918c63124612ad6315863315690c1e1088306a477087c16b50c3a18643c2900c65b240148e63188bbaa46f18cc36c5235828e055a8dcc631237148ce0f385a4a46318cc547522f87e61272916c5c50b7d48ae0f385aaa4531cbc39d52278d3246b2912c61d04e5488e20b8572a4431984384521f80f20f02852c701214a414290ec32702a9486e134861ea433079c90bc63b0b55485619c9213845e0c82908c6630c3d1276895849ca41f1a7c34c91faa41b18ac34e86d881a3024c068520b846e405a904c241240f090c8645205811a1d7a901c5310a4148061eb847ea3ff17748d451fd8cb21c1a1a3c633068e1b6a8fdd00f0a3a17d42fc86d90efe1bd28fcd0050a3a17e437a51f78ffe166a8fac5c5078616f28f9d0af0a3d47c627f86b0a3df1dfc36d51ed81da0aa28f5c3a107b147a636d9113063d479e32c83fb081216f28f2c6590b8616f410e85eea3c70eb425984c4a3c342a428e4799875e1e6403151df8c6e1baa1dec639077a168a8eec23d0559476e17e82e0a3b318dc2d151d78122) (ReplayFast.packedGroup 6 0x16bc1e653f98336475a9fbc26305a14fd609b925ea7e703a43af53f1896613f29f7c46708e6187a9f6c40509590ebe1f2839d07960ebc9f5c7650f654ede240841708fe4b2c33193b6a7d31a6436d53e786ba08bc37b53e58ad2447a9f1c353257d0a6e148829b0c3d4f860cc925ea7bf092c05145a1880616829eec76b03e14f6e2778101023d4f6610181c903b14f5e23c91b2a7ab12cc28684c8a7a71ed487b800507951d660718758a7a3024c14880cc8f1f03cc3c753cf810e02da419c8331b6e05846de53cd84de09d407780aca7971aec17142c986a6496c1644d3989ae334a694d3cb1a520e6469c53cb872a0e5c69353c9861a1b129e3c09121351d3e06b874ea78b33a42c38ce4a787035c64653c187c64b5489853bf8d2a0eb426453bd824603e408553bb8b1e16445cb8b951727172c5c9528d8ffa1fa2898d1311ae20fb46c55161a51a458468753b981d24ede04480c885930b241a982e2a67f18fc1a9933ea76706640aa4303a1ee1e1c18142c98b1e16442f282c8a73f10fc056528d841e082467c513187e60fbc6b45053839244c266eccdd02de058464e4cdd994e057466e4d5781ba039463342c986a60b9c31f83530de21a5416489c31aa34dfc96a84050991328601c803d19510b261a982c904be270a630c0eb052e0b5a4e1c9c318c205b465349c382de355a164c22100820b2431f83530dda183c34a8619048e09cc4e1805305d60bbc829901701121c6484d870d020a06740aa49c39a2616446a88ca100964a346538cad1976328c2d783e7072e19b44e18c31037e4e7a946c04b01ca164401c8129132e0fcc0b78d291a9e19b42d79153038a30c2829c60f0b2216540ff82eb247d365601080650159354e307861708fe4ecc65b42c98c7e0d4c3788d53059135666c585871b25354e02a86190b22164c1fc83dd25aa09d41398041044203cc9ba8d950101328668a816f1941262e04480cc85931a542c8859305920f6c1fd83f709910b2631f83530dda18642c785950592414c175901713161c6448e81551ab2302c173498b8c7e18641a990530b2a164417581ff0dda183c91f84790e1a1c62164c45500aa18fc1a986ed0592354c4c54d599066329c6abc17318a1262e38c898b1aa2355c4cb8cba9aaf08946ab8ca702e605846288d591939355e1f980e5007204a40b6816f02ba318468a8cdd01de082495a872f08461f3c24d4d539aa2354c2c0938d196e05bc6ab4d59807e03bc04582d7213603fc1bf82fa8593115431f83530dda18641238273251a4e346ac82c91aa74ed46a8858702de354a6accd5107e60fc46c942c99316344c1648d509a27344c69982051a45344e10982091a250b2607282c9007204a439787cf093e265c336816f1a51265e0b78d589317012c4c58d22859303946588cbb19460b24098898b0cda1e044cb872ea71b0fec9c642c981ca329c65d8ca30cda0b226a8cd5102de32ba946c03f00aa183c30b8695090a0224946909aa76b32c42c38caea51b1c64863870d05da0e0494653b38b2232ec6578ca3194219b465684590b5e2faa9d8c15d19e14ebe0ae8ce0a75b057467253ab995a135c64d53a9850232529d3cd85274b19b4698451b8a36333a8a5c10d229614125cec5c717394e862c793a1274717242e58c28a743163c2c88c270ba230c23d5c7ab0ea14e7e0719152a73b01340248ccaa73714f42564d95826a1a542c8859309f213dc23483da9a93369c6ca86af1a9102fe05f8484a73306e40e28a0aa72f163c2c885e4a72b1c0c38c5393993a05b462a53918a864e3e258851ea71b16442c984e707b94e2e6ca85871b1d4e2621c83ff07814e1e2e38da6a70b067c0aa53838ade15b49c0c40525ae12aa9bfc3ff01e210ec256537d909a406418f537ba6f631ae635816d19654dee0b8817518a1266e6a383991a65264e6cd817518e1262e2c785911316264c2e3899aa5ab03c496a47598e5e1d628e2d1c505814de60b68cbaa6ef0874179537582720204112822104e14dce0ff82f6a6e3158c50e536f8ace2f3259dc60f0c2e1a542c88051009e01544ca84fd0912258459d8940a28b1bcc5e99144a6db35241cc8d34a6d7163c2c885e8a6d3068c1565367836e27da9b2c14116814ae66cd81711975464603e807b0bd131ce639816d197945be20885209cd3051c60d4b3b8ac645ba4ecc0f30955247632f856f0e19235e323869f21091cc62ac8547167913c659d854d1681002602480091c59016e398850480b3181430682a88013013472f8c99192e13c40258e43009a397c64c8c9700b6002409a81372322394473485bb0d5e39c2004c05b00b200240258e43009a397c0288c9905de464c72885bb1ce21abc28c8e6880b70164004804b1c86013472f805119320bc472d919303fa446c46b89d906c2247202cc0090096390c0268e5f1932325c27893648013013472f83fd1ce20fec734804b1c86002402c805b1c3e041c3a4878905de4ae4728536580a20bbc36085bb232513c627886968eb31d640e3519180fa46441ee536381de1d7a2e0c219044e1702950c4b125414d861209016a6bf16ac11185a295bb12542488adc8b371a6c2cd535d8a1a1afa9adc59126a54d662648443098d4d5e1a786eca6a712cc34b51b98d4e12c49a95199a33214bc8dc5355a3de1bd29a8c4b126a1))) (q (q (ReplayFast.packedGroup 6 0x4740d5552f8c9e2032a96c357296554ae29195298c020c82a93c08b02b1549617582a8aa47198c23f5521a8760562a8fc48f0cdd48b61178339242a0af43c8877102ea531a409c64b0ef61ff4409922d266154763bd87fd051219c4916c1eb24594dde0f39376aa371e44816877b0f360a241cd951983d60bf417955178cb216faa8ac6cd0fce1fb434791170bfe0c92a52c2352949544e20890b4aa23010401f826caa1f19841bf870c884b1094339550d831a3912a85d43b02b55426345880aaa0f028431a8250aa0b195c7b8828d08ba3dd2a81cea302da37baa80c237069a0ccaa7fc34d241553f62088524a0cf192483354fb831a3892a7cc5cb0ce1279e1a289e6a9ef197c8634c4d8ba23132935c375213218548634445886a111430f4f0d86f249aa6f4cf0d02be37a298dc623263553d62078522a9e7501405654f1a79a022c13a54ef86a24382a76c0ef016153ae30286130891511ea23833295732ae4a6ec17129b953a63258670877318e42d183b90b49539e1b89014a14f00ac85354e586ee4052754c0630f76126a6dfcea902e205d46df54dd82c639ea55cce9902ba3c0a532d4dd14ca2ae2a71c21b03fd41ae8358522a9c303c4a2152f383fa4bcaa6fc22705b1537615e82b31629536e04c808b089d5366a1d8152a9af09cca0c923ea9ab014402781b0a9a703cc16c4a6585722992a68c2a522020ab2a67d497213153360fb82a2a9974d7c2f685a2a993405c30a870ca98f18a412854c58896113c0218418a023169480885aaa6ef16942d584032022473c9bb54c38bea148a3ecc7d909bd0ee60ef83b88b6b20142da50e58cc64392a60d4bf029e053484d917d03ee12e494054bf847a0ddc84c54bd881e180c40591170fd240d28f0d169096215648f0884ca977022c05754b9a66252de4068818a953076ca5454b5826a047aa59c1fd25820bcc2e282fd0d6552c62e28670a95f0ae498454ad8ba24ac2a55c1d30b3952a611d81f703a11676315869d0b3918be31782b302be0942958c64b2561529e0fd81d0a94b076c0e854a38ac214cc0a090d8a5db525c97652a3a546235aa50c2290bdd4c26323862311ae1744984549fa4a61854a4651118cba4b040fe85c52221522e41d85fb291552762b081490df61be42fd85f90d0a42d2a4dd003258252661fe83d8a1fb0ae487e46518ca2171c9585497805200b40a951c3881e14bc8e154958d921954118836710161e443f483250d1a148a997c2b7045a4cbc1285337a66e19c2a35c029046a4f328f7d1ef21094cee19d933aa5a303c496854638b221a5a953c591254d514611394628f330f943cc53d3809a4f4a996c5452659464e02a91928f7b103c3de52b18c4a51420c8c19125614f9e19c93e6a88342cc34b412d87d204b2398c69f288113c639884f08eab08a43aa52e188124b82821c64b208550c61fa946aa7bf036ca1840df81be4f7aa00c0db28014fee1f793faa5d7082497551d18d424742a3fc0ef28fd51261a794489faf106c7eb45a184461682941c2032505166e311859aa7af06749eb5493861a0bca820c64f2081302e10f8c0aa46318949184ab58c4a2ad241fc6a5107d20c6091883090571a944154821843220823fcc2250ff14fce04493f2a7a303ac9e84009808e00224c5c0e9131552461c0891ca3d70fdc8f5505b87ee416a82bc04120ad523e33180c7055952361ba9016a91740b418e5489828e1482a43c3530dd952162ae8520a6770d740a3933b0641520e25486fca55b17c42fb92aca90315b497350fba00607f487d47eb844a1faaa3fc21f04be0b62a3ec2270bdd51ee07880b0a8f3101c8e751b3832a46caa3bc07f00f20b5aa3ac5a303d1075e10485990392075aa39c0eb019a4f4455b42a1847e0a8455b547181da11c4a37c19d236551b63318482a8d704cc3578508a8d303bca21546781d6475aa32c6150c3a1222a31d2d9203a17baa30c0f1087e4ad2a2fd1e50bc94f3e0bf93cea8bb03b4066478f844e1e3aa2dc099012e187aa15c0f12855129e23880ed094d516633083830e11515e075908ea8ab10342155453a12619caa28c2b90ce14ffe1fc83daa5634ffc07d92b0a5af1ce43a580b9001a042a155c07925ad0a8e15586150545513e325828c8d031a0c3408602a89b1774960544b943a15b45e65449a02e511e30686f0a87f50fc224544590861ffc2cf544381161d7aa20c69926a93f5e05382390135399e7338fe108b63f5aa1fc6410ebe112a837c3c90b9241ba0f9c1f30f7150f61ec940907b950ee0818696a873179480ec639203950de1f790f6a86b07240f6543387f60202a18c087280150be9d19028a85b3bf40ae8e94a85710ec0565429a4524a5a9cfc3ef0e5d09de078939e84db09b43068276a84f133c087529f804e008c00d802d253d1eae24383ce825b0e7409687ab07654fae9f583b2a84b0ff41ee542388121462a10c4430159507e2b49346a83b021406a80b8a8370fec1ec5419811203a40565417873a13641e54895912a224c0405415880a1462961c04d2585504e00d80230101504600c80210101500e0cc9402a81f01d403c931887470e8c1e04799809a0e743cc540d845217aaa05c1890221502632d85bea80f040c0ac5405811a023c30f540389d24fd2a00c45b01714ffe0c89296a7fb4be408f53fb873a) (ReplayFast.packedGroup 6 0x47bc34391e8ad1f2d241ae8b8c9497171c525568d8c8e1bea94bc71b216d0b56118833d057245cc16a828ca453171c82045d38572192c36386230b160cf41ac823122e6210c41d88470ef61ff4405902d0f4641d494395832b1a54dc1cd820901b6115c2e99297025e48a2b45c62b269d5a261c0911aaa6b54d43f45687867a54dc88993e8ab77418cadd5685823a5842a96d52d0df15a0e1fe82230bdd520e32c9324a3ab1a8431285cb23a91e1e87b87870601207e2ac9483103d59ce2089672ad0319243258af0acff424c8b94c4b8b96171c6255021abf21254810567d8cbe11fab3dc47f2cf30fec1ee56778c8e4c04876550ba8b6542ab3ace6f030a3bd23dec5310f7959ce32991e08f7b18d405087bcace315bc88f566f8a9a59b635390ec907b12443128589107a1b62b35c3812ba159a634f86f4accf14ac9065665823a15acb31c0c706fa06c25a2c1d321012c8e5a281c516454b2e96596618986114ab2fc67d0db100b6014802d02b1597623f8483018e15d2829c20320a5596e04280b6acb30984a34565781d60b5a8fbd1d10b9247dab2ac351257d10be2078635014210b41f6842e9f470e447d1565381de0b62b28c21905591276109849cac9f02bca5d82430665484611e9210aa8f551c337564d8962155c8ac552faa5e20ea217c531085d592e1df84ccac931ff43c847e586d21f92af8c58f2be154be365952eac8f1b3c34b5573868a55caa67c241299d52be1b094aea373151c8dc523d8d9e48f2abac6192ae9429636990a4a64f4c9cb21564580ee17bab21c40f0a5210b2b20d5b501d606c22ffc7e70fda1a3c88b85ff064558fe31b9580ac7b1744b1a563b818e40bab1cc623266b17449a193352c6958de3f98588ac6b1924248866eac6719143375631875a17148ec562f973217445d2562da03258ae118831ca0cf189c83356298b761202b13c3a1078158962488672ac4712543138672a63f191c337514b8c4e2a4a093c12722951ea63d483cca40f48cc903931eac43184c228546b83b651aab0fc6cd045e18a440553438d364d0a5d6c491092a2eb2b02c6cf2c09521e31f9486ac3b198c91f549d8a0216223f2c7e520365272b0dd11710aa1e4c85784b10ab21bf4b0cc5f90a49585e2a39194ac2b172c8205515aa2a148ab09c14729eb14c4a7a561187ae13f2b07d0bf20515836753816102e63a1c95a8dcaac1708cc15356098cba16fab03c22d056e541aa55d2ad23dd09be15794ab04dd5816331923cac07051c51656018b9628e2afec6052bf949de0ce9276abff189436c55fda59611441ff84aaabf7191c3298be0abc7014402781a8a3eb103433791f508c116d62da87d6864b1e5419247b78462578a2cdc5d10f6e166a9abc34f202e18349ab55f98d3e43b2afbc81f095312a48b455f58c8e45a2af9d45b02b1542619f822f0c525422af8c5910bca369aaf7d05705ed57b61b388d6abd70dac84255e982ba3ae2af3c4a90a3d5796063866321ca18741545519aa965464aa255e38cae1034406555f8822557aaf0c7090e16197c2b9511da23a213aaefc61504e557762ac8a26a343468436e4c278ba2309a0f2c1e505c9576e38d911aabb3188c40555d786ba1e32aeac2c92079574e9f3876c9c0b38143738e06aba31c6c38555cfa00a1db2ae6c36126e1391676c81851c89572e05794bb0486433aae3c3452b8d572638c86eeab8f0d2455841e583ca077c0ff41b386fa06caae2c0c70545570e2b28bf2ab835674adfcaad05662c1aadec34906762d2a841c62921054dc632a9084a6df4dbc2b29370a6df4dbc51355bb86921b72804c345201156e61b08ac0ab6356c4adc85670ac22f52adccc1f0abe2f9aadbc6470e6156d60d881ad01220332ad9c18d1ca956c65208a2d0aba2872ad7cd4b073234daad6c35d06b22c32a97c58d082254ba874c6d10cc243a2ad5cebf02da3832ad4c3810e11569e194861eab4b436c28f55a3a89628742b48a26a89705ec2b7944aab43105c226559f8b0a3dfaacec2bd0572297aacdc1a90e0606aaaccc383123955fe1a7957eab2f516ca90559586ea0d449055593aa0e1dd43f655918c465632ac7c6590b7948f631f82c92479563615c94e8ab1727c4a488aecaaf71984abd55898ffa1fd2ac3c6370b5556161c1856f25cd560e15c9582aaf715b4abd55838c9619caac0c043008216aaabfc379202955f6330957b87061c32abcc381023a15b40d855778b1a193c208880a9e170e64785557586e6433c0a78829029a426aab9c22d0566541aab8d405015d37d60508def064e37d2ab7d06324195426a848322aadb17fc345831caad717149e45569821207ac17d5567a0ae0b92ab2c6390899558e1f9872eaac3198c242555f8cae202aaa0d297025e5502aaec22f057a48540af94c6aab71714960555980a601542e155578c3a09c23b4c1ed0ed21d42aaac2b90c9654dc0bf9286a9f31914a7c555393ca0acc4f85551954a0acc57f554f83960bdaaa6c1cb03fd552e32285cb0d4216ca59ad233166955261ba94feaa8f17e421655458b961a84359534b846e4d2aa64c3752991550e11b948caa830fcc91447d98d521634208855707921f64399553f83ee524aa9ec1472a6d54ee1be9260aa730df483c553786b208c41905535900a4102a99c33b045e541c1c89214aa63)) (q (ReplayFast.packedGroup 6 0x3104323862504de2d241d4884310761ff4802902d0e6648cc5c685c5067a0d74ac68671210a42fc37b8b09055e1a1c619822b25e60c7c1be813f14791cce3128c41075220ec80288430ffa191c1378b4918561a741a19105161208cc5c6835d217e47a43998c32875309bc5a483432d7d0c661d48c3f06321e4c1378b49171a1c6c19e8773155e08bc18e835906ba5b045844773875230fc4228c390c4a09bc5a4833d2d7d0ea618c8c3910a6208c3c9826f16920ea46208647171a0d7419d90bf063a0c7cb158c33045617dc09f8b090e6744441be8a3c87532e3418c879304de2d241d48aaf045e0ce47348322875330e4403826f169218fcaea873306ae0d6c1ac94c1147a2c245f1957b0cc248f460183a9293630cc9bb90410b8e30aa399c3190f2609bc5a487330bee0cec18e473386a60c6461c88230f2609bc5a4831b2c560c74584822b0bf60dfc9039111185630cc2f285c71f4d0c6e137833b16910c661378b4906320cec5c6431984de2d2418d83190e661a2c61c86cd0ee631045c694c117c61924b5a8c1a8ee70c6c137968e8e671dcc61c431b8cfe30e442296c318825b1461f831b0e661dce31486230c4e2abcb5e8c2a863709bc5a489a5134208c4117831b16122abc330837f2baa0d4c91e94a921463c42399d6c31882211461c867f2d8a30fc5c6826f16921a2c41187a10efa1e4c36689a3133e0c0c58486610ee62abc91e840b18361ccc8058649206228f23b9cc39171a09bc5a487730f265572181c64b05725634ac1839b250e0a241f9820901b604bc18156c58c4a1b6ab61c6871872214c84356c190723102b5fd1730dbe30ac29d96bda03e2ef2b5cc3410c6608bc3c988450a66051c370867f06455ad62088732a53342bc42987ed222e0d7494c56198c764ddaad1c58f047e432481e54c184de2d241ad91cda92228f26fbc22303d11676120909884df09bc2ce926c84df5ae41b9826e9bd75014055426f9bd609bc1a78c3e84df2c24a60826f155e2e3415991cd0daa1c547bc91cd0b3a3c8c137909902be090c9b18df6a9835ae42ce89a513420dec84c861924124a026fac1630a4937aeb5c90cb0b3b167460d4de39dbe061472a459d971a5304620859d06f65ada2cec59d187e378c29394489bc7167461f8de32892167429e8c3e9bc709bc5578b8d0b3a30fca608c4118720af41a291cd177a52ec6fa80a11bd6378c3738815a16e0b422cecb8d2982310409e826f155e1b5429995d10a82205441d90db0a3e167429084b10822568aa60c9a5134253042b08559147a300c0a6814f21364cf26fad1cd04de2abc5de94bb1be9530637994c10a6614c4b0c8c3ea9834734a60884d21521bcc09e90d90a4230fc2079619977a1c648ce54c1a1aa1bec37c910317c619543538c331612435c6015297a00a436c25885592c3245a28e6d1cd16122e3494b8c4106c628f460d96b504de2abc4d289a129820d3c6018c3f0d4e12c42ac853323f220ec40a5297a39a2c24abf9296a0e3193c83856b5ad6a47365c6836118820d5c8e68541299257428e6cb8d04de2abc1af8a3d068a2684aba8361188240f42578c1b29222f8c20886cb045a5af41a78c3f0c6614cc28e87e9215e4734aaf56bd93422e341af8a3d2aea0d84620903d06ae26949049016a39b19ec8e651fb8962156435391faa90b1044a4256b9947a06dc5c6459d8a6605042ce85210a3e10442588be3283e300ab5bc1b71479522eb269031a9222f8a3ffd005210d16762a0855f268e2f8a137c34d0b3a2ef480f8c2b2682522c60d8c3f0b3a2ef43208c392a0204f41a682370da61a749068843107640c43ff90db0a4617e42088be3209a30cc2e3826f2551522e60d8533187d16762ce8c1aa06320ec8028c3929fe0d5c34290872d6d1676a80813d081e1674303863f0c7630fc615852f241a20ec86d8523095e4a022cec4231872540409e834d046e1b4cb5c9031187e53c40e981e718564834421883b0ffe436c2ce94f50b8e12c4a455031869a108ca8094ff134a268416494872062076c8528718ad77022c01956b98a4e14bc3788c3ead6f552462056b5a9ce2c22a55c65506c21bf2a45cc3326b6300a89cc5270a42103c29e8bbc8f2b1a3434283670f2a44e2956c68d0d0a19f419e835d255a52aca4586daad6706b404881b0ad63010417240bf894602fa8a0cbd322815a0e0ef90570b865a0c2df56afa64a183c81e54c9869e5322837c4db21e20f34243810aa073193c8374761846e0d3481c41d58ba217245cd400b84160b043c087610e5e002c0ea56ada12658d29a1c68d0a3d444e88991728f6f162c3db881926855aae3468524a28f1a8c8a353438c924d0ab54c3fd07b51ede36687b6a6931a849a442d58c96174c02382d4ad4f30dc0e28b9e97bb154c5ee56a58ba2192c15b92a8ad4717141e1958ead43196c1eb9611032a12228f7c33d06ba47baaf5c6470d3e210c420883b0ffa1fbc80286710d660e3446b551f8caa57aa9a1c5d12a3d47e686d91f8a1eb43d418052858d3e57e49429342ad3f14e40a3854721b15a763bf86faad370d94190569986ce1bea93ec3d72c22480493e811b21814a6637d86f90bf64a62b4bc61d08ea0ab2ab4d56909bd55beab7851ead2b15242ad8c02ad2708dc1a6832cad2304240f585b58b6a137a8f4c343027e) (q (ReplayFast.packedGroup 6 0x7d62c7859103ea17946a986c3081217a49d3c22305c937de10e90b29aa7354c2c781f50b2a1c5c16486e71bee0b82999c58f0b2242e603c93329aa7163c2c881f50bca1adc691c695098d2e7e2c885932d512e662c785911732171c5cf4c2395b60adc5424ba98a862e125d3c5431845266e3368d3483eb0b9417181f50fb3163c2ca825d043e07a20fac99b0d82522ca2a858f0b2a07d40f482c926da163c5cc8ba71752174485c41f58d8201042c7807f00d2085c0f082f30fb20e149b681f517322e9c9f985d118d74de463847d985ee0424179860f0b1e16447d4811d06fa045c0d0936d213641cc5cc8b9f15b62de45c28b7116565a0431182310d9612c43ec499ba916163c2ca8c6b0e260b2437381e920ae087c17982f71aa62c241be81a113362ae45329480933734cc4cd8d2315b5354e1c281f527e64dea635d48b0082163c2ca86c50e2e0b2437381e920ae087c17982f70a1a31ac0d2857498d701fc34a82f305ee132c3488591232601a4a2a8c6b1612045c0d0913726fe354c0b893a71b3531ae17b82f3070a4fd40fa93f318d605c464e815f18a152a617882a8a91751542c7859505c60d341a781e920ae087c1798371064e1c5c2c786c126da2e645d38ba915b62a1434d96a5056e5372a40d62f174d51565d281c5187950ce20084c6a78f318c0af8ce0a75303fc9e353778b1e16442f2821d26731b0c99bc4090bd14cce03b85e883eb183c30c81f5054d348e9d48d22a623101425552ab8b1e4cf2951c4070ef94a1e0b181751bb5484e0b881751b9544962029124a41f2b3415b8a78a40f3fa42c08ffaa4073fcc2c38fe8a39b47347c851e9a35655d499e51d59f0a3d0c1258e02a39b0e447e051ab807e1b4c8d58c7326a546ae8d590792af61c5a8d5d07922fb0d3ca73507986e645f483c821b21664cf28cac5850b063f8a89cc2b3057a234288ac4b1241d3996732845f1fa9444634c91d49fb73fb47ed845b1cdd43ee32f8417091142c6295963721521c8c8ca867d168905967018f2f02ca3ad2838c6532cd140ce32c955887270fec202847e871343943b9963a870f1a6431286470d3e40cc1c9838707124cda1c9d0330d321894323869f11ae4a8c4288393262140ce31286992bd64fa2818d0310a9a156460c50319802151c5fc4c41845a445261fc05100aa13f261cc94d129600ca619c349164930ae1aa82e29837143438d4c0380aa50ca1d0c41708760e84241430584220c125f1c33f24252e860ee81c517412ef60fe926d24c243ec179813527c12e3620792028f531ea40314b4983b65a0a399c6550e652d1629791aa8f1b0d0c3c64b0985e6065c17b4aaf8d4e4dc251ec805063126960bf8e58934712c4a7e4823882e5582407d0bf101b427c41f477387f20f7237ec2af05450c66354907083bb077460d426f8d4a1bf20eec773101e09bc5a4814703ba208c61f8319215e44e4ae44773971a09bc5a4833b03ba31041ae8147063242bc4078823187e4d045de96130d1a0c7c88b88550ee6300c259855d17c6158451e85411019203e3b98c03101e30cc2c88823187e267e2599646901f09bc5a48b8d03ba31044118c3f0c9a1a941a98aaf045e4cea406d685217e30ca3e1c41f018612223b9c1dd18820c64857826f16922e34393c35d0ab21a9c258833b028e1494b0d952883bb208c61f826f16920c6485781dd0c7a2ef4393831b18051c9e0ee86070c0712cc81e431b8962584a0eec319215e09bc5a48b4517c610440ee8b09063628f4abd872718050c6e3018aaf104630fc5a28be308220b24367935310190c0e2af852083bb30e45a28be30c9210445c68603155e09bc5a486cd06321f0c11882b903ba2ef43139067091e14c440d9455101e0eb42c5877283bb2e341378b4906b208c461c8b4517c6192420886cd1346267c18d81dd1856162c311900b101e1e7c3bc881b060507763018aaf104630fc4d289a1268214f480e83bf04ce0774228500b8b1657625a2cb8d036e4732406cc0309620c64857826f16920524b4a85248c07180c5c647278962155c0a385248c07180c2fa85f908222f8ca60826f16920ce41178823187e30e4a488727147a30cc80587910ee21ff49999331267240c2393cc390cbe53041378b49067208bca488a3d20161e443fe88132662556c584460384de2d2419c8823187e1b3c5a290b1147a40cc61c879107025244301858b0b1a55b46158c3306b25204584949b20060e9c9824603857a18a41378b49045e1b34301880d29721c9c61585c50b8e30cc32c92c10b7e2c240f58359051142c61378b49067208bc4118c3f06b6402c3c890338ffa1dc41378b49067208bc61c86292c3e4ccc998858b2063074c2e2908118552d1661c8b452d6d2036366822f067220325a2c6490c9619145f18b092b0a30ca406c80d29721db42e28b4526653e9e11786292971077680e841b03ba432426548238a66208a734c58b0c5642c48b948239cd228f41d486d51046300c2b6966a9cd309bc5a48b8d067a0c6485781490a6640cc88b88470dba1b7c33e94c2909320ec36f478b8f160c8a2f9c6890cf61a0c34585f290470c64857948a8f4308c4b4d477d8b22163c2f54773a43230aa1d4cc39188209bc5a486250c8e0ea4557822f06822e341ae873390921ccc33f92aa8e67421433c88488753) (ReplayFast.packedGroup 6 0x357e10090b322c1354e07293c29a7300e401d8c9e978f183c30b898b0192069c23f4bc59b2634e46bf4bc38b1e16445e28bc70ba22f0a6a6c6e70e3534ee35c85ea9a57110ca0c4b99809e010c30b858f0c0e164c20084c302720f045cc844e9a334e840ee4d0388aa1544ad84ce18d2a163c2c994330781332638185769337369c4cd8d8e824f135c0934ca999522f542998be4995314e42968bda99131abc0ee4c638b1e164c1ff94b8979736646bc84d9199d2efe5e5914488bf117c6c3845b1af52ede2c785930116110c90f94208327014407f8192973f163c2c891848f031adc2f247738dce14fa3acc07509551d5e5d5853117a9117e22e845f1aed13ce1cc875889a714cc2968531177d0b1e21f947a849714dc29c8bb683e34e9426241ed8b22164c3b9412b953a02845d840879952021c69d812b03e2092c695816d18c64ebc1cc80e302e235b4a308d6903da35bc2c082c71abe063c87a81c683db07c49d7816d18c605c46b69461049634ac07180871a7604ac2698d6b2806332407c81ed020d134e34a84ff09910b1e0b78d4d275e0c9c0aa824b1a56038c0438d3b07324ebc095817b032e067c0e38cc91ade1d5c07c84d30e96502a125c4f3275e05bcb2c8d4c83e3021c69d8211041a34acb418d0283db03e40248d69010e34ec09580390b22164c3a187470e9643dc1f183e71ace509c1ee41938b2a164c01f96ba82cf086414a90b2821f13a428c4087a75e021c0b6817118c651846b640e1852e4fe2043c10f002200e434a85950b2635a40f881931a32012c07080871a560814094824b1abe059c13c82811912013c0f682c7007e03a404480332c3e0322163d3c703db021c69581931a3200e4025810f0022038410281291ad207c41258d5f02ce0a04644827927f203a427941679ad207b40f8872f0f021cec30b8607058e0b0c1cb824702ce35cc6a68c6327e632249e78ce129760c9c22486e706a9092e102804b04fe0e448de81ed83da35ca0b3c58f0b2a091c12592a51a05021e2798b9f19120894087801103263464070804b03e200e42c78595181603bc681820302ce0984b2c82cf19c209e4043812902fe1cbc39d80b682cf16542c78c0b1a06064c68c810f00223534941824726c6022c0b38ce0973f13cca54816f1a9913ce0b68c6281c335a42c7859501ce036c0708d2b1912318c60596691a06091c941419383e235a410d90b30326039c06d8d2b052a32220f8c3e303e1064e0c982ef1992048c1758d5f2d5200e487b875109e5064e10d90b304f20bac6af82ef1992163c2ca92930ea21cf46a98d2b052a32240c9965b017a318c22a845b1816359c6818b9f041e35c26a9c58f0b22084c6a98d70821f1d34087929385de0bac6648d5f09e7061c9de41f18b1e16446b483f1226235ac35e940c83db163c2c8866d2d3635c2087cd190ece183c2c78595021e0bb40f8870d1ae65a946b8820909e607b40e48d03061a08840f482c90e2913ce6af8279050e09fc6448d2b044a595a0f8c12905da357c3b380390b1e165494993d7254635c4aec96b503e207246818041044207a416f94ff1a9a13cc64480d901aa5a12279c0510b22164c9d48ce1062e2c8c2d78d6708f213cc1f041f1a5f607c40f68c890b5e09e40d180cf08f2359a951d29305da357c09a805100961d9c11492a31a06072497d81ed191209e413f81a3019234ac00c80892822318c1f196950e554a8e114858f0b2a0104186808125460f8c6b4872b01c2039cb42cc63181634aa9ebc2092d4a35c2949c58f0b2201e49eb820925254f5e06980790096163c2c8872b2bb24a4e8e98d70821f346402587670e9a00e4348859119920bec09180f9277a043c26796b71a5608142698d6f27ae01e4069968523261cac6448d6705020f1494953d7a7ae061464456858d22164403c80d301da464cb47872aa7af038c0be872b19c251c46b493d72d09134e26785910b26134c26c8d6b2cf2359ab5bc185191203ac14b93f902fa3382b5ac04b04121caab54c04b009234641778cc8ad4b163c2c88d732d371ae42f2569581c203546b48c89009e1e3ab47cd692d0b0f9c6b355d987c657641f593a51acd5a0e3ec82e2ad030984168566981124d8aa54c089015537de3078619295237da641c0d701c6320a9bbd3770d8158de2e485c7174158be0be817f18f1561602780530559424e33890932d89449eac280530c1e18641bb91272b09587e0d08104a9bf4ccca6f561b82da315ab09ccc519a616bc6654c23996e05b46364a6594ca308c5d25291985e171c61e43f5a5220fd41f98d82a5234a446c953898b1e164c9c455eb9b1616bc68e4d259a4a369aa22c62b0d3a511490655d987de0fd46b54d819ace16646824d259a4a16bc6c05585aac252faab6c22529a534466d38d730b323442ab0c14d029e426aa94c0ef29fb50443af54dd82da057c64e45eb8b1e164411484030bd5530e0f482df04e55306660818518f50c0e2088302a97310ec1e0548b8d2a132aa40cd790b0a35da9d2c5910b2613ac1ee4cf999f2166468c5167a2ce45ca9c5c5910b2a0bd441082f6973303a404041f583ea2e641868718a70f4e946cd4b9983ea16442c78b991aa70c342f24b99973251542c78591038a30bc9c38c36973307d4a2a8b991b4e2e442c785910bca474c35e84072715))))) (q (q (q (ReplayFast.packedGroup 6 0x142618ce10c2e113c0e381290072018c21180450b9e05c40c983f31a624e1c66782130942012489543d180c60014043860f0c3216442ca82011a262e64a9281fe879b071c0438005098605c46cd42c5800a021c16286bd0bd50b161078607010e00142618ce10c2e113c0e38129007210042c785910bca4ccc2f486b70a1a4ddc11190ff1a360b1402281712886342c68f8d79048e0f9c82942c5810e001426185ce841f018c07280e31a59071e04380050b1e16440e390ff0a1a179404380050b22071c87f850d098632cc9c68cb70af607749d08cba838f018c04380051946038c2618cb319c2108c30b8607195a083c2278caf0b0a0f9c1e684a10f9e01140bb8193194e326c09281c70732329465e8d3b1976084c96182df1a71071e04380050c0e130c6708617195a083c22780450326326c092808b0846018c65180e3195e0f9c6598585079a12843dd875b0fa21e0c0e3817b030a31dc07480c927e609e412382c4879b018c0028ca30b1e16443368cbd0f0232ea107c087000a130c106cc6326f5049e1f590f680c7021c00284c326f60114b2c8063196605dc6534063810e0014261817102de3552022c087000a130c2ec4005810e0014201858f0b22474c043800508064e9c9b540058b1e165400280631b260114109820f1a5e302c1e84063800a080410680871a464e241fa860f0c32163c30385910b2a164c031820f079a110c1e083f7093e0bac0ff82ef024e07a460582df29ad049e64f8d071a02330c682858701f2061c093449f8b1e16546898c0b22c10f360028063041e08341008213079a0f464e187d92c36327a1e6c6190b1e181c2ca94c319f5018e002820d1a4632ec03182df132d038607580e080c7017c04391611abe343c175827904160bbc6b18d3319a6061c0b393bd192a1d440ae873d19ea596c5db8c70808b364c1078d08800b001465880871a4605746748045176e31a2022c00502da32c2002c0050b0e021c69193890b1e164c0228063078201e40ae93c502da4ad46334063810e348c9c48587088626e2022c005010e348c9c493b4800b08340438d2327120fd442d80450262163c2c9800508460f0403e806307a20f3402d84cf093e32b462893ab09a232dc9f094dc893f011409883cd00b601f40ae84cf272605b463284d709a2314c9f08c6c87a3348c043938907ea083442d85930b1e0014211806307a20f0403e8079008a216409882fd0c1e185c5db9419015a120c0138083093e00e40ae872f00b6338c63d873b099e135ca008cc102f6047a24fc1310b1e32b464e8c7708b635b439d87410fba1cbc3dd85050a1200ec4a1849f09aa1ab498d43d1808a04c40439389138e32bc01c805a80c7021c9c48d532832355a002c0871a464e243ed8d23010e4e241fa820d10b2216c0028045026217343d283cd07a2018c3dd815f195a4e2422a8caf193a128422d84590cda31dc65b8ca30fa703aca3743d1808a04c41e680630f761f4c3f083d08f4b021c9c48443195e32b422d941918ed1736691808727120fd4106885910b6001402281310072018c3dd87d30fc205b41e8844300b644bc4e386ab0942172c5e143d18262021c9c485270b22319c63284a108b619b46278c5d01d6089416c816705ae14149d082470592316413c83c90b9a176ca228c34879b00e401b8c50808b346c177939c800b04c404393890086163c1e887df138e126c3e787bb0fba14240228005195a00e40ae806319c6011c9ce93a9191500163d292c3000a0f342e48986938f133c04393891aee134426b8d87199a04d49f08ce502ba32ba3efc08727121f6e0698d531aae0224a1043d1826214143ed87b10fbe03940718d531aee34b41e881672bd51f7e28287df07e24f4c6bb485b810e348c9c4858f0b22164c82d83f721fe11541e084cf0846110c4e38d5710b5271e69180870b1e164c1fb83c108864e242c393b5137305b4633485b82620fc4633816d195d216609880871a464e242c785910b26362c6ac80e510b2416c1fb90ff08aa0f04267842307e121666358d7f009a021c69193891b1603946ac813107ea32ec01c89b8841b021c691938907ea163c2c98d67041a216c42c8d931b1631c46ac80e5088632ec1e0803907ee35fc02689b980b62f140c9815d19e921660438d23041a216c6b3938907ea163c2c988591a8234fc62f8ca50b0e0394221803907820fdc69e804d00b6135c663815d0326336a42cc0871a464e2442c820d10b61b146b383f51372011c64489c70b0e319c6958c8c9373348c043938919fa360c6588c6901ca2edc4dc815d278933f6691808727121abc0ee8587276a319c5db93ac90b31b142c78591007232c435788589913021c691885b0d8a011c64489c798d234ac64749b99a46021c03187d3286232c4634815d176e33a2106c20d042608541078d272d0633f2106cd470422083469996831a1d216e9bc885b02da329242dc85b0d8a05b46448cb090b7021c691938902da4ed242cc9c72c6e26e210dc60f0c3216442ca821b03fe412417580f323d917662ec8ced02ba32ca2ecc16302e232722e7cd8502e232ba022c0450b1e17642e485cf10b2018a2ecc0450b1e16444da885b0bb2018a1f8c3f1093644b42824d6d82fe4f7a6b5c0e301ba317268dc04d0096346a6b4c69b23ed359e098812f1a81) (ReplayFast.packedGroup 6 0x70c04081f1038602042a0950f12a626b42a2898283e307c44b88551127507ce8d5815883e3151c2ae893e83af47c426441c7838602042a0950f038e260c43b855512e1071e0e18081038e1504a8788930a9226b20e3c5610a8e21f20e1c5412a1e013c02a81c70386255481781c9130a0df444a85491361070e2a0950f038e014c0e1889506fa43144b6855713090726029804f0c3a184c15641c7838e014c02882fb06fa07242b0856712790726439855d10f1071e02a8053009e01442a0866328ca0ab41be93f1038e15942b08958838f21d42ac88788387157c4c241a187ee589a0b3c14d297d052e14a82192cad04b633683f3237903ee0308adb06b62b12030c36906c62aea02ec533182901169df800480230184069800501ba035c02280111aae313c085816718e231640a58c65073a16bc02e8c53025a315407d817d03420f3c24381108343052c63284d909ae31b46348471262104b6002814b18ca0e74a388c5118da062426c87ab1061017606e8011008a355c0858c7101ae313c0b38c59029631942d7812d009e4ea402e412d800a163c2c880411366166462b405d81ba004402bcc5502ba3142008c04501ca00446a994a902ce347402b81a100ba04b20d0c5950b1e302c6839283048e51a2096c0111aa6013c02fc03f0112426c34a810480af03940088595008a163c6058d071aa6059c68e81c9009e00fc044909b01ee52a43ae8057199a01760c98cdc80af017402f80d30e6900462ca80450b1e302c06b80050b22042c02b8c9518fe16640e38c8b0386068464780111042321c096819305de31ec3628c8503e206043578be9148e0f2408e8c08825b323c645800518f204b463b401181ae015c0d081c719160014022810b192a16542c78c0b18fe1664030805f01a632042d781f103e6176c40480112ada091c0eb41f3844a183c30c86ab192e55b416b82c9055a0dfc38941f1991e32542c785910d8a32143578c448343035c02b81c719160014022810b192a16542c78c0b18fe166401f80d30b2210140f981f1190216bc4da81a083e7101400280d700ae071c645839d008a042c64a85950b1e302c63f8599007e01840698051026e020410c8c810b5e07cc3d683b283e7072402f93dc8387001406b8057038e322c1ce8045021632542ca858f181631fc2cc803f00c2034c22a81f300a2070c202813701020ecc10c87a719021ec49fd41c3807e015c2ca80450b1e302c06b8c7f038e07cc22a8c8b000a042c64a859903860bbc64093fb0f6600449ec41c381ae015c022810b192a1b140e18d1883e7115406b8c8b000a01140858c950b321a542c78c7903e6101464784f909ae070c5fe41f381ae31e4002839d008a042c64a859900c207cc64784d727d60f2a0f9c0d7000a011402f80d303e232049fd85af0f721dac94741f180a606820e3c04501a607b41fc81c708d24b5402a8005075a1a540f8803f0d2a13dc0d0c7eb2715052e23681c680af015c043d46100c700141d6948a80af013c01f8089213601140b3810b0b2a163c605805701a6018c0439101019a09e419a81a1038e045c07b80050b2233046618cc51996584c0e4839d25d62c8c0a58766838f16442c993fe8343011408581a0810f01140858087034333d40ae8cba810f1654022858f1816042c044804f007e426c07b806308aa11c4236808701a606840c181c68343059c002860f0c32164466c8cd71982338c9fd81c9034216bc3dc870d2132337c591876b03ea0d9c97541c78b2a01142c78c0b02160224027803f213603dc031845508e211b4043816700be034c00283ad0c1e08340d0870d038e07d40648279041e33e46c093fb0b5e07ca107c58f145e151c51b41a183420a5c064420d800a163c2c88cc32c2609dc2cc851b1841071e044804f007e426c23881170359052e002803d0b1e16440e485990e3e052c6104087808a059c02b80d3000a00f430c858f0b2234846868cf119a235ec6d081c9010e0e742cc85af27f6290c61087b303421c7c84c814b169d042e2038b9e810f05ec0c080c9052e3582031c06302f605f40c480cb08e233c2031c0450112013c01f909b0b2a163c60580f704ee018c0698087019a1154238846d01ee017408580610ea21ed40b1800519e2505c6714127873a0f2a043c595008a163c6058089009e00fc84d816700be09e40938753010e1dac66c943519ad049e07b805d0215021e022829704f2022405581670b2a163c605805f0ea61e5c3b58127010e3404a1a8d16824f3454a1a8cfe810f0e2c18b836c80c701140b3805d00be034c6858d1f19da07240be8063019a09e43b4810a80c7042402e8061000a1154238846d179635e4086839d0ea21ed41e5404581c603946418d6b1a5a022402282771a6101160718171194500160438063000a35ac631820e800b021c00284c326f6049c0c98044824f021c631820d038e04a401c8063000a130c1e68747024e36146988ccf0b0201246cc8d9d271a52041f390f7042608446cd8d3b1a85049e0438c63079a1d243c48747041a071c0948063000a130c2c2857b1a5a33346c38d8f00924e34a4081271a7e0e641088300824f071c0948039010e34ec6c583d1024d0f360e38171038e04a4043800509864bc466742c58ea24ef2106c087000a130c10682c5079a0b141078607010e)) (q (ReplayFast.packedGroup 6 0x1bc036804300e201cc0e192c1125a1724881884f0fde1ac48a384ff230e24920f8c20f03e2006c19a803500de01b4038807303860f3c4bd420f92e207c601a833500360db424984ff041e07c49428998841f01bc0398035066a0db4249851909fe1a6c00d869f09421ac441a882d100a401410790d71321083e00d9103217e20ac41f85410ac20d5c1e181eb041e21f2250c5c50b92492c4c844938d36006c02184cd0a4e103c34f84c9095e12cc4ae855923c247e428e864d105a42bc4c888532a59121e11e926d21ae07f4a47905e86db006c01a83350a8e0db41e7c62d0c8e174424a93012bf10db60e28914866b03f4498801b03ba08ac4bf85270a8e103c5d08647092a47844b484b310961fcc3f890a9200a585c124c68521d900d619a80fd00361bcc364806d007e01040218073006a07744dd89312c7e16ac38886210c762e842568249116500d619a80fd00361bcc036803f006a010402180730d3e0db442b8989125258fc2d58711134e08ac305863b133212b434c85271156191c9549237055e0aec15f8841107647543f79005091e124c35886b32bf224fc099805b0a821594872887c86db006c34f833501fa1bcc036803f0082010c039836d2c7e16ac388822b0c4218ec2568527079e24cc452892f0d3248dc32392a9108220ec15787ef200a4754358857d2bf10f3e364803f0082010c1e783f9139e092632384951c063d0c7e68d8d0cde109c12494b687f31a7c0218699244e210441d87ef21b61ac48a384ff099212bc259961712ad0f3e45a88af244e191c24a934486db0cd407e801b125626dc3238627092a19bc40c900512ee151cafc43358082010c2e285a9137626dc2e592c11365075e2a8907081fb006c37981d70e2a006c0eb8041203a03f42e2833506da26f42e492c113950db600d80fd066a010480e836d131217444cc436d803603f419a8041203a0f3c1fc8041203a0db21fcc01b0b8a0fe431585c9215a4b044a343f9803625141fc90ac879f0cd42e28041203a0db429591150796258c4db924b0b9626ca1e5c5c50ba217244b3924b20510db64bd85d112ed0cd62e281d7008240740ee89bb13aa1a7419a96371392492c4b491b912fd0cd60eb89d5008240744dd862b03ba253c856897e81fb01040388073203a17bc761803f02da384200dc04100e201cc00d916501fa24d480e85ef079e275c0eb8041203a26fc34d89d113ae276c1b6822b0a4e57fc42087ef0795075e037804300e60cd207ec07122ca01cc0eb963f0bde0f3c00d89d7137e1a6c4e8836d079620bc854801b1306103c29880fc879f006c8b289d70d424b044e643cb8d660e7e17e96b083af006c4e8916513ae276c34c836d1306103c2978b45108220ec3f790db03ad0db6037806d0082010c03880730b8a17442d489c083af006c8b289d70d3201bc036804300e201cc0e1851d095e1a140eb422b80de010c039822a866b14f4115c4cd2632132a07ec07100de01b403981c30036148409e926d028e23ea00fc33508a1006e1e5801b2b320f4200dd16500de010402180730036128411584b30a321334293801f12d2253c4bf964d215e211490689bb203a14fa00fc01b09421a64021806f22ca01cc11584b30a32133429383cb008203f449f89371276150c8d28923203a007a07ec3cb01fa1504abe836d10f903f600d84a10d32010c037916500e608ac2598519099a149c020839f12ba25c407e91a5203a24a21cfc01b094208ac25784b3008601bc8b280730a32133429386990796010400f85a90b56171431086d9269e5ab44bd422b803612848b283cb00de010c03984c9099613fc28c85272af6222c438887d0d320db441e888681fb25744b8893f131212c4b45401f803e55f42a0957b01fa25144b18501107a26da07ec6c70b164834420883b0faa1fbc86d822b126e24ec28086a30962451c950881709ba1a3c2eb85c9073e049407e906e8457483442187fd0c5658f4243897a803f222c43b887110fa220c295862b241a210c3fe963d110d006eb1f91650796006c43b897112fe24ec4bb957b12ae1404351963912f5006e1e583d12c7e459433086d100de006c00c801f008601ccabd83830a320f6426684c90a4e14f4257869508425164abe923d0dce1b8c2a091e5202a187c0ac822b003a135447288a9028e0cfc1e744d58d9610448ac86490fd2436c80587f1131226ec4b18bad2939007600d8019003a007c4cc8ba11872259c4db89c50a0240e2250d165079601bc0218073111e269c4a889d52af614644b584cd0a021a8c2a58527139e010402184912c7216244de87f50b5216ac3fe85c50c4258d224fc6210c561894ac089b6890f4d444b3440389624cb21fcc625136d0fde25881470a3d0fd6258862526590f4643381c510f90f3e01f9170879b189436f43cb836e06e448443b3892a42c21cec63123850e2e373883886db15142a9887686c719041384335882e12aa18bc34f22d90c066de815f1cf9083e0639465291d08361aa916c83e723c4b1f88f6838f18ac31988ac8387070c04081c7041a07cc1074295818e198c1be82a9054618740fe8388841f031c00f8541041e07f41ee83890902105c256420f818e0df400f80410a82523c151861d07124394960916528a107ce0e3820d018e070c04085412822504c0f981b2841b) (ReplayFast.packedGroup 6 0x23d490c93e911e2210c3fe94ac80df0ae41ac84a1067a127c12686db0cfe58ac816879b00dd0836123803f00320832126c8470f4601be1cf839a80db00fc25080350036010402188db11f60cf41ac806d116e0acc1e789bf0b5227442e2864b049a0d1c40d867f2c5901b6250836d0c6200d400d88db007e23ec1ac806f00da010c03880732432270434e853b2346051c4c1436d806a006c46d806f00da01c4039893506da27041e782b913a10f3e01a801b11b600fc47d835909420cf41e796b0807f13548b2801b00820b9c1a6915f003200fc26c871b1bcd136626a916500360104173834d22be00640b6871b1d35135602082e7069a007426a422b8a4e08aa26ac04105ce0d3400d88bd113e0adc48a401d803644e400e88ae894300644d38019038a247a1fcce4d1eee0a1c7a643d19ce23f141438f5c83e712441e48fd483e312c429141c386ea0bca00cd16d03e6006438781f080330064b1f807100e645942f74019a2ca006200ec01b094100660f9801b06a6457c1d9963f0032246c45e890d03aa245444f82b71f2d00660f9801b06a60ecc036963f00320f441fc860f0cbe033496d9579207a1504257801d0386128689c82b9112d070e00d835322be58fc0e289a103862622213c16d02ba373a1fcc1f32b520f460db83d08767446ca8b82eb2d610ea631187b6862f12f494041f3806a26b40e2892083af1b2ca5e41c38ba23e5a01ad165075258fc0eb83b30d3e109c428884d0ee240642508361006a26dc0f988f3038645b411888af066e18bc90a41f3862e0ea201ac4a107660ea40eb8035295e0fe418b81f287f312840eb83b3295e0d8434f8427109a40644288771075258fc0e1916d07f222b2250c3b30d3e109c42887fd075258fc0eb8655122a243431185d10ce20adc0e1889e884f075c32a95cd2a3e4dc4433836711be46ac47f916912090ece0388073075258fc2f781d712362e844dd83610766272421395cd2d1a1a9c4b4924b129e15744bf44278752109c18b88f4884f2e840eb891b0752214442690190ee20d840e1916d11660fe619b955c8767188c1b0865521fa424485f43a9806a273c0eb83a90572247a1d4d165006a275448f869f006a273c0eb8655295e57344de885104f71ff4126c041008656042d48621296107c6373822a83af006c01a88d92c7e233446881c3112e45b41a788b9117a0d7489c930922ca23520e1c01b00da01c41a982d72a2103f61b384d4806b075c00d8043006a070c41d900501fa230c494966f124a4f54498869f11ae547c1b3886d2356238a07ec1c31076401486d81d70c8e006c02180fd119625c48b494a312ba21f49ea91ab03ba57b447640fd83e21a740eb8625049a03f413d88e90686441213dc1c3107640140eb966f21b6010c2a3969f2bf213dc473424d838620ec80281d700361364464854721d903f60e1883b200a075c12680fd2bf245941fc424d808201c4039901d00864f542f781f10daa1bcc3888d11267907c6020901d038620ec80290db03ae006c037806d00e201cc4c689772cde528cb4f8963110641e447841c383e2149c0eb8625094100d60f8852703ae189436a86f300da00fc020804300e6108c2568035092a45943888f431c0609ec421922703861b7c4dd824d243222ca13dc06d00e6075c21184ad007e00d424a86d50de645943888e0300863f3421380411e86363432381f10a4e0ea431286c900361ff4405866f0ce617142cc85a91376233413d88d687531254312801b0082010c428884d0ffa1c8c337867303861b7c2e282af066e16a4a8888cd056e22b201ac1d70c8e1bcc02183b307524f544ae803512e10ece00d88cb03e2149c0eb869f0d3257fc41d90052b9a24220f8c22b03e2010c26684ff03ae4f5407e85052cda25741d989568a0b214c8448725260e25c20f8c1d70c4a010c0f8892904564f54492966f124e2134295872309431b7c19b916c83e3010c0f880fd27aa08aa0f8c043007e112c2458041203a075c312822b27aa07c498f85c5094107c60eb881b10321c8c802966d03e22574b3389568943010c11593d500da075c01f8073089612ac20b84510c821814020901d0942141434e85c70a1216f48238ddd1e8a05e4746450580da006c03882d3008226244bb88cd115a14ac15b8f40894301b40eb801b00e20b4c01f84a10a0a26244bb88cd115a14ac15b8de48a0b075c036803f00861a742e385990a1237e482385bc8943075c36a86f300da128434e85c70b3214242de90470a0914264c88965237225e2282c0430e2e3f3a250c1d70c8e26244b18977115a1a9c126906087f3075c323896922d225fa1e5c237219d075e8b28ba10d321a7c00d88d10caa12840208043133246b41fc883b0b8a40142d486f503ae26dc2a683cb129513de9ea88f489b3006c021869f0d4e23549ea88c689ab08c439944a18942006c0368071125e22bc16b8041203a26dc34e849f0036234401f826d0ec20cdc88288f28943006c02088d1125e40744db82e7122a0cdcb5882b306c20f3a249d0ed0efe57fa1e7c2fd22cd0db602080430c7216aa19ad0070df5083e323933083e326dcb3689628037459400d41c38d3a46b207ec0fd12ba151c4ab40fd8a9a15644b84035881e14bc8f0401b80e201cc01a85970bde03f40f88929006a0cd434d801b0d3e))) (q (q (ReplayFast.packedGroup 6 0x13f42c88659264a1c4c3018a188e27150432c93250b22543c2a48543022a071450044fd8a820a242a285490a8613f4a4881c5141113f640b950f179e2bac50f894916d20e0499291e90c1e2c8c5f5871309fa2fb2389c3590a560cf406d42898512151cb5345f3842e5532144c2890a8e15140e28b708afb0cf4a9b91170086211c33e86dc89fb1b3c08e91e92d6654840d64289851215042a381f504f204542a181c516f112e6813941c893f3e3c3738f6c822b196caac90bd07ae492c0fd821d093e046c34984b9083e4804244840701da020484792c5022a18e42f7411ba49642f410e81fb07ae196caac87dd09ea584408d81370f4a2024244449f823a13f2144c5450a92151c2a18541051217cc32d9559093e2be44f990bd07ae04740fd84fd8f8612e427e449f8cb65564960900303fa435c1ea8a2b06fa0a54063948f0afa1214119849e8be715142a4854717a6288c578845786fa047493042899622303c527966517dd08262c495890cdd036e2f982310d8e189432582b90dbe210c41d88470ef61ff4405902d0f46513c14495832b1a54dc389839b01b6115c104954090b30adca7443ab8f420eaa42bc037007600f401c8e8b1b72110c744484b9e9e3eca41fc40f23c120d63269168905f0d2429986de82a3022c0a8482da082427c84b48218d1a0c8a40fc5330dbe418cb264817931e0714487463b8c7608dc1a6950103ce407ca78459f8c5645cc8a8803b007a1a742cf47c78d520f243278557082212c43e384608437134c1258c1c8033006410d480980324492401c019224d1fae00c95608fc30064ad147df8032300a3eec01924f91f6e00c9574877300641dc47d180321faa3c7c0190f1d1f3e00c93748f77006498a47b9803248223dbc01915bd1ed600c93168f67006495344b9803212e23d6c019214912ee00c84ba8f57006489b47a78032428a187c019061d1e9600c90c08833006420c47a1803243223ccc01920911e5600c904e8f1300648224033803200ca040c01901011e0e36981548e8f19543a347818d3a453a3bfd1a70a3d1da615593ec8ecf5a74b6247618cc219640ff475d8032101488c475b8316463a16ac35905a91ad632586b48ea71b1c73447498ad65a823a3c6a7103d1ab631186ac83f315ac0fc431d891e0c72126c52904991d06369921080c30dac030424b8a5a092a39ec6f31a051cd632a8794817f105c05f457d8cc65a5a217c531085d0f96330857c824f0f940934071883e01c2243c371090d1cce06b93ce81ab0354b2d45cf8966173a38fc33f2ab91c4e1b295548d931b34a8446b58c524cba357c6132bf91ab632290fc8b371a6c2cd468f8d96557a279c03d0f31084610884f28c5f18bc7e1818b1cdd18be0c7818d1cb518b61a191a08afb0e0411d81f70afa0ab2080c2fb05e60404a5a4621827e1e822f5c1c510d5176e0a4924722191766259850d098d175e302860b0905173e02a80510a1a13e22e6d1df0d6e476226bc4d71ccd1726773845b1dd516be23e84770c3d16a609a93db0d2d15f6a8781a305f5159e00c905d21cd146e228844f07fe03b4255450988aa340cad8854514691416af0857489ef51ec0568265280913b6259915c89b301e403b85ec89ab1a8c32483c90b9612862d8880308c1127e00c85e70f1d1036063866306ee47720fcc0190cc60f5c2e1963b0f8607e486084b9023213f21e7c40525b10ece1f683f31f910e7e186949329fe559a1b6c6230d46140499a435b8962155c299934e868328044fe83411422425c42690a9140614c4b264341941628041ad834114090d6e50087e9140a46c450143418a96189c3e48341200228221a3c6490ffa1f2424791f4868312543e487fd2c6a5a8c18ec40d0c92118202dc0e700b509ee14182811ea109d67248e3f04fe395a127c53b0a6e310a126c4952362150c86d87f1293908ae314822d056e093a106cea702da37ca0e3c02b005e0562062c3991f4501ce3208239014e09c2038c23f018a026a037c495091e2cca036cf9129da3832021c793222e42bc42385230bea1b7a020c32701fe0bea01fc01901021fac11386c0806b0064079878f0fd61b0200ece63050e3d6200dc6050c2a09d200cd6b1006a006449086d122ca246c00e859700e600fc34386a10d46006c48888ff06ae16448f2865909da1c3201fd16d066e128400e869d0c5600fc37088410fde459417e8019123600d449084a1003a1a7448491d10d6a2444280903f096623fa01fd1650455006e8b68337003200fc46f801b117a08c4250801d22260c7200ec019007e237c00c8043003a4864486401d8032227c0e3916509420d0400e80190942243448d8699122a1b6c32582b704f6210a00ec01b117a0066250803f003601bc45c833d2d620bf48b288d5003a23348b988410fde4744467806d003201c403985ef0e360eca00ec4a1041a00fc00d806f11720cf402080430b564864310801d049a4fa2106c03f003601bc45c806d00320104021835b10be459410688cd0b56181438d95a8841b1284037801b007e22e48b288d52d620bf4036835b10be5244462833d0c5645cc42087ef23a2233c81f84af11924cb446541c78942010402186210b56071a037c4a1093e4594106806f17425a1c0a3897a80df01bc106d16d066e4594250849f041a00fc021889b11e6) (ReplayFast.packedGroup 6 0x6147384965831a061477949638066072c173495d824a04c473b4899857a0ae444c49598b2a181ca3a82e492af29ec15b8ace92a701a40f445d980c61c6c38b86c50a2e17644a8c6d127f9253e13f82831c29252e758857b1d65250e07884ac927b250c49e494987f613ac4a3c1370a3125163a593bc92871b3c3688716927f15245ee493d9b2216046d2493b8c0e185c2264937842a558a419c19909e90c061808173106524d65d0849509222eba180d0eb060124ce76381851c6524c60c0817f02fa389a497c4e50d2d24b60af815d1b9524ae0bf817d030638aa494ca1d036e2d9247dc8fb1e7511764f181c513bd05a673a8ec902d23ba222ccfdb08ba116472f47e38a8a14043f1964c876f0edc019483d8d3220f2401c4b12392593238ec5cb26910f1e1e3871c8e83200c3a049278c4e1ff43e0842b2c6219ba492c4192115248e258855b0a3d248632e923c9013013c404491f8d760b5ca8787189237087c12e82d8922b184430d84829223185c30784828f87280450885591405025e04880970551000602492d70172000439042ad880e12aa09ac0ff29690106a73926d047a0dfc33082f305f60a941568041026a03ac3e191b28bf70d248fc883b0bf5243e2ac890da5321c9a484c12502621372482ce2f030a3b1247fc6632cb923ee2c08f2e91ef181c37548f5828e27e2479c16311e3057475d48cb8de623a44658aa291db2bd42ac8afa91d323a42a3854d153523a655385431541239e0d481ad018e15c2472c5871e5d1ef624a87bc91c7232479d48df81d6020246dce8702be372a464c8c92c0627da464c13f26c9153e2a788c91482301c2ad8c1e91b3189c24a93272645235e20b865b09052356028805305f123463f487ed0f821dc488b842d2a0e19a436448cf80a6087404048cd82ba3b02410c547104221348814211825e0842465c5591539232646495c3145923262b095dc918f4b947f648c5960e123c57448c39be205b4752406f80de2cc45a3406f80de2cbc2488b2c917b3c24797866d1e7922a619f88a88aab191c41f454f917a15542a7854917f522f645e8a350a8628aa45ec54d0a8e289245cc5810afe3f8a45bc60d0c0a561245ac147290922ce9b785550aa2153450c48ab97a622aa3bac1470ee91cf639e85470aaa286a457d41128260562456cecd030a38da455cbbf2282307a454c22f0c6a075a410d0192152051c405851f0c022082452c34f288d1b5e2fa867d0dae147244fc5312bed226ea49905722c5225e300851c902f103c3138495102e1482449cab50dbd223e18686c091170dd4385488784620d9c1904883881e149243ec34f2b91131634b84c5075a001243bca7d038a2aa23d7c69b0f5e2b42438c6cb20d51096323822f057a0d7419c93e705124abc40c8424890f197411e837103fa49b424394d101220ab2436d11b26721b02114c22304520b92433c627092a58ca318c631265646c242fc7170d7d14ee2a6855918390f560fe83d489a714340ee400f801e02da10dc4d31766108c29d821a902f057cb21480b8a5a52223eec649092208223e1d41f123a047a3d1c7a3057a0adc56347a396ba0acc571477f8f72433a3bac1150a8e47ca37cc2fd03d62c22340c22d081e55cc31a87750d011ae633c86850a661dfa2fdc6df0dba17c433c90ee8bb7151c08a86f90df642bc92e412d842604b21eac65b0b860f54063837d055a08fc11d8033022e54ea137c40f0a62147208ac54710a61be42a388530df614b408a86530bf61a9c343854710a6499cb468ba104de1bcc81487c30f26176c5e892c103fa1ae4510857720463efc1b88b368d7304741be82f90d723f022edc5470bf20454429826f2d1a40a49338ba10ca6195435384870bb61e8a08ac54710a609bcb4690290ca619542fd86a70d0e16443c98af715da04542b589f120464cf43d147c3838a202c2a388530fba1b9cb4687c3290e29fa3e1c80b0a8e214cb4687dd0f26216c3e147dd902e149c42987dc90b7051c5f147dd8a8e09bcb46902921aa1be437d86a70bf219542c885db0f46539c99e8af68bb7151c2ed87dc863f1a3418f48178a8e214c933968d1741202e293854710a65a34422880b102e435437c86fb0cf217c432a86d916262fc486b8c10902f151c42992629017151c42992630a8e214c37d852710a621142a385f11016495c37c480b8a8e214c1378c0d0a8e214c1378b0f0ca62fb4b3281b914991f762c887dd15da2bdc08a856b13e11f760fe880b21ae1f74510480b94521f761be94928f870d3c59247a395862cdc86b8b3e84df19341374289845e191c15e95d3298d0526144814917121e8c5ef9491036e28e23d1c289029215042ab855f17fe28e425996ae8e27047498641498a82196499287a30f8605242ad8713140913f60a385330c59052632c90c7264a1644a878115144e2bd459e8b75029213f23e1c7a30a82196499285912a1e1f0c502855b022a2dd23e1c1b70f85046e259811a8f871e8c2a092e706ae196486393250b22543c4fb89ef147e04545138a3b09620ae43258231028e0ceca9b87910f26204ca8e90af13c617d4291852727c51e8e3d185410cb24c942c886d1143a155c9a98a268f471644368855b0abe4d4c5e647138cb2431c992950f13ee27bc301c14709fb14cc2be42898a82150c2a485450512)) (q (ReplayFast.packedGroup 6 0x1adc04a92330d761b4402580550342132c8c984b728120b94108c26904b2072c3d9404b8bb2145403186b7012a197c386851712ee1aec572804b162605a697e967c8097013c03192330cbe1b441348259175e30349f7841f0746132c3d081cb009600dc7048ab9169219b44bd81691bd2062441b894b04212b9635b958f012a176435d851700c6197c38689770a2a1204244907327da2c4c03292330746132caa787a0958f1c6c31f86f1280a096c82580ac84f709ec13a45d98bb22e7a4edc9fd140a28041268a0292234e3448845d98e1e1aec35b80950ade1c0c2ec40f59b8605d47584095812a1c0c6058b9f0d7603d428a86d100c64adc25286410956019496984cb08a212dc589841903960bca07acb9f0d7603d417149c7814e02a4a1f40f5973e1aec6088b9f0a2a02543818c0b0a2e1aec2b9930d00a2068c07a82f30102085c1724929920a0d044ed848f938e123a04acb9f0d760254171448f958e123c49447c795ca2ba457a8b050f8e2bea04acb9f0d760254608c26705c90256610870100c6302c5cf85170a2a1b44608825904d2187c34b81e103b612d425b84bf012a12ac252806508310ea61d48ab8984330445cf870d03c2076c3b094929823458c5cf4c0f836e07144404c0b973e302c92d4c0da8760c9caf94c0b973e09748b145d98bb24c32132c9451d7a05b4705425784ae099430f4c0986f6054a601d54302a92fee0d5890514862f125f8d3410e352fbe750815d1e252fb607f948d02b12fae305922497d30204a0991790eee05625eec6052bbd2f4e5e9817302de05dc6e24bd3aa0605c40ba8dbc979f0dec0d84bcb85921c6a5cccab917322f165e28f3702ba3af25e2c17102c63a125e1c6d12b2d2efe5df8a4d16912efe5a48bb7838a27421fdc3fb07bd2ebe12c921a975b4adc2254b9fa7c61c6a1d4c3991bd1033e15580cf26224b84840890503760ea255ad26f28ee14624decab513792e76045940693e7096c22289f2973329343368b9787320e447ce4b93897e40f25a7c641089d2d2641b8ebd128b05c40ba8dc8884305b40b88db2812b112c210809501ea50423a1c9450e85263e1cc838f1ee923064c782bd1181263e4c78a80968b0a8c15480530c3a08ec11f83aa966f1e942414b318a522e0a596c37505e92c860a489909627182caab4b118b8e2c82587cac9056e29d21d5c3ab006525ee1f783eb1f8d24d635b942287f30a8c49a88c507f225ec4ab4af9871e2932578c6b700792bae74b815d1e012b8e312862922952b7e6258c4d188d289612e82d0807b10248794039a3b210245124037807200f401b8dc094e7093453941bb949a27440dd8a4295bb139c155904695af1da42b484a495a32b440c0817d1db12b4677f81871d892b1e4e38a14958b566c4988a42956b0e441cc8fa0955310242f7945f00f60f9a526ca4d17262e5a4e5d1e713952a8696394d294fb179c55043a994fa0ea21eec3dd2cf9007e20284cb281e007a553c039007600dc6dc4aa18556442428c4a7d94fa3fac2bd8fe692f72b7415c897a953727a415b89de92cb1e8c5394905925624144b2866d143529f62c085851ff12986202801e94bb12041fd8a1e94972b2c563824d15ad29264ab899105720af452b8a5b049a2982523c491092a2d52521ca4b148e172c52143e787f6466a1d9c3e7076528be51b8a49148e28bc521852b222129669dc856f1315292e2e88a4a8753077450a89f713de28741d48a36949b17445ce496592ca38e251ad50f011252449dc496993c60af4502408981d202244b480ca9437286c0be81831dd528ae0c68e2093b7276c7cc83971ebd28962f685e50446561a50fc65f090a1076240841d07b9286e79581891d91012e024804a936f038c4db429b85360b422cdc1dd144e1a8c0ee859b146d286676281831db5284e0be818703123c824ddc129137527ce1d6800504ce09ac12d85a50746187a297c52f171d276e1ca83991ed1012e026804b1da5275e02982190101275672781851db9231e2c088b98b0e3e223adc75b1cb6061477248339172231a27cc83309f124d649a89d1936607724cccd371a6a1a5a482c9990e06241246fc04f11bd24ce35b871a926324c4499818b030e388248ec91d0e2d273e3848574939b1aec9a9851885d3087c11282e8939725acac749c98f4a40ba4e3c4950922284a06ec0dd01ca035c6d849c59ebe0e3c7b84937926e1cea4e0c1850312392a4dfd3ed0fbe43ec25549bd9ec60e3c7bb49bb825e049473949b993723e342c08f80937316142bd8f82839b0b9434b87a1039607341534905925624124dbc0d701ca391a4d9c5cb184d24d649a85d1175926b64d6959f1f0d26b62c385831f01269e10f822505c9268606e80d71b590d061a089fe933324c44824677941a174450346758cee17c433a49978c4a1a648494991a41e0af415c8a5c8a5f2d6c2978b7a803f007c256498f857229824c6c2bd057229624c4c229207e17b24c3ca57057229ca460c2b715ad16862d082e49147226446082b71145261632e9558930740cc5a487a08127013c04981cd0f4125fe2478b64918b2b744628ae092f725ec539848f14e925ee15b87a3091e2b224bcc5ed206602024bbc6d125f24bfa4b1c05312c525c635d871a92af56744ab496ba3d60f641d384ca92d355f406649679dee) (q (ReplayFast.packedGroup 6 0x3a5248dc95714c614ac4c847b3a7e6197c242917f083e02ba227c4170c7a113a2d6c4cb130616aa22ec16d02de37821eed5ef22c50e6615e845c85272e5c4e2424b95e250e200ec293003a092c9c0804b055602c43af802b28362fc402582ab01621d7c20d802728864fcc1cc8d4d1296438c924958f12964924031804b058a29f45fd439983562fb40d742938496007402582ab01624e04381857317e20aac3af80b10836510c9f981a9026e14642008d4d089218f438d401d84964e04538801c819f033c1ee8def02be3c5a067c16102ee1eca00ec293019e19642c8824b003a1b442b992e7073212f438d928115ca0c021ccc65923ce25ac2e182eb05c50a4e067865923ce0074125804b0ae64b9c6a6896b0732170c14982d08733033c00e85730b5a012ca878e0916420992067c24b0096252c56f80cf097a0e6438d803913950e66067824b1a99033e5e9801d0ae6018c162824b12960aac1cc897105be247c1a7950f02aa033a1ccc01d0ae6271c12582ab0ed20b9448d871b069e05541cc4adf897e100482a903c92f7109c626866d12f5007600e824b05564c44538ca71089624ec4bb4a71875a00145c947c786760d241a28a7087f3274429c8ade84cb311c0ba81711b75024e6228c4c803b0074049824b0e36099488386f084cb12f4b57401d8126092c1558769009613fc38d8a7d0dce314409c82df126a1464a8783812102479cada82ef1c1236fc5df819507f21f1c00e82650af62742628c3810496024c4a5870d05e6286417240938126092c4a5804b0da21c6c5e984bd260a272eb23859503d20b9a049c77300c61bfc381824b0ed2012c368871b14fa1b941a78bc30126272c09c82df139a42048f38bbe956f2edc5264093a5c224d4554813700c61bfc38186d103522e4c26585ab01262adc4c149cb8da2272c51ac06317324adc01c497b92f631447424427946a109c0af8dba98a305b46ec4c4f9ed6062476b4c4d989a370c0af8e7e989b05740b68dd28843108470d4c479bca05b474c4bad8c0e185c224424b80961aec387824b175a311c17185150da2309c38686050c26183c34b92b7097a11449698448988f311c92d4c4baa1e0b42623cbad0e1e012c9358354988b2ae43368bc498731fac34b4bad8e06298449443b788320edc1d54aeb80c62eb2494c7030e1e1aec35b804b0da230e2482c08d2ca10d0635b86bb0e1e254c180424b8d6e012c12580af004e53b49f994bb094a145c622892925fe06ac482848f0682117415e8aea92533114025824b015e009ca7693f32976129438785170d761adc3688953035e047c4944c458d6e012c12594bb0e1e1aec36887031873254c92d4c27864e0d52610c53f17a5092e387853f04962f4a606c2871e91092e387804b06aa0dd4025824b0d6e1b4438686050c1e4adc2d1889a84971c0c530870f0a7e092a4a9c35512a6302e30c909884971b4402586b70d761c3c381806312a62f4a10dc24b0435254e1aa859d21324a0495b82e50c1a1ee42d1895298131b44a1d8c092b2d2fb609b92fe97d3543c9b94ac78cc21c0432f95b494c3500c9864a1983961d824dfca19031205f4782495194c2112a2ecc26322d5068641b8e8102be3712025c04b03422b1c02584bd2baa14fa162c13712a1068602584bd0bb2354428a86bb0a2e302c1628c0d011626fc2118641086e02a45f685930b22183c00281a103260f645f489bb002208042798cad02de353a5f6c6d1287630840a986150cc21c0432f8bed2b690b16605870f0a2e1aec28a86b70bb2012c26186d10e061bfc6069403011626ec29f84230c8210dc0548c21000a4e3465093c1273a0044905815502b205eca09820109e643dc65682c5199530868289596981b302c66e89770095302e2ec86bb18212e7e312881e95cb1b8cacb4ac78a7a1c6a51ac4271cf527ee51a833b069227ea51ac9f50686283a50fc59112ed286e50d81c526cd286e4fa81b9163d276e0b781731b85176602584bd0bb2575438d45d98bb2496a4dfc9bf0095271e35b92e0937f1c3c29f494b80fe4b7a2ecc5d9009612f4368894b0e1a40f402b8381243925ee0ae815f1b9125de25e903c9297183c34b45d980961b9c2ec85150e3517662ec804b0dce14fc20b84c30c82113425187030e3625c428b82e503c220a404045d98dfe1c0c02584bd0da2176496384ab13b203b4155923f0d761a5c85982f28bb3012c26184bd0da21764320844d0c2e1a5a2ecc7730095015ea6e805687bb05d40b18dd08343164c30b83dc812b089c46f404b83421b4404a865f0556012c0318ac68343176404a865f0a2e145402586d100c6068405384170c8202a430f8235129612fc3d089c700d2013c4df494b899610ec51a917e8343176404a865f00c6145435b804b0da2250c6ca9419090a287c305861d083e50240d093cd03961e8434b41a18096025428a89430cbe1764a0c8485083e1adc50f861d1b2a018c368826713e606823d9c1731ba9012e0258b9e87532ae45a4866d0752286c4ed8a0c87332ae45a4866d1bd220dc1cc894b1cfe2dec0a38b1e8097018c04a804b082e19041d1cb9308a1012e35d804b05c505a632f81688097025403185d90cbe1c3428a86b70da25244919804b079e097413182552516187c2408a1f083e0e8c02a81a18996529c3d0404b8a2a) (ReplayFast.packedGroup 6 0x4a7492d42c58946105c32f86d103430b1402b92130c3e10f40d042eb906e06840b181751b6d0b163068619256e1a5c25e8950854f05740b88f3883232b5c54d85170a2a292400f80e90ae6105c32f8455003a4674368883924e229640678911090626dc15382c503221af434b82eb096a50f20c8c9bb13f6395476f81911e39017e027805f25ed2b5e54d8300958b19045a784c308992a6e00f801d233a1b440389271061a29766088354949303a41d44a35a9d61c22139c64104e5236e46d815d02da376a4e6cec302ba3cf2074c38101d11abeb3086ae81d3007c074801d0e124e0c4e6813702720bd24e6c60f0a3210044bb94ea938f3bdc76e866d1dd921b6302962081d303a400e838110d925fe03483b690db145c28a95e30102223c35e93a681d301dc00e801f111e1af407481a50e1221b480e8a1905e503a600e801f139a01dc28b8809034e03a42ebd2cb0e1116ee4bf8b5a8b4358040ee42a7803a24441628398819f03bc8368069007d007e00f85a10556033c00e8301054e02c2253c297221d0a9e927853e803f033c00e85150a2e129c4e3801f0a2a1684067801d0ae614fc41386ed0c7e181c162860d0cbe0c0496a94190162175c1cc90b90b760a9c1498392943f3ed40b08f38938f007406789c70b4127361c081a88b43033c00e86ef003a1682499c4bd0977470429f401f803e007406785170a2a129e4998300803f007428a80cf0da2007c25e89c7139a129c25295e109761a5a4e6c01d003e12f44e5c6d113361a5a4e3c53f1307271c376401f803a1454067801f130516beb3884a512a511e66f38e110cda380a067c0cf0b5e252c155847892f701ac03385188b5f16bc06786d1055600744a587690f66272c37489cd0ae6197ca7984bd12f640fc97049cd803a033c4e6968925c127364e580cf0ed20aac4bd8353016125c64b88e9a939714fc2d7c0cf12960aac23c85ae938f1814ad445af8b5e007406791df0ed227165548983917a058c49d49719d8619b475a4953843624ee7f48f910cda3ff2499c0ef1b2a00fa482c26129d90e661cc8e3b030a3b3a3d9c5910b1e4cdc4cd4479803a4b8a1eec7b312090e660bf817d1c59033e1cc80cf27e6015c1ee40cf819e1b4400e851508f257841ee84bb8d2a244425689432666019436082ed09750f7636892dd003a033c16285ad23be0e6418683dc92530b4485b8354889f0d5498592810b22113a48fc15d1d3619b476149059e52057475847b382e2058c73f4399803a1b442d782c90c7e0e62318ceb502ba3cba2d7c01d0b5b14fc2d0c21b1d7e057479c4479819e15ca227c99b045217a21d4c01d2bc10e8e45e815d1d6909ee0ae8e9a819f0e0406783a284eb09ec13a8c0d1ee50e8e00e87090c1e185430286d106820e6696e86ea868342641aa40cf8682033c1c085170a2a233c35e82f287273a6c0ae8f088683033c35e801d00ee0e04436816983ce458a067c01d111d024e79a817d1ddd01c657584bd098624ec34b404b82e205dc0b18e7c803f250c067401d923e012c00f801d0cbe431c0aa404b803a197c02586d101261c3c15580710ed2105c31e853d00c6187c90283a280e3012c049870f12960aac48f801f003a0d040b4840925c2508c3be85ef0272287c31b87b30cbe1b441c980710b4216b21c9d08f2c520bda1a0c65f058a252430b847e82d3012c00e801f0f66024c0b4829d8dce0c020b4c04b003a007c3d98093089e012c00e801f0f66024c3878a7d12960aac48f81692b1e1f7c09c83a882d3018c00e801f01261c3c155891f2a1e197c3688a5d211e0324305802b072659e40b44093803e012c625804b053a0d54049871b0a2a0d0496a83008683012c14e801d003e1ecc1cc40938e360074031865f0a2a012c368829d01260d042518399240a4b421ccc35506010d061aa894306010a7600e801f29ed024e499801d003e012c3d98092839b14ac318401f803e007402586d1053a11940e6870f05562b5ca21863d0a7a0a862288063256d0a7600f801d123e0554381865f0da2073414e86e70dc60a840a9943b0c32405a150c0911222516a14ed44902a9073648f801f02aa4fd44b88b2c803f012c0e68405003e4b5414e871b0a7a2b5a14ec7030da20d0200fc1cd080a0074238846908ca1c0c32f804b0da2018c14e871b05562b5c28c863d026e187c902801f05420efc55442a1ab1e46a45628b48853b018c0e68405003a11c448f87030cbe012c36886b70a2e1aec38793fd12a60a7448282d0853b24c414e82a9054608fc11d80530f42132c9bf84ba853b2ae4149c3991535073602589290e360aac0e68d4d0a7a02c418041cd803a24a438d804b14fa0aac381891f0cbe1b4403182c5039a04e44e69647126a0f9c03591e708020bec25b91d920ae0b9c372829303ee2d1415087a085271c6c8ec87030cbe1b448478ac51789073600e89290e36247c03182c5009629f415587030cbe1b441498aa925c218dc4b58983039a11e42d7829d0b85260e84789311572292454d496b882e438a149c01d1252247c03182c5009629f415587030cbe1b4414981cd08f2563c53e8a350e35073603182a9054608fc02981cc85271c6c381865f0da20a4c23c908f2b1e18dc5cc429392622ae46228293153524161809363120a54a248fd4910039117622e8dbb02e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14407f84eb076e05644d08241089e099c05481d1195224ea5d3c1b117330c9c52e4b979726022c286850b0a1e12cc5a784e7089e2974133825b015205340e8844a97272d3c4b542c181b202f48a482c08973383475f8e6d1de212e4418417982f23e42074c0c501d23de25afc19f26192d3e598819b032a0bd25a4c50d0e312d1607693108b5f1b3c1a885ae89c7120457884e296631434590d5790e312bc630b860f090916be2d7815895d71b4c61c4ae592ae29942a38990918b16ec15c88c495bf49ec0e7943c95bb0a046ef4ad787461d7a51acfed22663e524bfcc350a66305a0bccde702f23a6a474cab3056e2c32467c06326fe28d426586930745074680e88cf249207444bf48cb919623a45594ab584ce40ec03b81e8931f263c7b083911f3d262e5fa929b174e30ba490c5930b22185c307967a886b2f045d985591761092e37286cf28324fcc21a824b04b62484826898a948f291c7944aa982e205746774a5b8a7214b458148f385720af452d42cd859a0b2c040404b91e62aa402581611d012aa60b788f391e6012c75148f38096057478b48f191e223cc0b88e8291e323c479a4a9b8c4a56da523cf030cda3cda2ddca470b7529c6a348bd2946b018c220843b0ebe132c3499404904314b4410477f8efe4a0207ac0f502da05c46ff49eb874653820f1c1e325d12756311862910ed024e049818303123b2a4e5c0ed23ad166e2cd817d03063bd225dd2871c1a057c79c43fb88a218740e88418803f1024a6585e4803b0fec09b801d003e1b44385870725fe183c97c43fb803a007c1fd91af156a12ec1fd801d003e46bc07782d700d2145c28a803e9383102489149bb831a0624716444b92e205c449d43fb803a007c88f84bb0e0e183c22586d1138211644dd83fa88b310fc25243fb803a007c88f84bb011247f41fd91af08960e6422c89ff13d6271615c839288b3116431849c1803e0074383860f0976112c36882a71377022ca6c49a188b239947ed417782e205da4b5d2132b55259e3178a4288533f442148e10926737340b68e789253038c4d0486d82e605bc6e547b3938253ec76d45d787de0fac7e5459b9d9e062479d44bb803a007c383859b0da212ea2cdc01f003a1c1c30786d125ba24a4383444b803e007496d43a9880a112a067d28102a9032619f834306762a0a00fc01f003a033c06483a9033a51c44a587b32bc10ea600f80c90116033c00e83a90b3615cc15592b502aa1d7c9cb865f2175166e0cf911b25c10ea600f80c90116033c00e83a904ee0aac25e94431396596412f82e68753175c064801f00c60ea4911859b080a4b4c32f877d8efa53822cdc59b0e0a175c1d49223019e007c2b9921d09060f9c09c82e28efb190482881548b37033c1d491a9003a175c00f940309fe446c51a83ad0eb6290c2cd8ffd0b0a3fba2ebc0cf003e00740cf9383075228d40318b928753033c00f82ab256a032600f83a9003a033c0ce80910556032485b815487530ea4067801f003a1b444a585d715521024970877d0c72446c32c945b1811175e067801d003e0ea42eb815514e2101428c813923522b748f2940310da1d6c1938379156a26ec526896690db290c357ce1102da3b0a2ebc3a9019e4e0c00e856f05561abcad443a9803e0ea49c2801f0752055400e896a88f311e40b6897087530ea400e92548753007c00e819f26ae0cae10d853f2b5505de0bb8ea6819f007c1d4801d019e101496996710cbe1c244a1843f0da2018c4a1844125a20caca8543a9803e21b42eb83a910db033c00e801f0da215bc0cf84a50e1212ee30792b70d2e12f443640cf938a24cc067801f0da212ec04592790ebe4ccca1d44bb803e24cc4e2801d2bc248744ea808b0da249e425e84bb02aa15cca1d80a9216e4e345e3891093ab007c3688063287624cc4e292788f53124424b87a893773e6c1cb89d492671b4403889bb138a007c00e86d102aa0c9c54d89330ddd2a6e0aa8327184129f65988b5e9377033c35e89bb003d29260b68de6938b033c00f819f0d7a26eea0182f48b5f0b24a1d40cf8b5e033c00f85d786ea05522d7c3a9019f033c00f819f0b5e007404587090c1e1b442eb943b146a0c5c0ac45d78e12183c5c945af819e007c00e819f0bad033e00f89bb011600740cf87090c1e1b44067943b297614fc9328158819f067c38486050dd651648ba8517019e16ba4ddc01f003a067c4b5c7090c1e1b4496e896a92ef380c0b68eb492d7007400f819f0e1224a630286eb043656aa48fcf2d1c72116c793483784c224a2153c2a71d7e058c743460d82ba05bc78e43a38c82096c30f438f882e51b20d0c8bd123e0e8a0c8c25b25dd03a61c78f64803f06444bd82ab003e03a42b984170cbe1b4441b840515ba146409b81a1087e4dfc22080630c1a254625b8104834320dc00f80e90ae6064436882ab082e197c00e81a0906f06444a58a49003e03a42b9801d0da220dc3d9891112d606440748573003a29244a587b3122225dc0748191003e15cc00e89508f671b4497b8a59052e1eca4b5cab5259229f24a8c96b138920de074819112960aac00f8573082e007456282d9106e2aa41df9564906f22f40af84788c1b4b44a029205046a0eaa162d62f2981064600f80e90ae600740c884a3082e197c36882c5087e110403194050c3e) (ReplayFast.packedGroup 6 0x27048d48967145e19d4b3f917680930abc27f804911221f4417a40358a2600d21dac3d70cb612220cbc007080a276408880710ad608040d84111800e101496c89d9082e044438b8569010a0b4486f83548223001c20289d901e62ef485e807108aa4b642678197022214344e091a9243a06ec14d4311a35226ec521921d05373bdc5118f3c832f001c20289d901e62ef485e807125b215ac0cb820188da4fc20cbc0070a1a27048d4856b0356596455b86ae82230a5c8ad847327ee515a07fc62528a60f32038c007080a4b644ec841709ca13a427580710d9e18f408e80ff04c2467437380cf05d503fe168829b205d01c6003813700a21d7410f84eb0b821e3c20292d913b201c4a0f871701fe143480e844b021903fe003840513b201c4a0f871709d613a496c84172c760b44130896b000e101496c89d9082e13ac274963b05a20984131813700a21d7410f85c10f1e10e42d386af0a1a2ada07bc7d11a9635946d4803f0b4a2be2038c4eb09d2001c20292d913b2105c03882d1010a04741c286d3125d021636893e50e021762038c297205d012631286df108621143fe87250ce616243238a40803f191c3228a4e800f065c003850d1a990066202851300321b02003c197000e007c4cd840525aa31ca00fc197000e130c30385910a1a007a006c31104fe0a0c7214007832e14346a68197000e14340428071098603dc259840925aa133c006817b009103de95a94bb00ee09ac13385ab2491012694084c30116108c0ac9521133203dc07f8cab19aa36446ba80e30222012409283ed0e9a1d443b290f7076a08042cb924880e3065c003850d09664a042eb8197098614f4038835524322efa235c6090c361132042c08508d5113e2848da480e312cc204853d089e2b1430d807088d7001c20481970a1a236c96a84b308d6175eb23853e88d7143c25984090a7a113c13380a9203a17bc03480fa87df407492443b18b02233447d412781da4fb2083c7a52a45037e49588ad031228aa006c08b0019034e0698cf3031a31f2069c17f0306324a006c78329b1001e0cb850d01be0214093800d094a11549f680ed01a605ec261840525aa133c0838949000d041e0cb80df010a049c006853f0dd21b3c252856b08aa4fb407680d302f6130c20292d5099e1d3c0d88327020e001a006c0df032e021409391a902f6133c08e840525aa24cc0068012824f12cc067812683df13a45a7892e824f037c202819725aa021446d410d83762732083c46b2b2d037e06f811d01be05ec267808512e2271c07cc0f9024620c43a68745020d037e0cb84b30a1a353406781a0810b14346a68196800f037c0038de71efa3dec0428e4e81bf38447ee8fd1010a39c2003c0370bae084c00a80070252372c7568e1f010b049c04292f50171001e004872f000e1c8439d87b10172049c72e40a39bf605b475640159d5e05b46fe401394923a6a006d2d50d5e038c092804925aa10e401b842304261df46e58ead07de1cb439587210ed61cdc3b2874b021a003400980150146037c1d88247056e3a3c2e3905703de3a4a3bec125009220c40b68751286e37ea3a7d3ed094a03b42b581aa8e7b453424041978e7a065a160c4e9099e03c49698943088211c422a841708de1df41608cf719aa1d3c64c4b459b3e05d463a49bb937659d2238c47116892c863c19352886703fc93c424b88aa108c26791a9249606ec1254197964210cc0cb82a70897139406744338866065c2868b21178a112c153896b0f064ad49ad84d8978f02bc4b54bc589664c0c590819708662f140aa832708964aec17a4bc596420a9a511c74f1ce110ce590819714461014153878312d610cc96989eb08d611bc9f84a23880a288a5dfc5e524924b1c10e90bc9447250c4b5473d8a1a065c2c8858f0bca06ec95c45098a1256c439e8a228fc31a6495447678c8e1d9a11dc23b0fc12ef610c90a0974f1b2cabb48598c522162212c62708492bc6312963494330dc45de495d82464bc2488c91115e12356094895c8bc7178c0f14217842e28622b3c8d50acd2e5e325951c806b101401a400b8076002a5c9c6272a8d128632784a0825b039c0964b4f99ee060c6d24aa9955232d2598ced5030a390a56bce450316061c712493f9eaa3e52467c183031a38d21afd5b10e7a24fa07dc2290101018607d806106ca0d7c5954467aa1a3dd2160d40515ad065e16084671642065a233cb21168a03b49f6847308ce233c4b54b2180c61434259903d0e310b06160850d1642065e286850b0966065c22591cf25764d6c8ef93030436367a4f9ccbf02e2367a160c4b305824dfc26542c18a1a2c844b5424b9fba0ebc7e841978496065c153424b98360b0428687190ada142c25986cf0996018c598808927e6092c32f89f2937b0d4c9f949538ada1c1a3a4c56b090213ac0d542c1832e0baa0e8c1a909d206ba0cbc197172630449f94197969e2e4c0cb919d0dd609aca5d419783a215ac5c9850d0a162d3c0cb92b51286254c24083d709b1065e5a7850d0a16143c2599303082e1d242f2844b09664c0c20b87490bca15ac22a817b01e25384467824708d630fc9f88081032e080416083f9239a2932160cf971ce23f144de82c083a32e4c0e88b9685830a0c1604b97982252ea0e8c50b17264b4c5cb84b3011614342878b4f174e)) (q (ReplayFast.packedGroup 6 0x1c622a9d1952405139e273855281931f1c0648a6706962ca22cbc5970afe16047ef45358af614d22d2c19f03324c322d0c5510a9a2d8211ac2350065165e7f285871fe1154e7f9857f1ff5139e2bd84e68a6b160c2c28fe08a27571c5c7834b14f51446adf8b8a8a1f54040cf94fe89cf160c7fa44e38a5a2e0a269c533183d12e6ade8b1f091f0d0c5c7447d8a662d0223dcb7516f62e445c784778a66445223ac4f1169911c668c95f0811f4fcc057947b011e1212227c46b08a6565a225c105076d0f6e592814716fd0f5e5bd8533171d0f4e05383b6876b3cec0b18ffa87632a8c2988a8a87532f042988c1e871b2f040508ab286d33e0c7ad827f1f7906ee29685371769007e0dd8369003d082e109820b040a3cfa1bbc37704fe0a0c6d5437795ba36ba1b5c94f1d220a0470c436586ca3a0c0af8dc686cb05b40ae8dd680bb45cc02e43118e362052165cb4717160d7461e42c194fa14ac29a8b5885373f0c1c68fa4852f0a5c0c381851cad0a5e770818b1c510a4620083a8851f06e4435424b809e015424041ef9cd605fc79a41e38e1e42da0e8c37d261906ee4fc836713e1069e0d385490aa62f5a0d3ca310a8a28820cbc37f2619046636f86d70db904361ac962a82170df438940f7a1561b7441d90db200a4092075c3570e25030e8fc87f0812b02541ae836715a902565928361158500d642685da803f0dac561401996a6294c1b28b14800f001c00f8591000a1f641d680190a1a270401a809505920b44abd80c30dce2eb4482858f0b2206ec4c940c385924b3a04ac60f0b1e164438d8953037657c201ac005075a163c2c887192be2344401a4019803e001c20289d900324f9404a86e700c50256003840513b2006460d93e48033001c20292d9003e1f640cb810b000a0eb42c785910e2e369c6888019006b2edc9dd40198216163c2c88019006a015469289b4809308c40eb401f933e007a015c65d2b2d007e003802b0a161434259850f0e36043400f804f012a492c024847d08ee144c07b4049800e143c285801f009e12cc06180490a26519a024c02b000e143c285801f012a492c075804f021a143438d80c30092046423a847b01ee0a4422741198a1a1c6c0038119276e241425d41198a1a1c6c261824b0a7d007e015850d0e36001c0618049003e139c08c83b512d50466286871b098614fc46b89c10495007e086802b0a1a1c6c9f280070186115402482af099e18bc24084eb07ae270400f81191ffe0a6c7f7965922ee160490987e109a50466003850d09020f5c4e0862f148616848d4853f01090436015850d0e36143c28580070186046414b80e118c2025416881e32496043208cc02b00920464273891526a50466015850d0e36001c06184550092133c90e848109d60f5c4e083110a2103de075804f24de2894a3b82d1012a098c07b85d8819b0f4c01940c380560124003856b019a1cf448e80eb018e030c16b82d10156086411390bd0232078c0b2853f010a086c4e88ffc82cb105c56240cd800e00ac2b5804906ee033407580c701c231845de82d1044e42f428681e30e3605941d8892d13a23cf208cc0eb009e0b02066c00706ee00ac2b580490e92033408c93530a7e2d12066c7170da2138a015c0070a16143c0d381ef034e00ac27480070a1a1c6c2598049019a1d6c067871b03a215dc3848837259503360d3921d034e00ac27480070a1a1c6c0248399019a0746482848f02c90336286871b0056001c0d380490aee20dc066896a834f00ac27380070a1a1c6c287850b0ada074402780eb27a2069c3e9809511be0d0410f82cb0b82098c25c41d1805605ec27384e9000e143438d8049099e0f6c22581d108e214fc10d828e88e312cc965928106aa098c562861b2b2d0f6e01580070a1a1c6c0cf837707b60a621bbc2612d020ddc1aa43db8056067c286871b009212ec066c4b3098611ac34b402b8a1e142c00380cd005607be02784a727a246d4238402b819a001c286871b0056596490e870b0c5e1424100402b819a143438d802b0e1618bc2cb402b800e143438d8511019a001c286871b0a1e142c02484cf0b4a03bc13093632ca65a044eb802b044e46bcb0483db03de268418845a5a5961c1c0f789bb0b2f1424239c8cd1e750336003850f0966142c239804f01d6033407091b32c82144e166928106a90336003850f0a1611cc286871b00920334288c905053112e607b866528e503369e880eb009e12e41a08261158a0b3420d80cc897303ac14b82d12d0212e406644738a1a1c6c00395312cb225ac0039531009214fc08cd659096611cc0d8928102320d540ac84b988362b12239d659184e2b1430d935288e3443c227c2cd068107be2bb892f03de113a225d65903a108961128976876b596415342c18a22144c01f42998a7e12ea147ce6d1fb23fa422d84b8844b1604100cec102da383a042d2070b0a15ec7f640718c4a42541e64049800e10144ec92d9082e01c4024863d010a507c0cbcb492339021636780f3177a044416b82d1044a09541a880850bb20e149f7846f161206aa088c28f0532187a024c071000e10144ec80f309160cdc088941f0e2e065c100854109c211c43ad80490a4e0b0406784ba8403065c003840513b204440388337040210144ec941f0e2e4b6420b848b055e13fc3ad83b50a1a) (ReplayFast.packedGroup 6 0xdec38586bb131d03165c5957d160e4d342be8b46817f14cc1a494f50fda42bc88b88452a6e1e045a3863b185100fe01f86cf018a03bc05f81d703da4d0431e8417043e0b4406390e5035e24cc088421f84c20baa0f6c1ed29da0baa0f6d2bf120a0baa0ebc0ef0a2a00fc29e84bd03da591a05fc1d7018a00fc05f821e83af031401f80bf01de1b3c0eb832b0c7a105c150432b83ae03bc28a803f018a4b6419592bf0e8e1bc2195c0ef0a2a031496c824b007e0d4c16890e5018e0f5420e41d781de145401f80c50a7a4b6419581d7249e1bb43a3c2d10c1643920ebc0ef0a2a031401f853d25b2092c21a81ed098612f43a6913f027a145c36786e903ae0b4433192812b2d075e19b862706a20b3412e84750e96485cad695370462192c4c591170b1621540eb8bf3155e307a195c6bb0dce0b8a170c3610e8d03be01f80c511560b841b280ef11e21b3c29e84bd01620b2434b42e1817e22ac10fc555040102feb2c80ef26824ad201fc0c50e2e02fc17085170a2a16bc89f874d1156087c89e893b06921b5c19584bb0156008401f432b855e149c19580ff09161f4249dc647136200fa195c5150a2e10fc125803e85c314fc10d84bb120a287a10fc0f301de12ec3e8853e817f031438b85170a2a0b8405f821f03ea2cec01f421f818a14541708717017e0cac4b580c50a2a0b8438b80bf0a2e12f40629281115e087c8b147d1882e059487282d08657145417085170e2e59640bb965928c2092c174808086271c5c95a832a817f03cc077832b259602fa170c71713b222ac18982012cb251fc07787d105c1230e1aa81db05c922b65ba8b910ac62d922aace090dce0bc64b388c285374dc480d8886818b0bc42aa80c5233a0a6c27f8365283206bc0d581090e560bb449f472b96ea2e445bd8b5b0d4e12c44a9826e8aab0a6c062874d227e0bc48ce86cf0e56145425e88ab03da1a5a178c6bb018a0a6c45688f10a7a149c1788b7517222dec5c5855516b522b614d80c50d9e22b429e88ab0e9a44fc0318ab9126a0ae446fd2c90e9522b614d80c50e9a44fc35d82f10e5507b630b860f124207b497e472b95720bac15c94190e96132e1be81ae85e31b3c25e86e71a521a5a062c29b0e2e0a9c14d84cb0b5e22ac3a6913f0e2e1cac35e8393057203143a580c70cc606ac178960b12691cae455874d227e1c5c28a8517235206844c592d5094627348c687990b8e50244ca830e8b5f1c5c23944cb8e2e14fc46f837d0e550c4e02788ac853716bc14d8313233a52ec25fc201126a004a189c5af290e0a6e2d783130a260a6c7b789351f6d0a6e18985af184e0d5426584bd096a12fc4b5872b29c2510c9f994eb017e22aca0d830d05350c4e189823712760cb246fc8df129e44fc4c9874c92770d34189472b91be086c8e6913e89970c9ca6a8aea862716bc18984cb02ef05dc3958fb489970c4c2d784cb227e22ac23a853f06763dbc6ae8d5b25922662265cfb702de3b02189c5af0a2a0c4c4b5808b0996056452e80230d7a0c3c054893a862716bc28a851712ea080429f88ab02ca128c457831303c20b924bac26722c516be2d793cb069e1c5a49ad13f11960af43a645af8b5e4f2c38b86cf0a2e24d435d86e50dce2c240319163256e168c82b45af8e2e1b3c164863f287625d419b86e70b5e099470495f3227e22ac331899991da264e15c874a8b5f022c2d749758c7e0b2436781592be6022c5ee496782e605bc6e346d78c1a3a9a265c6d7087e4dfc5ce84ca92a7471c87848ed980230f43a688ec86ef22ac6008c3d18763064afd86a721dd0dae1b5816d06ed24ee46f821b0a7e24ec3a6494f8a7e086c7c8428785060a1c7a549338c1e07b4244492f98161e5a495cb1f17220d9c567491d8f424a0214dcf9513420a6c5b2489f96ea2e445bd889f16b523b65a38c1920d22c1a46fc53f04363fea466c5332bed22b602a89a11281220e5868b9106b22d3241bd291186d20c622d8be0902b1a7460a47f192ea26a44b0899d13621ca4b3647e183ba2744a1747d98c4a49fa3e9cc1f028e2d323e3d5fb0e611cde60c85311775160e39b85790b051ec62dd8b6b091a2d723cbc78f2501131e3d084c68f1f1ee484c41d5949a2e540ea8ba08efb1a54262475980fa1d623b5c2270d89160e2c18f8c8ecb1d940c089a48ecb3c840c58e3682fb05f45098ecd031e3b1a1cbc62524710e561cb8efd072a3bea1cbc3971e151d767db83971f2905f60c0817d1dc516862d08b790a962dc23a8cfc3030e3bd239fcbfd182a1cfc5dc474f947e14cc516438987aa0e223a6d03118791d2e4768b0c8e931c447db4745896209ba39fc4b111051cf639e834b068629b239ecab1067e2d2a390caf51616445457d44d389a6310a389c6a3180d093e1278bc084af1e5c39f400381e6095a000d2d700021c8439d8003252913de078871328f5095e27b82570e27481495e45858b0a1c4a2c1c5831f111cde7c6857f1f0d1cae0bb816f1d7d1c4e4d685831eae0a0473046d781e24ad217cc0792c89007e0fe82f88033007c00c443b8ebe10ec01494748d67161c798469b8d361aca1d8caad15462a745458647081e0ec48f04597a0ae3ea229ac5350b2d19962a68ba88c1322940cf94488bb314dc2968b588baf55ac10745c1867248540af82888b57191cafb45a7a4b6))) (q (q (ReplayFast.packedGroup 6 0x3f5c1f7840525aa11a428c87cf026e230c22543ef8ae20d5429f8417158a23fc1f3813914b90e2610f88ed0cf24a14616421f8fa6134c10f42d5843e0b5460280c518750b5634f869924e6403c41d90d9200a57e460c421f980e310c60f927309624ca2055c03f0e2202ac153803f03ba02ac10f874d227a11d431288ab227e0aac4bd813d038e0c4cb43841707121d2a10fc7111ff603be0b88ec0815700fc38881dd129605ec29f80ab01de1b5c2398355227e1d3489e8475203e49244c585d10b3e0b546d38da911bd03be01f80ab0a4e1c440ee813d043e101496a8519040204dcb3180ee843f00fc055853f082e149c38881dd0556252c87288ed05ae03bc3a48a3506aa102480f85ee81df44fc23a874b06b244f423a874b0d3203ba055c53f0e220aac4a588ab06ee4c44100874908e6022c055919707de28d20b2c16f2c1900fe27f803f0a82059400e856f043e1c3c198d45918022f8460c8b07082212c4195837b22361c2461886050d520f24375852710050cae5c58b470afa051c166c23106b242d210fc03f02ca15bc00e8c0117c2306461d8b8b069214ccb2690af108a1e0461487e9100a087c3a342a1879230c210fd1a923fe17148208c3082cb0cc40b28b91065600fc2a0821f15660a842b88609180e307c2588b91156630f415e83450d9e07d45a6822f0fa610749a0863d0fb20bac55c86631bd50a86603853d183e2f04258826f0fd21fb43b891172ae62c34936824f969a1f4ca99421f8a2a145c198816517221b3c0fa8c07065600fc2a082a12caa4afc61e821f0ae2307c3e98ab9049e12c415c8793161a42bc96483a90a3d0a8628a85171722301c2a0853d0ae2307c5e084b104de1fb488b83cb049f26c45a687d3067654dc1668b0c82cb059428b83311886301c195803f0a8230f41278ab3069615c460f84d30bc60bac40a84b1156618944d8809d0d8e105c1508c2f0f02210c41d877121b6225c1284815855e41f447446c7813a2acc3638bc129da4664207907d0cf61ad458645e39886307c26984b10bc5093e19583cb02ca0cc4603832b007e0bac28a85171886150412784d31029093e61e8515049e250c02583dd04c22ae433687d3054e1adc79b416586620cac0b2883f06020d5425e81f5250120fe0b2809d0662310c55986330696149c603803f0a8230f429f8447086e15c460f84b10bc61d0458688e9045a09443b6877121b6210c08c45e3983e2d343e991f32d71059625e833103ea4a042938331188600fc41f853f169a0d0c28a8517180e26c42a085710fa6307c0b284b10946147c04090af0bc621143c08c2e907f0cc462185270a2a145c603803f0a8214fc40acb4d068626c405487d3183e020425885e30a3e30bc85788450f011a0649595ad2b7116b635386a517fd14464ab8510853b0a741754331865616b41988337007e15049a090cb095315f432384a88c5b2c7c19f8a7a8afb2d1c19d8b8a89531f4419d8b3d168212a43a243318b5a00fc2be83310a7a1822198c57d0b5a00fc195854106e60cc493684ff07621ed43e8862d102a2ec457a86810a62403240ac6a7096245a4428884f109a1dec3ea90a921e209bc0848ae103520d840598c408c5b2fcc353862c86630d4419847d196f62dd45ad872b8a6220fa2bec5ad007e15c419585410e5614f420b93410afa0df43e847f18e3e2a743938aa28afb13fc3e888e72c0a042440a87f1180215f45a347f18c8e227c59e87f114d9227e1ae968d10a2213c42687710faa406438f8a9d15461a9c878481597162dec5ba864722d21a9c86147d191da24ec3ec821f15720ae45608afb121a2bd2395c9330c8e00fc2a087d107621cac1ab968d10a221343b890a920321d1438f889e8e5713fc01f854112661f441d8872b02120cac473893e8e572054395493f86561f441d88933007e150427f82d112ae24ec40a810903525064213489f96f6051c44f4745967a2cbc3a28b4092772dec5ba8b1f20d22b3a499cc0118322d1c39b82cb2469205632387f11762109459e47f18d4e1bd4427884d0faa406487884dd16821a3499047d991da0b444ab8ab88fa316b43b3c35324b516b601f87d10e2e00fc19585410fe21b5c2d683730da60f2c1a086190f721a5a2d6c32b0e2e1b5c01f85410fe215c428a851706aa16b480f8767180a2e3c60e890d16951d9e33c82cd86fa0b3233cc8ed0fb219e43538767167a0d9c57a42cd818e0b323ecc8ed0f6a1894877881526a91f46289850f09711ed632392688e8f0e5c36f470b86ba4df437d462d97662a8c57d94ab2b9e55ca170cb4116962cf4560853305c1055e0ab95d7180a30748348b0a82af0c545bd8b7507ae24ac0ab457d921a3062166c663059a48fa20ecc1f0752147cac98bc0865700fc0cf8a6085430efc3da41118c8e2fcc602811103db2fcc2998c048223189486e40c58d4e191cafb86f50fb2307205fd1a9168500fe01f80bf003a300460c80c524d62d1a062c111187614cc5c583492afa2c1c1ac8231028e0c84062903703af155c5f040bf807e007405f8c0081df08c431640bf827a2e2c0888c3b069255f458380ef18320b442588533017e03145dd8be10aae593481b90af2a6e21145a3878106f630a4915870a82231c3c96d40ef827a2e2cabe8b070692306429980c517c2155c81b9537168e) (ReplayFast.packedGroup 6 0x1dc418680ef110e051c5bd88ed043e1fc41a991ba843f213480c88510ffa221c0a38b7b2b223052102cc1712fe47ea073caa31766407c60a40aba63a1c8202dc01f00b602ac6218b4d0686039c61b837d187a19146218b0d261e2e440ee82b90267172c4cb40e786fa310c61e8b4d06ae2c3411880e7185e0a840ee869909fa307a073c9af135605ec2e98b908157016c1ab80ab168e2cf45a586470d4e4214426872308fa0f3490683370e7a2d0c0f382e68157016c1ab80ab187630143539087109a42a45c78727183902ae0558c0105220d0c0558377133a0f5447640ab8686016c1ab862501fa0df457a8abf0d4e1ffc41d405b815607740ab805b180e26ac4d78b4d188630f434c862506861b6c4218841100a1ff43f7821f186e172c32296152a9653e4aa285b10cde1ac45f381eb040a0abc09983c501ce57143c392b11619087e02d8c43169a0d0c05581dd043e0b5402d88ab13620f5216ac05b188602ac0ee8699169a0d0c61e86250db620ec8168b0d0fa654dc5c8405b85aa016c6008c3b168e0a46814864d0522306202dc2d50156077402d8b4b1646172c1c38b1e840f189434c86472d8a4d544218841100a1fbc195405b85aa02ac0ee815700b6301461a84b90b9620b45f2853b2bf2214440287fd2a9620ac0f583c305c22c2c33180c7291e571430e82af0906122c33a405b85aa02ac0ee81570d3218941a186db1086210440287fd0fde0cc44ad895f17fe172caa2954b29f220ac98f86b1040e04cc1f4805a86630d0c34c86250db621043f78843100a191c9aa91ef17120cae2e5882b09a21ac216ac2d5133a30ec5a3834311da0f541bb42d58156077416a8b4b0972189432384750e610b5605581dd05aa12e46028157227657e442787d50fde0b845859003296654ec1e1867d0212137a170d02b18390b5605581dd06861894323873101fa055c34c91ef05aa196caac83d50e950b563128647115a1cc2150c5dd10bd0a460a388cc81570c3438b801f0d8500fe6218b9f17cd007e00f803f12f602ac3ed877e815702ac00e8c01007e007c60c84b103ba1a8c15584ff027a0a442a094030ade2f8420885250fce1f5426d83c3079230c432c85c30b7a1e545964291803e00fc055801d05223064600837b055653fca21949125b62f842ab8554803f02ac00e82a10ade2f84600803f03ba1a8c2a084ff052230642588b47028e104429287e70faa136c1e48c31078619642e182ab0b7a1e54878810906560cc45838703003d0a86055801d168e00fc14882a11832051c16a83810156007401f829118323004155894b03ba06b40d792e705b204dc9f9880925c230c428c83650802155c01c8be1274657942888f0685ab007460c8b47028e15f41c0801d03ba06b4973813725c230c428c840100724e8c1a98f1a854300fc0ee80ab003a3004351813d038e3064a488c01096213fc5f0941b0822155c292832b0fce2c1c3ea84db20060a82148c2910156007401f81dd180230ec60c8aad0d3214cc0b2d2371076436cb268164852302ac16a837b052208dc84c42d58156007401f81dd02f32d1c60c814702f10b3e1c48c1c85230b840a7803f12f61fac055837b0556252c0ee966b0a820674a0182fb05ea04e43ca9549250214643ef958f288612f43d082911b7e0f9410d82cf05aa1084132828315c22c2c8d28afa8713155c5f243179682155c599431396f6155c5b242e1827a02ac00e803f02f2077216ad44b17e630140f68af5153a2ffc34c9237045a18cca974179980230ec5a38c190d320d0c29984b102f20e7428f8bbb215e21143c096b91852407c55641798aae0596a488be082af1a7c38940ef8d02220a055c0ab007e0aac077815702ca595438c919d016212ea0b2c0ef007e02ac155894b0a7a1c6493280b102c9055e01f80ab01de21f4077803f01560aac4a5853d256a055c932816585b212fc009857120fa1442077c03f055602ac07783372682055c0b240ef807e02ac077815711b6467415594870161055e01f871881df00fc05582ab0e32467495a81570a8215c40cf819d12d60aac38c919d256a1da409e86cf098625dc106907f0dd20b2c0bc80ef0b4505e638c894b03ba13fc9248179178230bc2e8842882f3191c94287d10e7e4a645a1415785561c648ce92b50e320aac4a5948705b212fa077c91125c2196cacb40ab81de0cdc05590e10a2503be01f871102ae0a9c0ab803f03ba0aac38880ab01de15c42a0894b0a4e14fc16a8417125a111c3a082d707260f2c2884157807e07741558711015603bc2a0813d05aa149c4b5850f288503be01f871101de0a9c01f82ab0e2202ac2d788ab129614fc20b815721ca10f43a041578e9a44fc16b89c50e9503be01f81dd0e2204f40ab80ef05a9055e01f81dd12f60aac38880ab06261fac4a5874d227a1a64b6288430ffa055c170893505b2510c0bc42e18e9a44f431288ab227e1b4c38882ab129642ec964865b05ae1d2c97082b92b1a46a41fc8f9082af00fc4bd87eb062d02ae01f871107120a9c01f81dd0e2212e40558541043e15c44bd813d038e0b541eb821b082e055c33183d525c225fcb3c91a9274623fc6d38fb91b5227ac4a2415782ae0b821c4c03f03ba1c4425c80ab0ae21504155897b09fe149c29f84bd05aa04f436b83550c82407c1c480c70466)) (q (ReplayFast.packedGroup 6 0x42426e84df0a060f1a0f8c2b900b6204c5cb862301cd07b65c58b1f16f62d9425881470c92104429287e90fda016c88b8b5b0d9214f40e5d3e314f505e629995bb018d059618f952a818f051c29980c10bea148202ec00300ba0dec06381dd02f2300461d8c190d3214cca7f8165155905e6063805d02f2072c001837b186a53fc5588c050da252443ed869717ca1c6c5c78311096a0f2415e83e11ef9072e0bc80c703ba000c02e86250d320deca4881cb2bfe1b6c29983370696550c55141cb8d32210c42088050fde54641034179818e000c02e837b2bb5036eab48318818f000c02e837b1052434436887db0d2e1e84a4981cb22c50176001805d1696036c0ee8c1d028e30ec602838129222f9406387e9100a5854aed8c3481b7000c25c8b4b183a051c60283812922524c5f280c701b607ac0fe87e9147a30d2060c6db1076436c0a385330a42147c300868d0f15017602e81dd0d32000c0bc8343167a2d1c5a0862506b603020bcc1f103ba1a641c0949102f2189436d884310761f2440290db2cd61c6c88d81ec840f189434c829117fe0d6c5ef405d800612e402e81f1967a2d1c5a08625103e0306a488b3280bb12e4001801f0da20e04a4893c929264c3418688290b8a07ac084811703e21984a8783e503fa15040cc81a3040e1a5c25787a1047e0aa4157805d180230645f08c31028e1ae41e4864f0b690176312805d10861ff4060867080bb1b7c10d805d0c72159a103cdf70f56537c13082e283e307c45838c190c062e2a0f8c625043207c415c83592b1a192c8469074818f081c06340db840e036a0f6c5410516512c5f981ed028e45ba145c62505160d6c60b83c9208248a418e85c5182a46a45d9428b97aa32a41fb421996ea2dec40f8b64840f0b3c6024205862e2cf20f8caf515f6207c574412b86262dd206dcc05169630745858b8f17ca051c258841105990306324864517bd02ae3258645160901b61ac80da807f0d9c14d4003800600fc1a7934100d900fe05580030182134c01f8ab3297e2c341168c43069618cc61e88e9079a210c3b88251013a04aa01fc0ab180e000c03680c109a6053c0a6813d183e12c46218ab3069618cc21189b102f630f41e6803f103e210c41d8417102a1dc43bd87fd21b607c428f86010bf2150412886730ce2027c24583f30936171487287cd07722c3439c8837283a196c14581eb0b7d04ae5598b0d17220acc38b82d1231503060558c4300da301c00186d3046e190431d834d29ca30bc5868c1f09a62e44315869d06921b84421883b0ffa436cb268be7209a30f43288c3680db02ac0018c3d00da2e44a778ab3071a0d1415e834f29ca593c095406d8156000c1d48c1f187a2f04603853f01822acc1c68b910e2e0af403640c1988612c461e8627046e2e44417883b21b60304a7a412b85a23782088c34f2681031e6028c1d13462f92060c13d219d02ae00180ab069e4d04060800301560d3ca72851105a21ed4b2787d107620d146f0812b01421a9c21a8ae11ed60d848048f6705fa057c0cf8394818b538c17d40c1815653bc00140ab80061b4c00f828d015630046028961153a0d2c5f981ed079a03dc4218bcd0ee21ff40608af5297e41f4063840d027a086408894d305b2150403c83d523261202060cc05153a0d2c6008625056e08b442c82510b8a04ac42f91a903ba2ff4a578b7481571a9c14680ab187640c4556863306963064258853323f22122055c28d0006007c055926d29ce04f419b87172486077423d8205227a307455880c5252e0af4314852710320304a7c897e840b1a9c34c8207070e556c10240ab80060a341b9801f0a260b54ae0871705a2490c7bc81dd06c202aa16acb8f0c8e1a9c5bd913f21dd0a36b498002849f0d241e640ab81562c2a077c33b121902e640d90190ede1c7a02dc627068d000e001801f00b62d3423a8b1f167a2d04353817b168e191c37a8851109a20143fe90a90e8a4d048ce83370e3202e407785d714d903be29e8b4d167a1b3c16492c9166603bc0608b2281df48a441691db168502e65a686a70c8e2c7c37a884d2152213c3ea88510ffa1dec25888eb11de2b0407782b912120cd40e081570c0217d42088415051a560cac689370171055e6fa851c8007000c02d8719233a055c6038b910fa6307c5e084b129ea1fa43f68771222e093ca438ab282af016c0018719233a07740ab948707620cfc11789330c8e1f44212933b17650a8636685fe85232fcc60b961517a9087e57d8af515d2051c4d140c1a0064b044c283d507fa44841ec400380b6000c19b833b26822e4489f84a88007016c367801f043e26c40fa8c3d17224f2434b85c5095e12dc25a87d3183e0a84586837d29264c340fb81fd006630dca1280c1047e0a444e486630f4a0664154809b000623fa150c64b057254dc3c887930ffa42bc338885929ea188c5598bc1203e30ba148cc07183e12c45f388ab082241048a18524843f087c1be801f2792524c2e281eb03fa16b41488b7517fe0d74407429185220b2c1ae8647171216cc83b884f106a2dea148c291101e243c60b429197162e244069086843f016c00f87b501de4f242e2829118022dd457a8231043e1bdc84388190b5a56342ee862317f90a4607787b50d4e421442690a9043e2b3c3938afa843f213480c90a910a2) (q (ReplayFast.packedGroup 6 0x32fc0b68c748303062c0c08e3a89bf161c7fb44dda8060aac003875b1415136e38c88da89a7163c2c885e50e32369c268cd19098b07140ea40c5818a0bd2232c46508de0ec204cc09902a512fe21e8431076112e69118482895307743ad8a3b147e2a6c52044a19192286c0dc81c50925126e4728f328927051c501447d8e2a0f5200cc577259241341c285e508ea068400c4459887e116223dc6ff17850f5636b860d07a91166078845908de53ca23aceab02ba3c8a234c58504e9112e388896a888b1c4446d4435a85a05840b78e7a87a70f4c29f4429800e0072210c7a107950bfe03182fe883b27e45188a5113e22884522823108221d4a20dc74f081714b429c8a3288034d6446d43f9a8c20fde436820c87df161c70283d982da3ae21eac1611d0d0f2e1df84c88793161caf48f32878f3a6c0b88f90878b32fc0ae8cf6877312cc28584f88753011c1d443b18da6569a1d4c28323790dde1bb832a873b23045d040cd84960334240439584c21fe43b59652871b161c75b815d1e610e2631f863d29750e1ea1d952686ef1604178402b8b2200aa1adcf1102ba3a7a195c9db06550d1e2c38f1486630cc45f743358e2e1b9c9a0431785920c5a198c16102de39fa195cea102da37b218fc7b10b762e2a18ece1702ba38c218cd3d520b613b20ddc1bb0e6d0c5e11b863f17ba2fac30f43138e862572188cb0115ce2bfc579836d15f90bfe22284cc83231b44382819f0322236a037c06f06b249d4ac542e186a24d0216ac631297625da167c4a51f550b3624887e285530adc07f42a18a5a593214dc6e71e690a4634f869909250a364c88b7e85170d4438c86ec8093192c024426f8a72138a128c52d0b5508fe2f083bc843f47ac224841b074a01e43af4175843e05d40b18dce843f3c0c0af8de484331e8c547420785662a7a102c69924e61b6c2998633154907f61a5881e83f708bca83876d21b640b481a41f18c5208bc0a3831b0a62103c05088d083db103c454833f01cd03be2ac80ee83830cec19f8a7883630adc56541a38c520adc116825082d70df4a9f413b8ca60cec09d4157827a0ae41ac95370f2240b43bd879b20ca1be41cd413b882215740a3810881cf19ec0734117836206bc08b95268227044c185813a828b52943d041438d4e14cc2ac84b10bf504ae1149336821b26141ea4109a5325aac38540f7a55a0d74021901320c60592073c6890d061a2c150852281570d2405540db867654f2055c53301ed01760fe9492803f1aa4a4996912619000e001805d003e0dec0559356817f0f9402d40ab8006017400f80ab06f65122055c37b0dce4d8402dc37b0fb6434494088290f41007e001949100b6017400186d1003e0e040558c01167a2fcc5ff8bcd0d9a051c2c68645082204ac0ee85cb017e2bd43308b750676036c7d38a9c81b70b2431f961906a6565c2f28f1a817f0e040868b748157000c02e805b07021b4400f810901561984a8783e51072150438781dd0d4602fc06d8b4716462ccc32285cb0792585420884a120ee01bc40e853d26624f8c53640db896207743518541028e039c5f08c3108220f2429287e90fce20143ea80da81cf051c19d84b103ba150407384110c9214943f487ed100a445cb0a86c915560b2431f95972c320d4c2f289b31e35039e0a3854117be19142e580e70fd220143fe954b266207ac54b82fb04664da2073c9410a3e1494293875708161df4262863d0c3e08fc3d040bf9832305c5ea82910c8a172c1e4880720ee1f2c40e831d26622ecc99f8aa28157039c0558b4716462b045998205082202fc0ee961509aa200403790a926820cdc0a240bf882212c438786bf017e1714a9a40ab81ce0cec0a3812b03ba02ac2588b0717c20d6411885572a2502ae055810d160a2ba42ab96152286087a073cb411832305c5ea8afb06b20ae409581dd2c2a200483b90190ede207438f86ad20ce039a095c70f24850426084883916f62e2c58f8b65171204ac38784b1028e10440ee852522865852084cb7b17162c7c5b28b8902562b3c25880ab028e10441e482310a4a1fa43e48805174e1184335904080b7000c02d8c01167a2fcca488bcd0c92000c5ba8591070204340848af4821b0cec1ac82312a7a0ae4a8d405b80065244001838100b502fe3a2851d0a4e46da02dc05d00064b9c2a086590b22007c0f6805b017e0426a4d9003074e40f202dc3370afa0cec59993410e8a2cbc02d87e8817f1b4432c92e70a82446c38781dd03da042405f8ac1160e2ba410f81470c9210443f487ed00b6445c57086c90a7a4f8c52f40bf89621964973854122361c3c0ee81ed20661644368810d05fa41740a18b471666192c15c946305ea0bcc25a81a303f605140cc80330fd21ff402d8b2f0a7a02fcb258fd713aa19c20a2c41109621b2c3a2964d0a7a592c9f1852502d62d0c536858b0d69050e0a38359046254f485a87910bea10445f082b9172d0436258810d0f221fa4a9e814516650436351810d0fce1fb43f791172a7a2d1c599805b165e14f40a1410d896209bc08681458822055a0a1c0bf0d36592c5a140bf8b8a174405f410d96662f845d58359102614f49f18a9682131a8c5a08c1912de25cc5ea8afb0c920d6415c823128c612bca8d9537021a05140a182db03e21e7c3eb839b12120bf417f81c105ea) (ReplayFast.packedGroup 6 0x3ee09489ce81bb04c428340bf8a9a154449c40af98f6057463b40a98c321c0c84c8a5c814f0a045984095867e07ea03fc06b00ca12b203dc1552566405a004c0090c1e025426980730592029c05486e7058e1c2403d89a72ca501ee2c785910bca266c5d082ed000a0eb44ac8d4900fe01ec08740a98b1e16442f284d12571029e0048073069e02549d98056812b002426980730592025405387f905a20e2c9bd40a7812a0b7c00480730592163c2c885e509a6183c05386e70e1204a402b89bd058e0b144cd95a9000a0eb42c78d111489029e0318008812b00249c5800900e6163c2c885e5012a1b9c9b681d51b4d0256004807311ee4e5417a40738b1e164438d84d12be101be092812f198d00c634b84ef05e9002603980090d9e44a2004c06f009e00c40048073012a1c0c05386e70f2e0d52053c07300de4fcc01882ea80df4d4c004806f069e1c6a037c06f0006002403983550dca1b9c01880950dfe1c0cacd856f2bc64be405384f71bd655c4a02821f0ebe0edc155964b07ca0f7417f81cf08d20e342968310814f00240188073053a0d5204ac719001101be004807306aa1b9437380310aea1bfc17584f72ae250143af922321c601e403282ab05f215cc22484c707422b7c241403180620d3c00486e508f61c6201bca4113ee0d7450240318e360026039800927e6029a004c0370152047401b80a9001201cc04a8031069e4674057856f000606940bd82a711b611d4374890528f655c41c9849b05aa1984462806f07b502be15580b111b5025601b80a9034a002403980af069e46742b882a711b611d43748905016251ecab8839300f201dc331865b14ca17b40d08094815f00dc05481a500a2002403983550682185430e87b9015e15c420081371292505424140af80e60d5401b80092b960a62054c009006e02bc0d48073233a02a2057d353006e000c004807311b602c4a3d82ab07920b52054c37306a900e60a0813f163900de01b8039137a029a01cc037233a4d4c01b834f01f600240398337014e02bc058947b004e01d4155811f073215cc32f95710dd2154c01c89691475029e00488da80b728345008501140900e64fb8a2d142a07ec4f1403781f600c6004807324e20d5200ac2932aa6282a004c073014e002401880152976110c2239443055601e4a7094bb233a132461387fb2236000c26c94cb038a075401b40318ada2c8200ac00900e600541a7919d02aa15bc00184a505aa071418f40158012029c0398355184e14fc88d8505033a06642b780bf00b62cb4929903d05a200c418584c11252004c1f0845328f2005410986ae801301cc004803901474674a5d4039a6a60024053857101f6000c374834f014607144bb80030a4e0fbc26184bd28c64b8401c81d50d5d028e2379596801303ec053807306aa14fc19480092886538422192ef088e01e403b84ed000615c4155865b0bda532c161803789be3fba004c0a70a7e002482c918726b60efc2f284450d5d002605380fb033a14fc03983550ae2051400482d1134e0b641c780791432464a004c5710a7e06640ce819f006e2354009897701ba1154211800902260bd416f8309154e407405486af08f2084c9174037802625dc06e841708aa108c00484c312964b2c01b844d0146120c31c83ed07ce492409086af08f212720a2c43d08c903ee9a98574814f03ec039896b2cb2510ca708839078e1444053855281f701cc0c08355028a25aca2194e123d203ea0c0c6eb071225aa0a2c12900e60cdc2a0835512d64fccb2c944329c20f1c0a280e9239a16a4254875b0815051619b854109ba154c0ee8a7b0a222e445c78b8b0c5241ec33187c68253067c90e40fb8466000a00ac4230872505446a80a309e60052054c5e505f217bc3c4840711ad029e82c82aa80e70d4c38d800a803309bc1eb400b80e609ac130825b00161b4412a8353069a0cdc00c853f014e0644977866114b20e1caf181a914ba0bbc0a2869680331b4422c815525ee14fc977901f0c861c1432c86610cbe179423a81a103021072005c00b04aa0d4c039853f08860f14276835300160f1412a853f003201cc001843f0c621a5c25e83c88033002c12a835300e6096c1358261069a14fc21f901f078a0062005c2550a4e0d4c039826704c20d3404581550a7e51840ac819f033a110c0548b9d203e26dc011885714ba132409c83e7001641641dc8007197e34dc64c8d651b2203ec3cc820b02520e441d983a8801704e41f389b7048e000c2b8894b0a32508cb0e88d7122a51041f181c503aa3b0c7a383d11f2e04a400543bb99ee058c6cf425580e60d341539527020627cc34b42338556154a039c96b00e60d4c11988db0a7e407c2b68003033e446c2f284c50d5d08ce1a6815511b501ce225807304aa098c1a9834d09b6138c0aa853f04660eec30995968777407c271861f089a0eeca3e86af058615c49ad844583aa07143f042c38ad6196c2628002846703cc21884390c3e11bc2b89311230d01ce1a98445069a112c0aa819d12520d4c0048199033e14fc83f84e300e608cc16f82f4846725dc009901f0c82091c5898271154e113456282330776235417294a10d5e11e410983f3012a0b0c8a9835916a501ce1a9853f069a10c421c8073175e11bc2b884eda0b2461a039c0732a41112e1a9844a89c7))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c286930e8397079c9204165abf60774075c0eb028e1e3437d884d215240640b282af17c9059642d814703962d9454b833b27c6149c0b241cb916a04ec29381ca808b15b42b5836d023a2e445f38c1f082226ac4d781dd261a0c341be9135161a07ac0228c430a6601b461e4045a61a0d5c18685410d9e0c440fa84af0d8a171461e804520861de455990a923964f8a1b6c3a90d5615b412d87150012357419d848e855f04ec5c7423b904e493c43b40b3857a0f1454a83c929220af454582b914ae0f1454a83c9016604f4a5f8a692af60ecc543823b15262b8c19e8403151102ce15e82b914ae0f1454a83c92af60ecc1c18661055e0db4534907b20fa2a240598a87096219242ab84110a4a1fa43e4846309222a2a1b6c3d104770af415c8a57078a2a541e4957b07660e0c45382af2a1e524441c8541150e1c3c5448a8b08221244548836d09aa21dc546823b25e50f4615e82b914ae0f1454a83c92af60ecc5498ae3067a52445438a8908062a2a1e4c2bd036e27821e2c2bd079229a41e283b30572295c19d8a8902761f94543966513c10f261e281cf07650f1615e81c5099e06dc00189e087730d0c81b822f2d720c8c857934287672d5c0e28bb087631c3c93243af8e1e521a10cc31f118a144410c848d15320acc57643a98d9e096a11cc719290d08d635391690ab212c488e4183847208d20bfc1831c3a05fc7414183831a060c70943a38f8605f60be8b850aca2dca1d0cfc303123b921c8c2c9261905f62b0855b16f104a60be818f02510aa632582a8871f0b0c361428d851a2644aa8438d8f46261c10c438b8c4e18d453f4389828223d21c3c3f907a9000600084be80630004018400b8002002a19cc00107610c76000891c86230004b234309800213da181c001089d0bfe00083a2819f000406742f98002565a177c00117850b560008924859300049fe42c5800257ca161c0010b510b060008566855700046f542a58002548214cc00121750a3e000945a85130004874426f80024b22135c0012809099e000943a84b700049a9425580024bda119c00124f5088600092f8843f0004977421180021eb2105c001230107ee000905c83eb000482c41f18002187a0f6c13d297d07868f4800283ab050418141cf80024cf20d8c63b14fd069e31286990181069631d814483431884b24885881830d0c060419b828e07b20c9c0012079064618094190639061601c849313e906062b0869f0d32403ca514145828a0d244f3414593be0d2c507413f908a483492c8b9b15aa51345ca40f7828e03da09bc213238904be1a18c32825723cc0d88a76825305f40c18a131d8d0486090818f0ec904863b28183031a38ca08fc0010d2d043e0009280820f0cfc0f840fb89fe160a07bc33d01ed02be1258106808b192c02240a986720a22043c4990f5101ce298881680df014c108406d867a01b2031ca710095017e37f8ac6808b0d6483240058a5a1dd2000c06300be043c022800100de2f2c002406f85ce017e02f804580de01cc0228c7280e700042388da30b02363a037c07300de0b24000858f0b22179400282e680e70004039406f8002002202fc0011a99001600282e280af0b0429740458d2a354201fc8a31231009e2b9837b0ae1001600283ad0c0e165411094748023303c147890a8003000400889c3010e3372008c0630b22164c022850d2cf20cdc30786170022015c09e80271846017c373870703ea153c001834f0a9a151c45584f117ee58ec352803f15e5017e00880271846015c022850d0c1e017c35b806f00064c9429f84230b22164cb3c80050b1e07d44c5854d0aa2151c1d78bf917ee171c6bf406fa43a1c342a7405f8022009c61180570b22164c022850d2cf2183c30b85950e0e22ac2a784892c7606540cd80c4804f004402b812914c20112008c5910b26011428696790002165413b82c70042009c16483d2800301142868005075a185c303801113864dec22687730022017c611804512420004001860f0e0e07142d04011808a163c2ca80a9011601bc00840a9808a017c49080010c1e3374090801111561aec3bb870f14b9017e022850d00020114307805f1386015c07d8129033a047a02fc001008a183c2c7859500be022c0ce819f122215c4384806f8d760b8c55a82e480bf0004022858f19ba004435d82e504ce165a008c10f111d0006022850d00be011430785910b2a248400089c326f6015c61193f5116607d4383870d0d761b9c61382e503c22fa2000c04500be24842c885932cf2043c30780cb01521aec0578193000207d4387870d1732004403b8c03288500462c8859517d100069ce806f002200141d691311166361c6a28d7b1b423244668845b042a061400040af808a017c49080cb0b22164cb3c80af08be04842a7801d034e2f82090d3b1196d02a602f80450c1e1c1c09081f480bf011402f80fb0a1a02a207dc005075a185c30389c326f611343b940a9808a017c05481550ae615d4488870329fe4fca054c05f01521c3c2ba40a999ba011402f86bb01521c5a02fc10f26ba183c02f89c301f6015a02fc10f0d82011402f804502aa15cc2ba90b72772244202fccdd0ff2017c488857280bf183c30c86912772017c17782ed0549048649088b31b45047e48887090ae1044e1119336821f01142c785910255) (ReplayFast.packedGroup 6 0xc00582d70a72287a170c06b00ce019403494fd082e0aa402a80532066197ca4888850bd20bfc4fd80370816212a122c055009e1c5c38190fa82eb029c0328021004a013c028806b0d9e05d40d584ab00fe105c237863d03e214f49f1824482eb0194035939b055221ac4448065004201a49f1875f05b2217415e817485af277447c80051301092e0a383b8814f029c027805103560aa4435888900ca008403495010ebe217416c82bd084d029e1b980a706ae0aa4033806500d201ac44a886b05522224323854109165a3442887fd2106540442e40a785520194034837b03921c0c444886105ae029a01fc24b007d02fe05f8288856714cc43c42a982f6303c0dc890a8513000c01b424586fa0912061c0c30b1109ee1d485748497226445882b311a5081e029805107020bea0e4c3790391048e2b4856d10e5029e029804f00a2048c1038013014e21aa124c375105107260e488b70511091e02a804f097215ca0adc051009e0154240887301be008c010831502b5085626b8fd28423014c028820f861a0bda103c06500d209e415c827a84071924b1241dd8a8a45620ded5b31f6d069e1688a65002506865bb820715ed0636460812b051a06340cd8a4a81f703ec7c3857b1f11066e460812b056e29cc1464191aa0e2094b11418d851a09340594163882e058a0bcc04f00aa092c87d807e82c719040f84149873a03ba0a1c639299504ce2a183c8822b0d2c15441098a8e1fa442882490a3904060db80f7838a00da077c2d1002503ae28b82c881732c7c3f28b9081533c640b78e82812b00dc36780b902aa02541a9948701524e5417182c30602095449840a986a61b3c1d482e306160c04164825501bd025601b80b902aa232407b80a9066e07740db8a1b14f6025429e8b8b0852592c5c385d10342543c5674095806e06dc5bd8a7b143623240aa8b5b014214c403680950c8603ac2af8b650e0e023c3738dd4815300dc9a080ef01523c6207bc0370a8200249a081b7143603ac53d8b5b012a2dea077c1b70c5903ae01b81b7143629ec5ad8b7b17162e34050853100da1fa433386690f821ff45c940b9869e55fc9a080b905a21444b27845c817349941a792ed0c7e53fca809179042102a60c68190806f00dc2a08a3b145a02a44fb80b903ba03ac0d38a3e81d700dc05c8009015227dc5168a3b11021b3c9a0825b142a289c2ba8573020e064c32f89e3096e12d4927863f03061c0c0f88101083e258a05cca2d017203ac293841b0a621c3c8db8a1481d7281405c80a9119227dc51680370a8203ac387883913de036c3c990af171a467450a40eb815227dc502833b119228b401b8541147628fc312882f02f220ec33e95a4817328ec5208647015223244fb8a2d006e1504502833b02121c2c3008687267502a6369825b140a02a451680370a8228ec4408a270aea12c41ba80b90e1e28fc20d8625105e20ec86d851f027a24ba05cc375006e220400481930f72405a054c0370152073c2ba40a986ea073caf0409f8a1a007201bc037140901b6298819a806f027c50e806d006e278c51680a92b2a073cb2a8a41144e149cb3940a9945a027c50e806d147628fc1a48625103e073c513409f806e278c0368a3b29ee290404f8647144e28b40a1872b147e0b8450a409f839e01b60368a4113ee027c07b8a3e813f27dc03686cf148228b4077825b144d01b64fb803713c6543c4f781f5144e28b406d8793222e42bc423831b00da4cfc50a406d947e0d7451d4037822a27dc51d8629057a091c01b950f00da27bc16881dd06b202e4a7c8a2d02aa23240a48f04806f04544fb822f068a28ec31482bd048e21fc43d8a41006e04cc3238425015202e43ce8a39013e083c33982030736171410a848b07e61e440de92c10ef63aa44f782d1070a5412036c11513ee28ec43f887b2a1e27bc0758359147e01b40b1922c826728ec4fb8a41006e42fc80d8202822b04540998a3b057a091c16880130e2e1c641a7925a826704cc2438a38826728ec08a8a410c8e1b4c1a282bd048e45f451f87170266004c0ee85e706e249341c8435d8836093a08ac115299228fa08ad0df13de28ec36a83450c52106c12788430ee21ff411592b12c0e074c50a901d146e171c51c865925ce0d5c08a4261862212f492140f7883603dc516420386ba170202ec37f00b905c60e7854e8247387c091816f1ca9048e0298e43078e0e4c72882df1c7a080c0288e2d1c3e048c033806b00d20194a7e826100260084056842300aa397c07181711cda50842798e5c878f36d40b68e1e8727014402982fd05ed09ee16b801380260e4c13d92790206033a13dc27b1e120f8476e81991f2a0f1c00994611f0a160408e800287c305ec1898e9a87af096c00143d384ce549a1e8c5c91c550d7e1af8508864b383c2bf8e06822b08b415b8b96800b051c00281150d0a1a34857880b0c0217e419243c9828e14b49c743c59fe200247d743b386ca4874178436d8b96171c5a8433da3060b22157c05109f507d62598192839712bc0c9416589c20072075c70f061a490c8c4801c808b15ac022836d03ba15040b295fb01d505962a0856d0ad60db4022816516f6306460a835d2d1a213439183a9183a0cf434e96c482cb07740b28b7b18320d74b468851109a40643b88b7b18320d7438f8aa30396)) (q (ReplayFast.packedGroup 6 0x6d60a1807d00ea46a431c83bf26be17b4040819b0a2e0cd43614143877e18e48d4935f039656849f9819b0a7a407420b81df036a0b7c0a1807907fa1784a2184830cbe11f20a1c3bf0c7246a49af81cb2b42009405280b10d7a050a0e5c407094600920dac3bf0c7256849f991a9036a0ff42f0848100120b8a0dac3bf0c72568480e81df26be009405281a9807e047a0cdc639077e4d7c8d4841708a243e4078840729fa17b428b84cc832f00dc501852b141d041e4d382d880db1b9c1c74031861a00c202ec6d106fe01741c881692321010602081f72a1e19841b8926d0da6064c0cb826727b6429c01985e7012d01260a385310716103c024833f14aa01b4532949506ce1a2433d86830d165452036c049067e29fc52a831501920cdc1c58423039608ec38785110752066a024c04900da06d43258647020e19243228adb02562b240d48ad2836b0124036822f0142103c1c58531028e245c4898ad50caa0ac415a8657050a29945b5832129221e449cc8a0b0f8206d4216842f22ad0126298840f028e039c1c58a7f009229520e5c2310c96103c29881470b16072c43840db81b61cd4af34245a33a14f41df85cd0e3108ae1ba8055202d089ea3192c12006115c08683a72931085632f829884231c5c0d3420786ea07ca0fcc4b7023d07ce053810e83d71fa4428909d0a3d074e2a38561006d072624886a50aa259da0dbc70f012904662958118835705042998922835315a408d41a39582071455d415184ce05420c8c1b7006d060e91981e72022089c1364179a51a080a0bac4550a8a0b3a030c06122aa28420b0d031184a150c609415b8c2a1c0480b41598a52103c24a892682af085c3864123851a03ba07fc70f28b103f6a6d815281b71954b4c40cd846e0d44199400b8016060a05fc00b166d02c60058420815b002c18e40a780161e3a040c00b061d01fe00594c480d7002c1d5406980160eda033c00b05a9019600581f880bf002c3dd405580161ee2029c00b0f6d014600587a6809f002c20c403f80161e82019c00b0065009600580808047002c3dc810e8043231c7bf4011918e3e0a006d50f2906003438d838129260c342f982e4801b520ca87870f001a0044a4894c900420b444c68023004a29ac59c8b33068a00fa012c70f067600945778ae9007f172c7c98f6d093e10a42bc8f8a804b0cec1c086450e1e08c41ac951b1eee036c2e58bd880470044387800d292200844c682d109b20ab438784d9264a008c37384290a6a017c08e828880471c3c2f2863709b21bc429e80b108b90086a6493e306a600842f292190982064a010d49124660e040108abd16722cd41b686a10c461ab43d7881c8043191401081c515d1008619d835902ae0d6a008d4c90022524458c401180160034322870f29222db45b291070702543c0c985cb159208c40088a750c520cfc15b88590322207440d8b5520ee1dbcaa581a3045607ac04e81d305e614f425b83fb203a0bf41d68d6916cd0046a488b6d0b961a841c08b6506a658645b386230f5e2074433934116a90036a488bdf038a2da2005c023009e0154005801109020aa4029800d05520a24011800d004a152c010801d007d008e0118025801a0aa414481c51201008e011800d05520a240278055001600442408050804701944e9800d05520a24011802480cb00341549097109a42a40328289054225f2032c563004b0034154806700d60a24012803e80a7081c4394051838a23f201fc011001601540278051092208541e84023809e015400580110902003415480bf12da152c4aa40218552081c44440118022008c0cf8021001a0aa4144800b00ce01ac10885190012126c0b08fb08047008c0538010804b084428c40238022143c034806500460b4c010803f0025008e008800d00a607242068570804305d41038011804200443818828804300342ba82a9001a0a248198885004200944394021801a0aa414480650016222401180210cbe091c0a980ad10de125462640258552003443a8889001601540f940118aea00362e7800b0552019c032805500460084027805100d201ac0068011206625e401281592b362224446888510f2218c2e58147123e048c0ad40258492004638c800d801601540118021004a013c0068009019a0abc00389a112990036006806700ca01a403588af07a900368f48010801700341d482a9001617ac144400b801601fc053c06700ca013c028806900d622bc0d4407f8016003403f853d28910036154806700ca01a4035800d014e222445780fc814f003405380230042056407ec00b2bc5029e032806b09560034053800b09160aa40338053009e01a4448889510c60acc3128647068603f407f86fd10c1029e154949102f215a444480371122218c43c88750c4a04cc8319312801b01fc032806b0956122c154800d0392524432f88891122218420d8299022a2172006c0650016014c02780690e2e53fc16c82a30026003445188d28017019c032806900d6002c25580a7033e05e4457832703561c5c0bbc38702ed06ae032806900fe01ac0058067115e0c9c9a0417584221c62053d17900170084005827702ea019403584ab00fe091446d400b80ce05d4053835700ca0084027805100d201ac255807f048a12ec1dd94fd285609bc90c82e1070a06ac2b582110a82) (ReplayFast.packedGroup 6 0xea400d8003011e15d42a7811711e2017c08b83a90036000c047854f0aea02a406688c8822f0ea400d8003011e18fc145815480bf0d4437388e280374f8c00d802f897a0c4200dc22d03c64cfc11a801b2832045c99f801b0c7e0d4ca3594870d9e08e437f826b0351006e0178079045a521c1a9863f0d9e0a740e3823b06ee0ffc94f82c500be006c11c402f846a08b4a438353053a071c11d837704724cfc1a9863f25ce4b640c1802f00bd08ee11694870c7e08e437f82ee805f00bc11d929e846b078c1a994870702169a116d4ef03c5058e32f816281ef03dc02542158e32004a050c0a1152e071453a420d8e1e0212104c2b70345078e0dc805a83b31c640ca41d3820201340dc8b7a8037198491d801a80c30324030418f831e1d42021c6dd0dbe19f433f85f700860c8a0d2c1a10025027e04f820c832f00345b541598cc241ea0a2c00d15d904e6233818f0316392a092c1390d7a508a007c04700761cb439787630e76003c0ec411b89ca047a08ac1c500990426296814705363cea07bc301087e0cc2061cf13297637b204fc2871c8209fc72540738cca2dcc2a38b7880d71874121824100d501861aa819480b703dc026ca0b00b613fc501886500e600dc04f8061140200742588a110aea191c8b486a7046a213c42687d5215243c48d889fd0a7a467412287190d6e281c296851d01863fe420981250b8e17540264061813e016c039803700c227fc27f8a030a1a001c506934113fa189c2078529092a40842c48a110fea15a43e0826d085a02741b2409f80b601cc01b806113fe280c2a0809f0a1a12cc003811b141a4d0450489fd0b9619142ec8627081e1254433881d103641dc3f790a90f7e1c74216867d02be53d2039c06113fe016c27f8a0f00e6150404f850d023628340cb91111411027e00e83a280e7283c501853300c227fc02d8a03022a20ec8028073013e143450895f5140101ce507805b141a1c6c1488a1127ca0072030c05b09fe280c01b854500c228042868a0d00e6283c0cb883c80e7016c0308a01000e143401b84911406151432484ff268227f431385290412162433b81590fe9018601b8a0300b6133c00e8a110a5a59ca02dc07300b6283c501886910ca00dc0cb8115108620ec42287c90ffa436c802872501ba27fc0848a110c8e45a42ed81d31402440c50481cf21ae018206ec625082219242a28af10922080cb26846308c2162410980d907d6037208ac197141e18940d286de8213197c02d8197006e283c50190db021207d4500854323624e444fe818521be0a644f489df05a20a4c45c81148213436c02d8197006e280c2b48a01272204f4103818480e7016c355871b006e078c41d810921b6210c3e08a0f0d321894501822d0a8200240608073032a27d44fe8145042a07d42b9422d80b61aac38d803703c620ec08488430ffa283c312883323fa122c50485cb2c65078e50786990c4a280c29986d882132844501900503a657e202dc6cf00b6042429e89fd04b600dc5018a010962150c8d887bd215e277c429966f075e2842084c05b03c6280c01b810913fa46743878a110752280412888a503090426501805b006e14b4313840f010a12543878a110c8e042439587c11402478c215405b83c608b40c2824713fa14f450180370a5a3cc41d4805a848f28345018037049a0ea4500422d941a091c1168248848f078c103871883c7280c1258a1104da28040f18a0d045a06dc02d82470a5a09344fe853d26820cdc1e2422d940646744fe824d006d078e501826d140212c40aa813d07621c3c0f189df233a27a414982d10c5227f4a5d864b045a103c29880a118b621c2136c1cf02a9092e09e86cf1406096c5008251006d09260e78a00834b483450381a513f5091e01b8543140508ee9a083c08463090c05641cba1c208c411b81cb04e6550c38b875d00ae4332118d54302e1021e2208086845708ac5eb854317a108ae2a5854517f107a68d483bf0c72438c228840725a506ee115810e824f1a9c25891f910761b7c2f885f523c102568ff8074811f06f404a40858dd61814377808f010a0024383408fa36e4f8c8ef888f0452458c0f48029178d02163778009010a4f8c09381bb06fa023a0ddc2d1034e004c28885371ff6151c1464127810a46dc9f1808f06fa0b441c68012811f1bac30286ef069e46dc9f1815509760ed4047835e810b06ec8ef93e3113646dc3778009024e139c0428007273106ee36786ef069e096c0018155054d021627387690109049e8ef93e30dde46dc37586050c16226c00484e7010a1da40938405229a4bf2059c1bb0a6e02cc2ec420d9ea63dd41408e5881cb161c07241a182560682006c17b001907e6b328294800b151c00241f78a66092a0c0c5330301072e369831681cf17f407341bd83ea000a0dac6d303f1021e078843a809b013404340c78686031a0cdc5150a2e00920cac195036a05ec0cd8de2836b065476f83131d4d066e6ae8255041906560da81cb033635741ea8195037a0a22072c13101ca0fc20e5cd5d04b506560ca825507ed06d60cd8fb70b0205dc7d6419b87aa0fdc0cc84328287013cab24075a3520efc03a869309921b4c0cd853d0eaa30aa03ac19b0a7a18e41df935f2352407420b814300fa01d40ef85ed0102145c05882e3036a197c0f8824306a9))) (q (q (ReplayFast.packedGroup 6 0x340e88154805f00ec0178044808f14f425240458dce490c006402b800a1b3c015403ba4b6003200bc005019a0552006c00502aa005c38c803b001a033201dc01b0145003600b8719001a002401d8201233a01140e28ba5000e01ca022c0170e3200340048005007608042a3822500361c640918009038e05541e781f9094900ee00680170e320024002815500364674a5d80cd0e3208048ce801b0d9e20cc885821504b6007a01cc57f07b1007e00d807311960af40b04017801a00240028155002e1b9c96d4017811e00340048005005a055404281170dca005c214801f0036524436780f51c1208acabd826705a201fc10c89b8803f005c002815529224c44a078192802f003404286e5000a05540478009022e00b49928e090036524429a8aa101f64b1c25280850c26198438087610a360a341b585450289003600d8039008a0034168866100c6001436786e305f10036002801f08ba4d04002815500725244047801f027a1b3c00680171742011c01d84a5003602cc10c828d071a068406187e30141011e00d9491094a55ec10c832a801b00140aa801b007252442528045011e007c023856d2af6003410c828d0a8a38040b98174808f00140aa801b0072023c367818d0077198401d82a4808b00140aa8983007100ee1c180968073001400f871907ed007e00d94bb2a4e467c08181930e310016002801f00360c041749652803f001401c801f00360b44367808505d61b9438c8661055500e6002803905d651fc8b14039800a007e373818311b500160028013003e1b9c55c401f800a10d200bc01b001f29bc592833f14fd0016007822d000a078c007822d000a071460c8191037a0192002c01b27e61b3c59283db14fe2dfc5c5833f0a5a005c0428f171c6a4e640028357050606bc56a80090e1e2e944108227205100160428b8b16fe14b400d8a7f067e001478f8ba50e06042200bcb2500360f6c9f982c7002e14f4024401781c6006c53f833f1226245c5c58279002e3cbc47d849b032a06fc004812d0d56143479e8125060a3c3a00bc2791226245c5c586e71e260d1c9cc81bf025a3c6c35b84090e32566cabd8946801f00ec0078185002e007c2938039028e2c7c0b580e7001e006c116801f0076005c0c293f306fa06bc130800900b21bb201cc01b045a007c163803b001e005c01c818527e61b3c58e81c1008a065405480090995011600d8a790c520aec0e08b7b1206241c29380450b8a039c1c180ff292255ec0d78b8116c62dcc2a085010fb9011637380e3037e01143368491092e50a472940458dce0cc200fc03b001e005c0c2822d003e021400d822d27e600ec0078185002e02e4387810b0d9e051c5338b2b0c520114184947b01e2198c32e92d3055a2c6459183bd16220722022c03b001e0614042810b003608b49f98017028e299c15f82bb11c22374296827902ba06fc022873b0e66386a022c72f092e0f7200bc01b051a051c1048a66801f00ec00d822d27e601b40bd80bb008a0214085852d1c6a03640df800f017a29540d188bb05760cfc78b80171e5202742c080091e69005e314801b27e638d402386cf09160c24078937f0c861d7c792801701061e4405b87fd0e764e7c337400f837e006c9f98e3501b202140bd86cf04f202e404e830928f603c49bf866309563c9415692c707c6021c79b8ef904261664007409d948e3ca435b86b2808b02ec116803b00da006c9f9809d0a4e0b1c022810b0dce02fc06d80e7034a55ec19f801d068e3c4a073c6e70b4d036e29386e7017e042c00d8a670c5205ac59586470a8e07ac06d87c10cda590c073416b81fe5244abd8b2716320b3458d40db8036299c31486470a8e094446c81eb16362c5c3fe9635163215ac41140bf8216038c0bd801b017a29540d188bb117e0aec19f80be817b042c00d82b714ce06945428ae501b5011600d822d27e60b1c07180bb007601b40bd8e3b1e5e22f40228511092202f458782b70506524453380051509011671d80e302f609e405e8b1f000601140d940bd9e5e23ec24d81bf092202f439d878507aa002435586bd060e3a7205dc22d007601b40bd801b27e60a3453c890712062dec58e81c104f20aec15f801f058e02fc3738e3b01763cba05fcf131c6202ee0df8491092e4a2200fc01b16f64fcc367808501721c3c5c28647061a0df4113953902d6047c0fd81af16fa01cc5b984af0ae2007c33183c3061202fa05cc08501761c62036c01b27e6286c0e9804d00361b3c0dc8a7b0a220cfc05c81b703ea1984047801d010a0e640ca806d0e0d039e29e8b168077040415e81c5007502ee1c18059035e0024378403b803614445518a6d037a06a200bc047067e051c073822f00364fcc04e8be306460d5c0c5868d05ba0b6c0268871035e105420884130a8202ec28f873b0fd2005c3b8803b04a5012600d828d00922592116c29d11b5078e0e28b46827707140de40658676006c0a381c5000614440d482bd045e30f416583210276445c5f0885500ca583a0d4c00300362acc09d9665152d069600d8a790a5a29fc3879491150229d416681f514ed0426a4881090a8a065a085c01b037a000c288810b0e31060e00d919d29d9045e36783d28213051c0848f18819b1b3c1eb402185a20692008c0110afe0082054d24300bf12f408f401b8ece) (ReplayFast.packedGroup 6 0x14c0a080590a6615840114005800a07d4002805b001a003e04e84b3099e047408f8cd501f232fa006c0eb000b00145148037001a27e402c80530a560e241a18024801b01640298005006e14ac5148543001a294c8dc81270d3a0d2c015400d800a28a401b805900a614ac2a184b102e6073450b800f148a599c41d90db0a3e04f4103400580a60164001852b000a524401a800d16ee2dacb2690af108a599c5ca800f16ba073419b81ba801b01640018035000a014ca4880e70a560dec077810f095e014c02c80a7027a147c8578845105e009c00640358006071402c812f00a6000c2958b77164a0f6c012c04302650016001805302c2016429580251826023c5d28349039a0654035862b0d3a599c060883b16a6436c1a6939103da0012012c00300a6058402c852b004a46e4093869d06922e54097834b03610096001805302c201642958b77069200d4055872906c2440c012902880d72f240078c4880a72dfc0e28c18807b01643158397001e30a2013c00f2461009657b810d17a100860808a7e801f008480f8025001e01b48d485c500b2009c01e843727e6014c04a80750cb612142a0806a80a7008480f800f00da46a42e2805901ce014c035c06b18322d1c0fb8aac80d701645d08699040a210441d87ef21b6451c5fc80c7167d014e029806d235247fc96680e7203e0084013803d27e61b446be8149127a36244188c9280a70084013803d023e08fc80f8021203a077c01f80a50102021c171403da03a077c1df86390606050c23584b704420412013c025203e00840368639087e00f4073802700d6022c17c805281171b440a48cb902da31ba035c0272352101c012803d095603b403680e7087e10c4010861100be185480e81df203e02c404d815500d615c40cf86ff02d501ae04382f0804f46a42038025007a1d6403680e7087e407c010901d03be088c31c85ed282a0f2c058869300d61964013406b851e014e0438300807b009421f91a9080e407c04a803d023e262404e84e2807b407c03a865b0916008431c869305f2021c07b4025a03a077c8d48223077e18e498184cd0d2612dc01f8409009e438c22880f1011a066c012803d209a1d62013c09d0ae20802010c02123fe01b48d4901f012a4b34369901d03be0efc31c81b5021e013c035806903e2009c16f81e9097a1b0c04786ff0e0242640a780ae804f40740ef802123fe01b48d4901f012a4b340da8069077e01ac0878053202e022c0a780e7004e0eca010c6d300da46a431c81750bbe00841d285b7021e01540f8402180b218e480e83bf00da407c0ef8ba102ea1b4c05081b5009e01ac0f886590cba069c0918477004105d6036901d03be407c8d48223077e17b401e8075080e0ff494f814300d601a4045909901ce009c050847280db4aac12d86d1203e03ac368809d002d016603681c500b105ce026834901450316a6780c482e33b441408e2682d7490c910911b111e0c34a49822903ca4cda08dd30d2486046c19e415f84aa0c020a8ccf302be31ba0a4c0950ae100e61928039040103f60508194806b0d240858034815f1c3433093470da2099c97380af0eb20c6492f917a815f02bc93c8452815f181407e84c1019d02460bd949702aa01143c18091268e02bc973870d21be1814309826702a6022c0a4844d0982043a0a4c31902f61d6492f80c4828f063c1d04091811e05ec0aa81710c5e1d4404890d2828b043c043412da16e0104050412b8da60cb402a811e824b082c22941198a5642a4391965f03b9010e8318042822f028438180450c72226a088c8cf03dd042e85487230231042629589ec81ff255c09580bf01520a34995939081f702840a440ef86f653fa068c0d1237e4262010c0a10041035612b80d481d71434047924281cf08ac60c81d71801038e05480ee81a308f406840db808a12dc25a8641001607c206cd359008900160028210819b00144614019800a0062064c0050a25015e00280568187001452d40bf800a246a05ec00514b902ee00283408173001457140b7800a309a059c005043502be00295d08153001453140a3800a45da050c0050e3502760028710811f001438b4087800a0d52042c0051505020e0028b0280ff001456c406d800a30ea032c005171d018e0028b0a80c300145b74059800a2e8a025c00517b501260028b82808f012c0a88bd2802b005401b4045800a14fa01dc2ed05c500be00280c8805b13a4075402b93ca18ec52240238fee491200fc7831551006e29595ff10861ff43e486250a8a12449a7827d0d121a3a00bc00500c100361a48892800b00141a7800d00460cca006c02b003e005c002801b069e0034b2786cf06e6096c2a783b28057007c00b819f04f5007e002834f202e4d841184017800a008c002834f2919005600a8010801b0444002c00502aa003400b820d2922011c00286cf001a005c0aa83d3292206f4387801f1066143400e822b0401007e002815503322d7c0064017800a1b3c1e9802f000a0554042802d038e003400b801f17a60114372802b00761b3c2a085350a1a59e44558267015d007e00d800529c2007c022c02f010a005c006800502aa006c168826514ca0a342a3803b8b4a155200fc02f00360014a70801f04ca269ca69401f805e006c00294e1002e055401d81991c12047400f403b800a)) (q (ReplayFast.packedGroup 6 0xc40b28cc92485003600086d102aa0c340c9800b02ca1b0c2b487030d8a524c92d81fb043a021c06682e500ba01bc0ff400b802a007c00682210022011400c802304aa0c0404381f5023e543c25a881100160082011c011008a003400a801f00b60484176811f0076021c0668fd7007d0066006801f002a016c00c812105da096c01d854f017a0d9200cc01f04aa0d9412d854e8023003400f801500b6011c175825502420bb405e400d803e047c0f9801f001a095425983750a9e0d92006c05b001a04440808018801b007c08f804500b6048400a926d06ea007c0bf84b300aa12d42a782c900fa0d94008800d088e08cc24081010372008c05a8ace803f016c06986d1003e032c1af8150803f009c369846d003e1284679401f804e122c36886930a9e13d400f8005000e03da013c6d10c3618443698015127a23246798ce70a9e0d7c267845508fe13ac67580e50846007e02280b3003d005601680290da2016c01380df002a25440af8087023e1b4412a84b500160084253836303b6236c175804f0e02036a014c05b01be00541c28029053e083a016c05b24d6023c2cd4027808a009a014c09d0b35009e0598092804b0004047402383722d9200ec0a1069a08dc3698001004a0cb4011801c804b0d3411b9501202e038400086d3065a016c01d89bb0047096c2ba401d846e0d3480b81cb29ce0cb49dc805b007626ea00dcda50afe365a00ac129035a016a008c15d1c6d003621f804480030dd4006800129fe0b42000c37929fe0de400680110002442c09694910036015c18f801524da05ec3798315297601147dd8e631bfe03541b7401586f204b401290de801b0dd40f98375027a004400281bb066e0114aa48145017252ec081801d001a197ca0f8153012e03fc132400d803a552400881bb008a001421484a5001a437c29a91bf002a144409c400d837655240a28103002249dc059800d0045007600894910166008c86f819d00190046369801d21be3c3400880270019004600e8379037642dc050823d21be0044a7f80bb0bce4f84986401d803a00a40dc801d004600a4a4881148053008ca48800103222b3a011c001000a008c014802d037a00dc01990af108a093c567403380020754574402d80022bea014c001005207145664029800a189400081c5117e22ec5648649082212442a281190f8a1fcc40d846108c616241018af1039e0fa406b8131026e07f456540238002018c00081c500fd007600e80a1216e008a00ec01d2922008c32f82990081008e00080c3263a018a00ec375003a008c0bd80110ae61c340579250803b0de486f801d002215ca00ec3790039008e0008023006e0424051401d803a06f401181670a4e53fc002852d0096124411e90df000a06ec21480bb24ee00341ca8aa101e9008e000801d010614b4031401d8a7206f200dc13b020100460dd94ff09660512000c00104f20b449a5827900020b440778375000209e401182d124de0044131801b25ce03140e7925e80371b4c37f833904ce0262008c00104f2550c168400186ea00743869347000a004415b82b9004609e40008511015229e453a8625003619f4996833702b50006077800500220ae4000801d00321c3430a8605268e09e4026926b01a210cc1388217012209d200ec00100221b4c00e82c305c60cdc00282b9003a013401180a10d56150415b827929fe1444054889d114202fc53c83cd021620ec3e287f31036436c06e8a750ad206ac53b401d800a0adc15c8279292215b40cc832f066e03bc0028511015229e453b83f514e900060088001003a4d842ce8337005204f400282b904f201342b680ef00570014054862501fd00a6002801d26c210a4014800100220ae413c86d3268e1c340268bcf011251740de8535024a011200ec001003a00ac3869347000a004415b82b9004609e402696b32b6a517403b81bd032e1d8424883690a8a03bc53c402b800a004415c804d004b06740f9401d8002001400882b900460134acd814d029e00cc25a810e8003001400882b9003a000401282f5004624c40bd82790da6099ca7192e70cb2043c0a9809900320a3c14b80db022d00960bd94ce800300740bd8011004a533c011801d002205c40c4809f000a0ae4498817b0da6006414b80450002099c03d40018dfe1b4c194821f019e082c00084b700a211340338116804b061c0c5827f1c45007613c801d02f604a49a391be803b1b4c01381f28023008c369801d004a00443818ad715a2009e13392768023009400e817b004609e44df87b3237e272c9a383270142313caa180c927960042012c01d04f200940bd837529ee034409c402580461c0c00e817b0da609e401282c3005a070c17293c9073e17742f940258142008a00ec02500b6008c002864b037a14e405081cf003a4f2409585c5066e01c2012c0a302760deca488005037a043ca7f84af00c2012400c80850a8a456431481788047008c1ba816a8047527c004888a80431b440b1400d86f20562002c00d28aa00140dc805900a614cc0108005007a07d436f8c011076436c0d5402180a60164299802100b20d2400280530a922e2a010c059069600140298141069205ec01180210c76043c5ca84af2add008e0978058801b00340298059000a06045d081410a661584a5187f7215e440c09f400d800a) (q (ReplayFast.packedGroup 4 0xc1a68155001614349218005800a023c00680108007000c868837300420d34003889b015a077c8b140078006000486891e900420d3400f83370012001c03c875f020e24b41008013005641f44554007800600140008021001207848f4834d003e003c0098007297e2b94239400f8bce041c28c80f31065001e001814d027a008419b8373069a47a4000801f0046002486886d3002600ac113907d11560f7c100806927e65332001c005003e009c96d80210006003c014801b1b4a001c0e280728053096c001800f003e009c96d81c5005201cc239402987a6007c0138003001e00e400f805f12d5000e00f802725b60084043830d2486223c8c4916302d202f400c800304ba09a40898201161216e417c95af00e5009e00f802100120c342d28018803f008404780a10da200041c0830d261a021c00f86ff0332458c05e80cd04b209a417582c10ee5007e047838101420c3400f916280470114ae5896a8043008492d812b0142003c0bb855307aa0fdc5ce80d880430b9c171925b000a04ac050801702ee06541fb81e704be4aec0b78970803f023c0ab82f2801f0084144805b003e003a010c17b0042008c004815507a9008e0bd80148043027400fc1bd002a00240808b1f00ca0d0c07e4019817a236a00ac155001500462b986d10326) (ReplayFast.packedGroup 3 0x492d8001000a0284001949f002d000e0508001000a076401794e7000d0006001800500b6021c369800d0012002c05080b70002051c31793f304b6080492f813502fa179c074400d810e1b4c00680b7004a046a006c6d30016096c1038574800f0014001805b01f6038c0d3818102450016002800724b60072003c00302aa001492d80a107a90016002801d0006002400a4005800600140038155061a0062003c00700060034002850506ea15d2006c005000e000c005801511160c9c82f800300161e0c02d862f028e09540a58135040203a40be4005800600140128014800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32391 : (runProg 6 (evenMask 217) (s32391,get4 s32391 0) p32391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h74 h78 h90 h91 h96 h106 h109 h112 h120 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s32391 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,(R Z4982 u96 96),Z970,Z970⟩,⟨(R u68 Z1859 68),(R (R Z5798 u112 112) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),Z6871,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4096 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,(R Z5124 u96 96),Z1135,Z1135⟩,⟨Z2025,Z6050,Z2025,Z2025⟩,⟨(R u57 Z2919 57),(R Z7064 u74 74),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4436 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1415 u26 26) u27 27),(R Z5289 u109 109),(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨Z2248,Z6366,Z2248,Z2248⟩,⟨Z3246,Z7337,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z708 16),(R Z4644 u109 109),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u91 Z1598 91),(R (R Z5629 u96 96) u109 109),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u16 Z2463 16),(R Z6650 u64 64),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3547,Z7674,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R Z5008 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1919 u109 109),(R Z5823 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2753,Z6901,Z2753,Z2753⟩⟩,⟨⟨(R u14 Z248 14),(R Z4139 u96 96),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1174,Z5164,Z1174,Z1174⟩,⟨Z2056,(R Z6118 u74 74),Z2056,Z2056⟩,⟨(R u57 Z3001 57),(R Z7131 u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z546,(R Z4466 u96 96),Z546,Z546⟩,⟨Z1471,(R Z5515 u96 96),Z1471,Z1471⟩,⟨Z2319,Z6438,Z2319,Z2319⟩,⟨Z3321,Z7367,Z3321,Z3321⟩⟩,⟨⟨Z748,(R Z4662 u112 112),Z748,Z748⟩,⟨(R u65 Z1689 65),(R (R Z5647 u96 96) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6702,Z2602,Z2602⟩,⟨Z3618,Z7703,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5041 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,(R Z5851 u112 112),Z1966,Z1966⟩,⟨(R u117 Z2789 117),Z6968,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z321,(R Z4204 u96 96),Z321,Z321⟩,⟨Z1203,(R Z5228 u112 112),Z1203,Z1203⟩,⟨(R u106 Z2167 106),Z6170,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3100 u122 122) u123 123),(R (R Z7171 u64 64) u74 74),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4528 u112 112),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1509,(R (R Z5559 u109 109) u112 112),Z1509,Z1509⟩,⟨Z2401,Z6514,Z2401,Z2401⟩,⟨Z3390,Z7508,Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z4692,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1761,(R Z5692 u112 112),Z1761,Z1761⟩,⟨(R Z2663 u123 123),(R Z6740 u74 74),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3675,(R Z7793 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4056,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1116,Z5070,Z1116,Z1116⟩,⟨Z1998,Z5990,Z1998,Z1998⟩,⟨(R u117 Z2847 117),Z7022,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4371 u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R Z5251 u112 112),(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨Z2216,Z6262,Z2216,Z2216⟩,⟨Z3183,Z7261,Z3183,Z3183⟩⟩,⟨⟨(R u16 (R u14 Z655 14) 16),(R Z4596 u112 112),(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨Z1562,(R Z5599 u96 96),Z1562,Z1562⟩,⟨Z2417,Z6590,Z2417,Z2417⟩,⟨Z3491,Z7640,Z3491,Z3491⟩⟩,⟨⟨(R u90 Z901 90),Z4909,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1817,(R (R Z5734 u112 112) u120 120),Z1817,Z1817⟩,⟨Z2706,Z6819,Z2706,Z2706⟩,⟨Z3732,Z7834,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R Z4986 u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),Z5804,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2739 117),Z6878,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4108 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1151,(R Z5130 u109 109),Z1151,Z1151⟩,⟨Z2029,Z6070,Z2029,Z2029⟩,⟨(R u57 Z2926 57),(R Z7087 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z493,(R (R Z4442 u96 96) u112 112),Z493,Z493⟩,⟨(R u91 (R u90 Z1422 90) 91),(R Z5295 u112 112),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R Z2268 u42 42),Z6382,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3259 u123 123),(R Z7342 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u16 Z712 16),(R Z4650 u112 112),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1608,(R (R Z5633 u96 96) u112 112),Z1608,Z1608⟩,⟨(R Z2475 u64 64),Z6664,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3586,Z7679,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R Z5025 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,(R (R Z5839 u112 112) u120 120),Z1937,Z1937⟩,⟨(R u53 Z2757 53),Z6913,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z270,Z4146,Z270,Z270⟩,⟨Z1179,(R Z5172 u112 112),Z1179,Z1179⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6138 u74 74),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z3013 57),(R Z7141 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4486 u112 112),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1481,(R Z5519 u96 96),Z1481,Z1481⟩,⟨Z2350,Z6454,Z2350,Z2350⟩,⟨Z3341,Z7384,Z3341,Z3341⟩⟩,⟨⟨(R Z752 u80 80),(R Z4668 u112 112),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u65 Z1703 65),(R Z5652 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u122 122),(R Z6712 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3633,Z7750,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3880,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1082,Z5045,Z1082,Z1082⟩,⟨Z1971,(R Z5859 u120 120),Z1971,Z1971⟩,⟨(R u53 Z2809 53),Z6978,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z328,(R Z4222 u109 109),Z328,Z328⟩,⟨Z1208,(R Z5236 u96 96),Z1208,Z1208⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6202,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7182,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z615,Z4535,Z615,Z615⟩,⟨(R u14 Z1516 14),(R Z5569 u112 112),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2405,(R Z6530 u64 64),Z2405,Z2405⟩,⟨Z3418,Z7574,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z814 1),Z4698,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,(R Z5704 u120 120),Z1782,Z1782⟩,⟨Z2668,(R Z6746 u74 74),Z2668,Z2668⟩,⟨Z3684,Z7801,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4071 u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1120,Z5103,Z1120,Z1120⟩,⟨Z2008,Z6010,Z2008,Z2008⟩,⟨Z2869,(R Z7030 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z361 68),(R Z4390 u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u122 122),(R Z5261 u112 112),(R (R u90 (R Z1340 u74 74) 90) u122 122),(R (R u90 (R Z1340 u74 74) 90) u122 122)⟩,⟨Z2222,Z6274,Z2222,Z2222⟩,⟨Z3204,Z7279,Z3204,Z3204⟩⟩,⟨⟨(R u14 Z659 14),Z4610,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1569,(R Z5603 u96 96),Z1569,Z1569⟩,⟨Z2444,Z6606,Z2444,Z2444⟩,⟨Z3503,Z7646,Z3503,Z3503⟩⟩,⟨⟨Z913,(R Z4924 u96 96),Z913,Z913⟩,⟨(R u4 Z1827 4),Z5740,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2715 u120 120),Z6833,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3738,(R Z7839 u64 64),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R Z4990 u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),(R Z5812 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),(R Z6883 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4116,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1158,Z5135,Z1158,Z1158⟩,⟨Z2038,Z6090,Z2038,Z2038⟩,⟨(R u121 Z2939 121),(R Z7098 u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4450 u96 96),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1430 91),Z5306,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2276,(R Z6398 u64 64),Z2276,Z2276⟩,⟨(R (R Z3311 u112 112) u120 120),Z7353,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z716,(R Z4654 u112 112),Z716,Z716⟩,⟨(R u16 Z1614 16),(R (R Z5637 u96 96) u112 112),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6672 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3594,(R Z7684 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R (R Z5032 u109 109) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1952,(R (R Z5843 u112 112) u120 120),Z1952,Z1952⟩,⟨(R u53 Z2761 53),Z6922,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4176 u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1183,(R Z5176 u112 112),Z1183,Z1183⟩,⟨(R u57 Z2095 57),(R Z6150 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3073 u64 64),(R Z7159 u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4502,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1497,(R Z5528 u120 120),Z1497,Z1497⟩,⟨(R u14 Z2357 14),Z6478,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3355,Z7388,Z3355,Z3355⟩⟩,⟨⟨(R Z756 u80 80),(R Z4672 u112 112),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1735,(R Z5673 u112 112),Z1735,Z1735⟩,⟨Z2634,Z6725,Z2634,Z2634⟩,⟨Z3642,(R Z7762 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3884,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,(R Z5052 u120 120),Z1100,Z1100⟩,⟨Z1975,(R Z5958 u74 74),Z1975,Z1975⟩,⟨(R u53 Z2819 53),(R Z6991 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z333,(R Z4238 u120 120),Z333,Z333⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5241 u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2194,Z6222,Z2194,Z2194⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7218,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4546,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1535,Z5574,Z1535,Z1535⟩,⟨Z2409,Z6546,Z2409,Z2409⟩,⟨Z3427,Z7601,Z3427,Z3427⟩⟩,⟨⟨(R Z859 u89 89),(R Z4718 u120 120),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1790,(R Z5721 u120 120),Z1790,Z1790⟩,⟨Z2677,Z6769,Z2677,Z2677⟩,⟨Z3694,(R Z7817 u64 64),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4078,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1125,Z5113,Z1125,Z1125⟩,⟨Z2012,Z6022,Z2012,Z2012⟩,⟨(R Z2881 u64 64),(R Z7036 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4398,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1384 91),Z5267,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2230,Z6282,Z2230,Z2230⟩,⟨(R Z3209 u122 122),(R Z7289 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R Z4622 u109 109) u112 112),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨(R u91 Z1590 91),(R Z5607 u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6622,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3531,Z7654,Z3531,Z3531⟩⟩,⟨⟨(R Z941 u27 27),(R Z4933 u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1836 4),(R Z5748 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z6845,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3758,Z7843,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z5003,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),(R Z6892 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4124,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1164,(R Z5144 u120 120),Z1164,Z1164⟩,⟨Z2050,(R Z6100 u64 64),Z2050,Z2050⟩,⟨(R u57 Z2947 57),(R Z7114 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z532,(R (R Z4456 u96 96) u120 120),Z532,Z532⟩,⟨Z1458,(R Z5510 u96 96),Z1458,Z1458⟩,⟨(R Z2293 u112 112),Z6418,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7359,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z744,(R (R Z4658 u112 112) u120 120),Z744,Z744⟩,⟨(R u16 Z1623 16),(R Z5642 u96 96),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2576,Z6690,Z2576,Z2576⟩,⟨Z3613,Z7691,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3868,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5037 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1961,(R (R Z5847 u112 112) u120 120),Z1961,Z1961⟩,⟨(R u117 Z2785 117),Z6930,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z303,Z4198,Z303,Z303⟩,⟨Z1191,(R Z5189 u120 120),Z1191,Z1191⟩,⟨(R u121 Z2123 121),(R Z6160 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3096,(R (R Z7166 u64 64) u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z592 68),Z4520,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1502,Z5539,Z1502,Z1502⟩,⟨(R u14 Z2364 14),Z6494,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3382,(R Z7394 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4681,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1744,(R Z5687 u112 112),Z1744,Z1744⟩,⟨Z2646,(R Z6734 u74 74),Z2646,Z2646⟩,⟨Z3649,(R Z7768 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3950,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1107,Z5062,Z1107,Z1107⟩,⟨Z1982,Z5978,Z1982,Z1982⟩,⟨(R u117 Z2843 117),Z7006,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4246,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5245 u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2207,Z6242,Z2207,Z2207⟩,⟨(R Z3179 u64 64),Z7229,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4592 u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1555,(R (R Z5590 u96 96) u109 109),Z1555,Z1555⟩,⟨Z2413,Z6562,Z2413,Z2413⟩,⟨Z3471,Z7619,Z3471,Z3471⟩⟩,⟨⟨(R Z888 u26 26),Z4727,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1813,(R Z5729 u109 109),Z1813,Z1813⟩,⟨Z2681,Z6777,Z2681,Z2681⟩,⟨Z3722,(R Z7829 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4092 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1129,(R (R Z5119 u96 96) u109 109),Z1129,Z1129⟩,⟨Z2021,Z6034,Z2021,Z2021⟩,⟨(R u57 Z2914 57),(R (R Z7052 u64 64) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4416,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5284,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2239 u123 123),Z6350,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3234 u64 64),Z7316,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4630 u109 109),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1594,(R Z5624 u96 96),Z1594,Z1594⟩,⟨Z2455,Z6638,Z2455,Z2455⟩,⟨Z3538,(R Z7659 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z956,(R Z4975 u120 120),Z956,Z956⟩,⟨(R u68 Z1851 68),(R (R Z5792 u109 109) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2728 53),Z6860,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3763,Z7849,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R (R Z4983 u96 96) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),(R Z5799 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),(R Z6873 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z175,Z4098,Z175,Z175⟩,⟨Z1137,(R Z5125 u96 96),Z1137,Z1137⟩,⟨Z2026,Z6054,Z2026,Z2026⟩,⟨(R u57 Z2920 57),(R Z7065 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4437 u96 96) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5290 u109 109),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2250,Z6370,Z2250,Z2250⟩,⟨Z3247,Z7339,Z3247,Z3247⟩⟩,⟨⟨(R u16 Z709 16),(R Z4646 u109 109),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1599,(R (R Z5630 u96 96) u109 109),Z1599,Z1599⟩,⟨(R u16 Z2467 16),Z6654,(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3550,Z7675,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),Z5011,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,(R Z5827 u109 109),Z1924,Z1924⟩,⟨(R u53 Z2754 53),Z6904,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z251,(R Z4140 u96 96),Z251,Z251⟩,⟨Z1176,(R (R Z5165 u109 109) u112 112),Z1176,Z1176⟩,⟨Z2060,(R Z6122 u74 74),Z2060,Z2060⟩,⟨(R u57 Z3002 57),(R Z7133 u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4470,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,(R Z5516 u96 96),Z1472,Z1472⟩,⟨Z2320,Z6442,Z2320,Z2320⟩,⟨Z3331,(R Z7369 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z749,(R Z4663 u112 112),Z749,Z749⟩,⟨(R u65 Z1692 65),(R (R Z5648 u96 96) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u122 122),(R Z6706 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3619,(R Z7704 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),Z5042,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,(R Z5852 u112 112),Z1968,Z1968⟩,⟨Z2806,(R Z6970 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z322,Z4206,Z322,Z322⟩,⟨Z1205,(R Z5231 u120 120),Z1205,Z1205⟩,⟨(R u106 Z2173 106),Z6178,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z3101 u122 122) u123 123),(R (R Z7172 u64 64) u74 74),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R u14 Z605 14),Z4529,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u14 Z1510 14),(R Z5566 u112 112),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2402,Z6518,Z2402,Z2402⟩,⟨Z3412,(R Z7556 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z4693 u120 120),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1765,Z5693,Z1765,Z1765⟩,⟨(R Z2665 u123 123),(R Z6742 u74 74),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3677,(R Z7795 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4068,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1117,Z5071,Z1117,Z1117⟩,⟨Z2001,Z5998,Z2001,Z2001⟩,⟨(R u117 Z2848 117),Z7023,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4374,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R (R u90 (R (R Z1337 u74 74) u89 89) 90) u122 122),(R Z5254 u120 120),(R (R u90 (R (R Z1337 u74 74) u89 89) 90) u122 122),(R (R u90 (R (R Z1337 u74 74) u89 89) 90) u122 122)⟩,⟨Z2217,Z6266,Z2217,Z2217⟩,⟨Z3198,Z7262,Z3198,Z3198⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4598,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1563,(R (R Z5600 u96 96) u109 109),Z1563,Z1563⟩,⟨Z2418,Z6594,Z2418,Z2418⟩,⟨Z3495,Z7641,Z3495,Z3495⟩⟩,⟨⟨Z903,(R Z4914 u112 112),Z903,Z903⟩,⟨Z1818,(R Z5735 u112 112),Z1818,Z1818⟩,⟨Z2707,Z6820,Z2707,Z2707⟩,⟨Z3733,(R Z7836 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3800,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),(R (R Z4987 u96 96) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,Z5806,Z1871,Z1871⟩,⟨(R u117 Z2740 117),Z6879,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4110,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1152,(R Z5131 u112 112),Z1152,Z1152⟩,⟨Z2030,Z6074,Z2030,Z2030⟩,⟨(R u57 Z2927 57),(R Z7091 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4444 u96 96) u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 (R u90 Z1423 90) 91),(R Z5296 u112 112),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R u106 Z2270 106),Z6386,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3260 u123 123),Z7343,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u16 Z713 16),(R Z4651 u112 112),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u16 Z1609 16),(R (R (R Z5634 u96 96) u112 112) u120 120),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6666,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3589,Z7680,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5028,Z1023,Z1023⟩,⟨Z1945,(R Z5840 u112 112),Z1945,Z1945⟩,⟨(R u53 Z2758 53),Z6914,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4162 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1180,(R Z5173 u112 112),Z1180,Z1180⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6140 u74 74),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3052,(R (R Z7144 u64 64) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z560 4),Z4490,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1487,(R Z5520 u96 96),Z1487,Z1487⟩,⟨Z2351,Z6462,Z2351,Z2351⟩,⟨Z3351,Z7385,Z3351,Z3351⟩⟩,⟨⟨(R Z753 u80 80),(R Z4669 u112 112),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1706,(R Z5656 u112 112),Z1706,Z1706⟩,⟨(R Z2611 u122 122),Z6718,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3637,Z7756,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3881,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z5048,Z1088,Z1088⟩,⟨Z1972,Z5860,Z1972,Z1972⟩,⟨(R u53 Z2810 53),Z6979,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z329,(R Z4226 u112 112),Z329,Z329⟩,⟨Z1209,(R Z5238 u96 96),Z1209,Z1209⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z6206,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7184,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z619,(R Z4538 u120 120),Z619,Z619⟩,⟨(R u14 Z1520 14),(R Z5570 u112 112),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2406,(R Z6532 u64 64),Z2406,Z2406⟩,⟨Z3422,Z7575,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),Z4702,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R Z5717 u109 109),Z1787,Z1787⟩,⟨Z2671,(R (R Z6747 u64 64) u74 74),Z2671,Z2671⟩,⟨Z3686,(R Z7802 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4072 u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1122,Z5104,Z1122,Z1122⟩,⟨Z2009,Z6014,Z2009,Z2009⟩,⟨Z2871,Z7031,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z366 68),(R Z4393 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1372 91),Z5263,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2224,Z6276,Z2224,Z2224⟩,⟨(R Z3205 u122 122),Z7280,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u14 Z661 14),Z4614,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1573,(R (R Z5604 u96 96) u120 120),Z1573,Z1573⟩,⟨Z2445,Z6610,Z2445,Z2445⟩,⟨Z3505,Z7649,Z3505,Z3505⟩⟩,⟨⟨Z917,Z4926,Z917,Z917⟩,⟨(R u4 Z1828 4),(R Z5743 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2716,Z6839,Z2716,Z2716⟩,⟨Z3739,Z7840,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),Z4991,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1888 53),(R Z5813 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2744 117),(R Z6885 u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4118,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1160,Z5136,Z1160,Z1160⟩,⟨Z2042,Z6092,Z2042,Z2042⟩,⟨(R u121 Z2940 121),(R (R Z7106 u64 64) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4453 u96 96) u120 120),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u90 Z1435 90),(R Z5308 u120 120),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2278,Z6402,Z2278,Z2278⟩,⟨(R (R Z3312 u96 96) u120 120),Z7356,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z722,(R Z4655 u112 112),Z722,Z722⟩,⟨Z1617,(R Z5638 u96 96),Z1617,Z1617⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6682,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3595,Z7685,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),(R Z5034 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,(R Z5844 u112 112),Z1954,Z1954⟩,⟨(R u53 Z2762 53),Z6923,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z281,Z4178,Z281,Z281⟩,⟨Z1184,(R Z5177 u112 112),Z1184,Z1184⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6154 u74 74),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3074 u64 64),(R Z7160 u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4506,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1498 u89 89),(R Z5535 u112 112),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R u14 Z2358 14),Z6486,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3357,(R Z7391 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z757,Z4674,Z757,Z757⟩,⟨(R Z1736 u42 42),(R (R Z5680 u109 109) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2635,Z6727,Z2635,Z2635⟩,⟨Z3644,Z7764,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3885,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,(R Z5053 u120 120),Z1101,Z1101⟩,⟨Z1976,Z5962,Z1976,Z1976⟩,⟨(R u53 Z2820 53),Z6999,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z334,(R Z4240 u120 120),Z334,Z334⟩,⟨(R Z1231 u120 120),(R Z5242 u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2196,Z6226,Z2196,Z2196⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7220,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4550,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u90 Z1544 90),(R Z5583 u120 120),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2410,Z6550,Z2410,Z2410⟩,⟨Z3428,Z7602,Z3428,Z3428⟩⟩,⟨⟨Z864,(R Z4720 u120 120),Z864,Z864⟩,⟨Z1802,Z5724,Z1802,Z1802⟩,⟨Z2678,Z6773,Z2678,Z2678⟩,⟨Z3696,Z7820,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4080,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1126,(R Z5115 u96 96),Z1126,Z1126⟩,⟨Z2013,(R Z6026 u64 64),Z2013,Z2013⟩,⟨(R Z2883 u64 64),(R Z7042 u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4406 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R Z5277 u109 109),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨Z2233,Z6284,Z2233,Z2233⟩,⟨Z3211,Z7290,Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R (R Z4623 u109 109) u112 112),(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,⟨(R u91 Z1591 91),(R (R Z5617 u96 96) u109 109),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6626 u64 64),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3533,Z7656,Z3533,Z3533⟩⟩,⟨⟨(R Z942 u27 27),Z4936,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1837 4),(R (R Z5789 u109 109) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),(R Z6847 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3759,(R Z7845 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R Z5004 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),(R (R Z5820 u109 109) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),(R Z6897 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z225,Z4134,Z225,Z225⟩,⟨Z1165,(R Z5157 u109 109),Z1165,Z1165⟩,⟨Z2052,(R Z6102 u74 74),Z2052,Z2052⟩,⟨(R u57 Z2948 57),(R (R Z7117 u64 64) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4458 u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1464,(R Z5512 u96 96),Z1464,Z1464⟩,⟨Z2299,Z6422,Z2299,Z2299⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7360,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z745,(R (R Z4659 u112 112) u120 120),Z745,Z745⟩,⟨(R Z1628 u64 64),(R (R Z5643 u96 96) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2581,Z6694,Z2581,Z2581⟩,⟨Z3614,(R Z7696 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3873,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5038 u112 112) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,(R (R Z5848 u112 112) u120 120),Z1963,Z1963⟩,⟨(R u117 Z2786 117),(R Z6931 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z304,(R Z4201 u96 96),Z304,Z304⟩,⟨Z1195,(R Z5222 u96 96),Z1195,Z1195⟩,⟨(R u121 Z2125 121),(R Z6162 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3097,(R Z7167 u74 74),Z3097,Z3097⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R Z4522 u109 109),(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨(R u14 Z1503 14),(R Z5551 u109 109),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u14 Z2368 14),Z6502,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3385,(R Z7396 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u16 Z768 16),Z4682,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R u106 Z1749 106),(R (R Z5689 u112 112) u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2649,(R Z6736 u74 74),Z2649,Z2649⟩,⟨Z3651,Z7783,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3954,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1110,Z5064,Z1110,Z1110⟩,⟨Z1984,Z5981,Z1984,Z1984⟩,⟨(R u117 Z2844 117),(R Z7008 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4250,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1253 57),(R Z5246 u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2210,Z6250,Z2210,Z2210⟩,⟨(R Z3180 u64 64),Z7235,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4593 u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1556,(R (R Z5591 u96 96) u112 112),Z1556,Z1556⟩,⟨Z2414,(R Z6566 u64 64),Z2414,Z2414⟩,⟨Z3475,Z7620,Z3475,Z3475⟩⟩,⟨⟨(R u90 Z895 90),Z4730,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1814,(R Z5730 u109 109),Z1814,Z1814⟩,⟨Z2690,(R Z6778 u64 64),Z2690,Z2690⟩,⟨Z3725,(R Z7831 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4093 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1131,(R (R Z5120 u96 96) u112 112),Z1131,Z1131⟩,⟨Z2022,Z6038,Z2022,Z2022⟩,⟨(R u57 Z2916 57),(R Z7056 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4418,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z5285 u109 109) u112 112),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2240 u123 123),Z6354,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3235 u64 64),Z7332,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z705,(R (R Z4634 u109 109) u120 120),Z705,Z705⟩,⟨Z1595,(R (R (R Z5625 u96 96) u109 109) u112 112),Z1595,Z1595⟩,⟨(R u16 Z2458 16),Z6642,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3540,(R Z7666 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u91 Z958 91),Z4977,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1853 68),(R Z5795 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),(R Z6862 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3776,(R Z7850 u64 64),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R (R Z4984 u96 96) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),(R Z5800 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2737 117),Z6874,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4104,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1138,(R Z5126 u96 96),Z1138,Z1138⟩,⟨Z2027,Z6058,Z2027,Z2027⟩,⟨(R u57 Z2921 57),(R Z7066 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z436 u74 74) u89 89),(R (R Z4438 u96 96) u109 109),(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,⟨(R Z1419 u27 27),(R Z5293 u112 112),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R Z2264 u42 42),Z6374,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3257,Z7340,Z3257,Z3257⟩⟩,⟨⟨(R u16 Z710 16),(R Z4648 u109 109),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R Z1603 u96 96),(R (R Z5631 u96 96) u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u16 Z2469 16),Z6658,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3583,(R Z7677 u64 64),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z5021 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1928,(R (R Z5834 u109 109) u120 120),Z1928,Z1928⟩,⟨(R u53 Z2755 53),Z6905,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z258,Z4142,Z258,Z258⟩,⟨Z1177,(R (R Z5168 u109 109) u120 120),Z1177,Z1177⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6126 u74 74),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z3010 57),(R Z7134 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z4478,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1473,(R (R Z5517 u96 96) u120 120),Z1473,Z1473⟩,⟨Z2321,(R Z6446 u64 64),Z2321,Z2321⟩,⟨Z3337,Z7373,Z3337,Z3337⟩⟩,⟨⟨Z750,(R Z4664 u112 112),Z750,Z750⟩,⟨(R u65 Z1698 65),(R (R Z5649 u96 96) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u122 122),(R Z6708 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3620,(R Z7731 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨Z1070,(R Z5043 u120 120),Z1070,Z1070⟩,⟨Z1969,Z5854,Z1969,Z1969⟩,⟨(R u53 Z2807 53),Z6973,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z323,Z4210,Z323,Z323⟩,⟨Z1206,Z5234,Z1206,Z1206⟩,⟨(R (R u106 Z2183 106) u122 122),Z6182,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R (R Z3102 u122 122) u123 123),Z7176,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R u14 Z607 14),Z4530,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u14 Z1514 14),(R Z5567 u112 112),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨Z2403,Z6522,Z2403,Z2403⟩,⟨Z3413,Z7561,Z3413,Z3413⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z4694 u120 120),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1773,(R Z5698 u120 120),Z1773,Z1773⟩,⟨Z2666,(R Z6744 u74 74),Z2666,Z2666⟩,⟨Z3682,(R Z7796 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4069 u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1118,Z5072,Z1118,Z1118⟩,⟨Z2005,Z6002,Z2005,Z2005⟩,⟨(R Z2857 u120 120),(R Z7026 u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4378,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R (R u90 (R (R Z1338 u74 74) u89 89) 90) u122 122),Z5259,(R (R u90 (R (R Z1338 u74 74) u89 89) 90) u122 122),(R (R u90 (R (R Z1338 u74 74) u89 89) 90) u122 122)⟩,⟨Z2219,Z6270,Z2219,Z2219⟩,⟨Z3199,(R Z7264 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u14 Z657 14),Z4602,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1567,(R (R Z5601 u96 96) u112 112),Z1567,Z1567⟩,⟨Z2420,(R Z6600 u64 64),Z2420,Z2420⟩,⟨Z3498,(R Z7642 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u90 Z905 90),(R Z4917 u120 120),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u4 Z1822 4),(R Z5736 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2713 u120 120),Z6825,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3735,Z7837,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z4988 u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),Z5809,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),(R Z6880 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4112,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1153,Z5133,Z1153,Z1153⟩,⟨Z2032,Z6078,Z2032,Z2032⟩,⟨(R u57 Z2928 57),(R Z7092 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z515,(R Z4446 u96 96),Z515,Z515⟩,⟨(R u91 (R u90 Z1424 90) 91),(R Z5297 u112 112),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R u106 Z2271 106),Z6390,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3263 u123 123),Z7347,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u16 Z714 16),(R Z4652 u112 112),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1611,(R (R Z5635 u96 96) u112 112),Z1611,Z1611⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6669 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3591,Z7682,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R (R Z5029 u109 109) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1948,(R Z5841 u112 112),Z1948,Z1948⟩,⟨(R u53 Z2759 53),(R Z6916 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4166,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1181,(R (R Z5174 u112 112) u120 120),Z1181,Z1181⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6142 u74 74),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3066,(R (R Z7151 u64 64) u74 74),Z3066,Z3066⟩⟩,⟨⟨(R u4 Z561 4),Z4494,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1495 u89 89),Z5521,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R u14 Z2352 14),Z6470,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3352,Z7386,Z3352,Z3352⟩⟩,⟨⟨(R Z754 u80 80),(R Z4670 u112 112),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1712,Z5657,Z1712,Z1712⟩,⟨Z2613,Z6719,Z2613,Z2613⟩,⟨Z3639,(R Z7758 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3882,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,Z5049,Z1093,Z1093⟩,⟨Z1973,Z5866,Z1973,Z1973⟩,⟨(R u53 Z2817 53),Z6980,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z330,Z4230,Z330,Z330⟩,⟨Z1211,(R (R Z5239 u96 96) u109 109),Z1211,Z1211⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),Z6210,(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7185,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z637,(R Z4540 u120 120),Z637,Z637⟩,⟨(R u90 Z1531 90),(R Z5571 u112 112),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2407,Z6538,Z2407,Z2407⟩,⟨Z3424,Z7576,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z843 65),Z4706,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R Z5718 u112 112),Z1788,Z1788⟩,⟨Z2672,(R Z6763 u64 64),Z2672,Z2672⟩,⟨Z3689,(R Z7807 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4074,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1123,(R Z5108 u112 112),Z1123,Z1123⟩,⟨Z2010,Z6018,Z2010,Z2010⟩,⟨Z2878,(R Z7033 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),(R Z4394 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1373 91),(R Z5264 u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2226,Z6278,Z2226,Z2226⟩,⟨(R Z3206 u122 122),(R Z7282 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4620,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R Z1574 u27 27),(R Z5605 u96 96),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2446,Z6614,Z2446,Z2446⟩,⟨Z3527,Z7650,Z3527,Z3527⟩⟩,⟨⟨(R Z938 u27 27),(R Z4929 u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1831 4),Z5745,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2717 u120 120),Z6842,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3741,(R Z7841 u64 64),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R Z4995 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1891 53),(R (R Z5817 u109 109) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2745 117),(R Z6888 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4120,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1161,Z5137,Z1161,Z1161⟩,⟨Z2044,Z6094,Z2044,Z2044⟩,⟨(R u121 Z2942 121),(R Z7108 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4454 u96 96) u120 120),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1447,(R Z5309 u120 120),Z1447,Z1447⟩,⟨(R u106 Z2282 106),Z6410,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7357,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z742,(R Z4656 u112 112),Z742,Z742⟩,⟨(R u16 Z1618 16),(R (R Z5639 u96 96) u120 120),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6686 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3596,(R Z7686 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3862,Z35,Z35⟩,⟨(R u117 Z1056 117),(R Z5035 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,(R Z5845 u112 112),Z1957,Z1957⟩,⟨(R u53 Z2763 53),Z6928,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z301,Z4182,Z301,Z301⟩,⟨Z1185,(R Z5179 u120 120),Z1185,Z1185⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6156 u74 74),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3075 u64 64),(R (R Z7162 u64 64) u74 74),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4510,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1499 u89 89),Z5536,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2362,(R Z6490 u64 64),Z2362,Z2362⟩,⟨Z3359,Z7392,Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),Z4676,(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨(R Z1738 u42 42),(R (R Z5683 u109 109) u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2639,(R Z6730 u64 64),Z2639,Z2639⟩,⟨Z3645,(R Z7765 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3886,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1104,(R Z5060 u96 96),Z1104,Z1104⟩,⟨Z1977,Z5966,Z1977,Z1977⟩,⟨(R u53 Z2821 53),(R Z7000 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4242,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5243 u96 96) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2197,(R Z6232 u64 64),Z2197,Z2197⟩,⟨Z3158,(R Z7226 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4552,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5587 u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2411,Z6554,Z2411,Z2411⟩,⟨Z3430,(R Z7604 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R Z885 u26 26),Z4722,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1803,(R (R Z5725 u109 109) u112 112),Z1803,Z1803⟩,⟨Z2679,Z6775,Z2679,Z2679⟩,⟨Z3719,(R Z7822 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4088,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1127,(R Z5116 u96 96),Z1127,Z1127⟩,⟨Z2016,(R Z6028 u64 64),Z2016,Z2016⟩,⟨(R Z2884 u64 64),(R Z7047 u74 74),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z384 u80 80),Z4410,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z5278 u112 112),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R Z2236 u123 123),Z6286,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3232 u64 64),(R Z7291 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R (R Z4624 u109 109) u112 112),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨(R u91 Z1592 91),(R (R Z5618 u96 96) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6628 u64 64),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3534,Z7657,Z3534,Z3534⟩⟩,⟨⟨(R u91 Z948 91),(R Z4966 u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1838 4),(R Z5790 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),Z6852,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3761,(R Z7847 u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R Z5005 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),(R (R Z5821 u109 109) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),(R Z6898 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,(R Z4137 u96 96),Z228,Z228⟩,⟨Z1167,(R Z5158 u112 112),Z1167,Z1167⟩,⟨Z2053,(R Z6106 u74 74),Z2053,Z2053⟩,⟨(R u57 Z2951 57),(R (R Z7127 u64 64) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4459 u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1469,(R (R Z5513 u96 96) u109 109),Z1469,Z1469⟩,⟨Z2316,Z6426,Z2316,Z2316⟩,⟨Z3317,(R Z7361 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z746,(R (R Z4660 u112 112) u120 120),Z746,Z746⟩,⟨(R u1 Z1663 1),(R Z5644 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z6698 u64 64),Z2582,Z2582⟩,⟨Z3615,Z7699,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3874,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5039 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1964,(R (R Z5849 u112 112) u120 120),Z1964,Z1964⟩,⟨(R u117 Z2787 117),(R Z6958 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z306,(R Z4202 u96 96),Z306,Z306⟩,⟨Z1197,Z5224,Z1197,Z1197⟩,⟨(R u106 Z2163 106),(R (R Z6166 u64 64) u74 74),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3098,(R Z7168 u74 74),Z3098,Z3098⟩⟩,⟨⟨Z599,(R Z4524 u109 109),Z599,Z599⟩,⟨Z1504,(R Z5552 u112 112),Z1504,Z1504⟩,⟨(R u106 Z2391 106),Z6506,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3386,(R Z7397 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4686,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1750,(R Z5690 u112 112),Z1750,Z1750⟩,⟨(R Z2660 u123 123),(R Z6738 u74 74),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3671,Z7784,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4052,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1113,(R Z5065 u109 109),Z1113,Z1113⟩,⟨Z1986,Z5982,Z1986,Z1986⟩,⟨(R u117 Z2845 117),(R Z7015 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4369 u96 96),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u57 Z1254 57),Z5247,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2212,Z6254,Z2212,Z2212⟩,⟨(R Z3181 u64 64),(R Z7237 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z4594 u112 112),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1557,(R (R Z5594 u96 96) u120 120),Z1557,Z1557⟩,⟨Z2415,(R Z6568 u64 64),Z2415,Z2415⟩,⟨Z3488,(R Z7632 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z897,Z4732,Z897,Z897⟩,⟨Z1815,(R Z5731 u109 109),Z1815,Z1815⟩,⟨Z2694,Z6803,Z2694,Z2694⟩,⟨Z3727,(R Z7832 u64 64),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4094 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1132,(R Z5121 u96 96),Z1132,Z1132⟩,⟨Z2023,Z6040,Z2023,Z2023⟩,⟨(R u57 Z2917 57),(R Z7058 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4428 u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1394,(R Z5286 u109 109),Z1394,Z1394⟩,⟨(R Z2241 u123 123),Z6358,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3237,Z7333,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z706 16),(R (R Z4636 u109 109) u120 120),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u91 Z1596 91),(R (R Z5627 u96 96) u109 109),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2459,Z6644,Z2459,Z2459⟩,⟨Z3542,(R Z7672 u64 64),Z3542,Z3542⟩⟩,⟨⟨(R u91 Z961 91),(R Z4979 u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1854 68),(R Z5796 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2731 53),(R Z6868 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3778,(R Z7851 u64 64),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3791,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R Z4985 u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),(R Z5801 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2738 117),(R Z6877 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4106 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1146,Z5127,Z1146,Z1146⟩,⟨Z2028,Z6066,Z2028,Z2028⟩,⟨(R u57 Z2922 57),(R (R Z7067 u64 64) u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z4439 u96 96) u109 109),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R Z1420 u26 26),(R (R Z5294 u112 112) u120 120),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2266 u42 42),Z6378,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3258 u123 123),Z7341,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u16 Z711 16),(R Z4649 u112 112),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1607,(R (R Z5632 u96 96) u112 112),Z1607,Z1607⟩,⟨(R u16 Z2472 16),Z6662,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3585,Z7678,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R Z5022 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1931,(R Z5838 u112 112),Z1931,Z1931⟩,⟨(R u53 Z2756 53),Z6908,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z264,Z4144,Z264,Z264⟩,⟨Z1178,(R Z5171 u109 109),Z1178,Z1178⟩,⟨(R Z2078 u112 112),(R Z6130 u74 74),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3011 57),(R (R Z7136 u64 64) u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4482 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1476,(R Z5518 u96 96),Z1476,Z1476⟩,⟨Z2348,Z6450,Z2348,Z2348⟩,⟨Z3339,Z7381,Z3339,Z3339⟩⟩,⟨⟨Z751,(R Z4666 u112 112),Z751,Z751⟩,⟨(R u65 Z1700 65),(R Z5651 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,(R Z6710 u64 64),Z2609,Z2609⟩,⟨Z3632,Z7739,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3879,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,Z5044,Z1076,Z1076⟩,⟨Z1970,Z5855,Z1970,Z1970⟩,⟨(R u53 Z2808 53),Z6976,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z327,Z4218,Z327,Z327⟩,⟨Z1207,(R Z5235 u96 96),Z1207,Z1207⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),Z6190,(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7179,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4534,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1515,(R (R Z5568 u112 112) u120 120),Z1515,Z1515⟩,⟨Z2404,Z6526,Z2404,Z2404⟩,⟨Z3417,(R Z7566 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u16 Z783 16),Z4697,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1776,Z5699,Z1776,Z1776⟩,⟨Z2667,(R Z6745 u74 74),Z2667,Z2667⟩,⟨Z3683,Z7797,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4070 u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1119,(R Z5102 u96 96),Z1119,Z1119⟩,⟨Z2007,Z6006,Z2007,Z2007⟩,⟨Z2866,Z7028,Z2866,Z2866⟩⟩,⟨⟨(R u4 Z353 4),Z4386,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R u90 (R (R Z1339 u74 74) u89 89) 90) u122 122),(R Z5260 u109 109),(R (R u90 (R (R Z1339 u74 74) u89 89) 90) u122 122),(R (R u90 (R (R Z1339 u74 74) u89 89) 90) u122 122)⟩,⟨Z2220,Z6272,Z2220,Z2220⟩,⟨Z3200,Z7275,Z3200,Z3200⟩⟩,⟨⟨(R u14 Z658 14),(R Z4606 u120 120),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1568,(R Z5602 u96 96),Z1568,Z1568⟩,⟨Z2421,Z6602,Z2421,Z2421⟩,⟨Z3500,Z7643,Z3500,Z3500⟩⟩,⟨⟨(R u90 Z908 90),Z4919,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u4 Z1825 4),(R Z5737 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2714 u120 120),(R Z6828 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3737,Z7838,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R Z4989 u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),Z5810,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),(R Z6882 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4114,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1157,(R Z5134 u120 120),Z1157,Z1157⟩,⟨Z2033,Z6082,Z2033,Z2033⟩,⟨(R u57 Z2929 57),(R (R Z7094 u64 64) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4449 u96 96),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1429 91),Z5305,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u106 Z2272 106),Z6394,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3291,(R Z7352 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u16 Z715 16),(R Z4653 u112 112),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R u16 Z1612 16),(R (R Z5636 u96 96) u112 112),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6670 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3593,Z7683,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R Z5030 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1949,(R Z5842 u112 112),Z1949,Z1949⟩,⟨(R u53 Z2760 53),Z6920,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4174 u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1182,(R Z5175 u112 112),Z1182,Z1182⟩,⟨Z2083,(R Z6146 u74 74),Z2083,Z2083⟩,⟨Z3072,(R (R Z7157 u64 64) u74 74),Z3072,Z3072⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4498 u120 120),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R Z1496 u89 89),(R Z5525 u112 112),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2356,Z6474,Z2356,Z2356⟩,⟨Z3353,(R Z7387 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z755 u80 80),(R Z4671 u112 112),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R Z1734 u42 42),Z5660,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2623,Z6722,Z2623,Z2623⟩,⟨Z3641,Z7759,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3883,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,Z5050,Z1098,Z1098⟩,⟨Z1974,Z5954,Z1974,Z1974⟩,⟨(R u53 Z2818 53),(R Z6981 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z332,Z4234,Z332,Z332⟩,⟨(R Z1229 u96 96),(R (R Z5240 u96 96) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2189,Z6218,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7187 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z639,Z4542,Z639,Z639⟩,⟨(R u90 Z1533 90),Z5572,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2408,Z6542,Z2408,Z2408⟩,⟨Z3425,Z7593,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z849 65),(R Z4714 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z5720,Z1789,Z1789⟩,⟨Z2675,Z6767,Z2675,Z2675⟩,⟨Z3691,(R Z7816 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4076,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1124,(R Z5111 u120 120),Z1124,Z1124⟩,⟨Z2011,Z6020,Z2011,Z2011⟩,⟨(R Z2880 u64 64),(R Z7035 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4395 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1375 91),Z5265,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2228,Z6280,Z2228,Z2228⟩,⟨(R Z3207 u122 122),Z7287,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u16 (R u14 Z664 14) 16),(R (R Z4621 u109 109) u112 112),(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,⟨Z1577,(R Z5606 u96 96),Z1577,Z1577⟩,⟨Z2447,Z6618,Z2447,Z2447⟩,⟨Z3528,(R Z7651 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z940,(R Z4930 u112 112),Z940,Z940⟩,⟨(R u4 Z1834 4),Z5746,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2718 u120 120),Z6844,(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3756,(R Z7842 u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R Z4998 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1900 117),(R (R Z5818 u109 109) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2747 117),(R Z6891 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4122,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1163,(R Z5141 u112 112),Z1163,Z1163⟩,⟨Z2047,(R Z6098 u64 64),Z2047,Z2047⟩,⟨(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z7112 u74 74),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4455 u96 96) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1450,(R Z5509 u96 96),Z1450,Z1450⟩,⟨(R u106 Z2284 106),Z6414,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7358,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z743,(R (R Z4657 u112 112) u120 120),Z743,Z743⟩,⟨(R u16 Z1620 16),(R Z5640 u96 96),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2560,(R Z6688 u64 64),Z2560,Z2560⟩,⟨Z3611,(R Z7687 u64 64),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3866,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5036 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1959,(R Z5846 u112 112),Z1959,Z1959⟩,⟨(R u117 Z2784 117),Z6929,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z302,Z4186,Z302,Z302⟩,⟨Z1186,(R Z5188 u120 120),Z1186,Z1186⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6158 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3095,(R Z7163 u74 74),Z3095,Z3095⟩⟩,⟨⟨(R u68 Z581 68),Z4518,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1500,(R Z5538 u120 120),Z1500,Z1500⟩,⟨(R u14 Z2363 14),(R Z6492 u64 64),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3373,Z7393,Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z4678 u120 120),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R u106 Z1743 106),(R Z5685 u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2645,(R Z6732 u74 74),Z2645,Z2645⟩,⟨Z3647,(R Z7767 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3947 u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1105,Z5061,Z1105,Z1105⟩,⟨Z1981,Z5974,Z1981,Z1981⟩,⟨(R u53 Z2822 53),Z7005,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4243,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5244 u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2198,Z6238,Z2198,Z2198⟩,⟨Z3175,Z7228,Z3175,Z3175⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4590 u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1553,(R Z5589 u96 96),Z1553,Z1553⟩,⟨Z2412,Z6558,Z2412,Z2412⟩,⟨Z3469,Z7618,Z3469,Z3469⟩⟩,⟨⟨Z887,Z4726,Z887,Z887⟩,⟨Z1808,(R (R Z5728 u109 109) u120 120),Z1808,Z1808⟩,⟨Z2680,Z6776,Z2680,Z2680⟩,⟨Z3721,Z7824,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4090 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1128,(R Z5118 u96 96),Z1128,Z1128⟩,⟨Z2018,(R Z6030 u74 74),Z2018,Z2018⟩,⟨(R Z2885 u64 64),(R Z7048 u74 74),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z387,Z4414,Z387,Z387⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z5281 u120 120),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R Z2238 u123 123),(R Z6292 u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3233 u64 64),(R Z7292 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z668 14) 16),(R Z4626 u109 109),(R u16 (R u14 Z668 14) 16),(R u16 (R u14 Z668 14) 16)⟩,⟨Z1593,(R (R Z5621 u96 96) u120 120),Z1593,Z1593⟩,⟨(R (R Z2451 u109 109) u112 112),Z6630,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3536,Z7658,Z3536,Z3536⟩⟩,⟨⟨(R u91 Z954 91),(R Z4972 u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1848 68),(R Z5791 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),(R Z6855 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3762,(R Z7848 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),Z5007,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1913 117),(R (R Z5822 u109 109) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2752 117),(R (R Z6900 u64 64) u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z242 14),(R Z4138 u96 96),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1172,(R Z5161 u120 120),Z1172,Z1172⟩,⟨Z2055,(R Z6114 u74 74),Z2055,Z2055⟩,⟨(R u57 Z3000 57),(R Z7128 u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z541,(R Z4462 u96 96),Z541,Z541⟩,⟨Z1470,(R (R Z5514 u96 96) u112 112),Z1470,Z1470⟩,⟨Z2318,Z6434,Z2318,Z2318⟩,⟨Z3319,Z7366,Z3319,Z3319⟩⟩,⟨⟨Z747,(R Z4661 u112 112),Z747,Z747⟩,⟨(R u1 Z1672 1),(R Z5646 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2585,(R Z6700 u64 64),Z2585,Z2585⟩,⟨Z3617,Z7702,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3875,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5040 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1965,(R Z5850 u112 112),Z1965,Z1965⟩,⟨(R u117 Z2788 117),Z6967,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z316,(R Z4203 u96 96),Z316,Z316⟩,⟨Z1198,(R Z5227 u109 109),Z1198,Z1198⟩,⟨(R u106 Z2164 106),(R (R Z6168 u64 64) u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3099 u122 122) u123 123),(R (R Z7169 u64 64) u74 74),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4526 u112 112),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u14 Z1508 14),(R Z5555 u120 120),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6510,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3388,Z7499,Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4690,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u106 Z1755 106),(R Z5691 u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2661 u123 123),(R Z6739 u74 74),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3672,Z7791,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4054,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1114,(R Z5066 u112 112),Z1114,Z1114⟩,⟨Z1995,Z5986,Z1995,Z1995⟩,⟨(R u117 Z2846 117),(R Z7021 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4370 u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1325 90),(R Z5250 u109 109),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2215,Z6258,Z2215,Z2215⟩,⟨(R Z3182 u64 64),(R Z7256 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z4595 u112 112),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1561,(R Z5596 u96 96),Z1561,Z1561⟩,⟨Z2416,Z6570,Z2416,Z2416⟩,⟨Z3489,Z7637,Z3489,Z3489⟩⟩,⟨⟨(R u90 Z899 90),(R Z4908 u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1816,(R Z5733 u112 112),Z1816,Z1816⟩,⟨Z2695,Z6809,Z2695,Z2695⟩,⟨Z3729,Z7833,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4095 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1134,(R (R Z5123 u96 96) u120 120),Z1134,Z1134⟩,⟨Z2024,Z6046,Z2024,Z2024⟩,⟨(R u57 Z2918 57),(R Z7062 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4434 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1412,(R (R Z5288 u109 109) u120 120),Z1412,Z1412⟩,⟨Z2242,Z6362,Z2242,Z2242⟩,⟨Z3245,Z7334,Z3245,Z3245⟩⟩,⟨⟨(R u16 Z707 16),(R Z4638 u109 109),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u91 Z1597 91),(R (R (R Z5628 u96 96) u109 109) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u16 Z2461 16),Z6646,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3543,Z7673,Z3543,Z3543⟩⟩,⟨⟨Z966,(R Z4980 u96 96),Z966,Z966⟩,⟨(R u68 Z1857 68),(R Z5797 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2732 53),Z6870,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3780,(R Z7852 u64 64),Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32391 ok32391)
