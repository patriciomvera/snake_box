import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s25789 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864780748853870616) (lf 6789194546121779052586) (lf 57349)) (node (lf 31338833174537) (lf 774711497971826728) (lf 31338833174537) (lf 31338833174537)) (node (lf 7969930299079227113608) (lf 1044951123972915250) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315497005) (lf 7674584206371291693076) (lf 7315497005) (lf 7315497005))) (node (node (lf 92919001325703) (lf 864791194952532022) (lf 1153035865627951152) (lf 92919001325703)) (node (lf 130304007577771) (lf 1008900882987483180) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101206735) (lf 1153011673687425032) (lf 15101206735) (lf 15101206735)) (node (lf 16577781943) (lf 93469628776486) (lf 16577781943) (lf 16577781943))) (node (node (lf 44533509398541) (lf 7084306408210998558736) (lf 140751448539216) (lf 44533509398541)) (node (lf 7852040213) (lf 8265042170506912530496) (lf 7852040213) (lf 7852040213)) (node (lf 778267) (lf 15570108428) (lf 778267) (lf 778267)) (node (lf 3490073) (lf 17181474884) (lf 3490073) (lf 3490073))) (node (node (lf 1302683) (lf 7527091320773662916632) (lf 1302683) (lf 1302683)) (node (lf 175926222979120) (lf 950356288330924052) (lf 175926222979120) (lf 175926222979120)) (node (lf 8929278100447367282850) (lf 134153170223116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375457) (lf 882809991575666724) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597579) (lf 864780749256523806) (lf 8707691958588081111082) (lf 1597579)) (node (lf 128104447402149) (lf 7084369471799921393704) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 140752455139384) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960233) (lf 6567833605142233874452) (lf 16040960233) (lf 16040960233))) (node (node (lf 7379454317793767399558) (lf 123156241842234) (lf 1098981675117740082) (lf 7379454317793767399558)) (node (lf 26941189316623) (lf 1008911876090232878) (lf 26941189316623) (lf 26941189316623)) (node (lf 1990867) (lf 9002803816279254106120) (lf 1990867) (lf 1990867)) (node (lf 1153056760913527000) (lf 130853293113386) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 3422724115) (lf 1008885487811117072) (lf 1153035866970128452) (lf 3422724115)) (node (lf 105015642841239) (lf 109959619182664) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728667) (lf 1098968476816801804) (lf 1728667) (lf 1728667)) (node (lf 3162411) (lf 7674593222366639472676) (lf 3162411) (lf 3162411))) (node (node (lf 1288081172555055118) (lf 900803496814116888) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 581699) (lf 1827006) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1153002877996924942) (lf 16443613413) (lf 16443613413)) (node (lf 3178861) (lf 9003074047650059616292) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11074084997) (lf 1008898686447255592) (lf 9003056036550084984874) (lf 11074084997)) (node (lf 8560118009301034123428) (lf 7600977385056530694184) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028331806735) (lf 140753327775852) (lf 61028331806735) (lf 61028331806735)) (node (lf 17248886993) (lf 7674674278363839266836) (lf 17248886993) (lf 17248886993))) (node (node (lf 9887797121270329483274) (lf 927851487487967304) (lf 1153049059901898802) (lf 9887797121270329483274)) (node (lf 11215908654132681343016) (lf 100061195747382) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 103367511432038938879508502) (lf 1153029265873731592) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1720444884563640414) (lf 12752142386) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3691192343) (lf 7084261376612771282968) (lf 3691192343) (lf 3691192343)) (node (lf 3825541145) (lf 950357387037261832) (lf 3825541145) (lf 3825541145)) (node (lf 1040479) (lf 1044928579017981964) (lf 1040479) (lf 1040479)) (node (lf 3506491) (lf 6567833613938326896676) (lf 3506491) (lf 3506491))) (node (node (lf 1351717) (lf 756691604454309918) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 122608298524708) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 846773496498749454) (lf 16040911015) (lf 16040911015)) (node (lf 3539325) (lf 8781442903887011250214) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11208417415) (lf 107213927465004) (lf 8707691961886615994416) (lf 11208417415)) (node (lf 1053936882281627786) (lf 94563637608492) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1712209) (lf 1153002877594271752) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 1153049057888632852) (lf 16846315699) (lf 16846315699))) (node (node (lf 113810124955787) (lf 10939777108) (lf 8560226100085774745656) (lf 113810124955787)) (node (lf 7718002739) (lf 927847081589604410) (lf 7718002739) (lf 7718002739)) (node (lf 1777753) (lf 828743699054886924) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 13154877508) (lf 3293449) (lf 3293449))) (node (node (lf 84628054252196339615170568) (lf 756688308737998872) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1414197357163397146) (lf 116010825220108) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 876645) (lf 882803388063301644) (lf 876645) (lf 876645)) (node (lf 3424585) (lf 9002812838871671652388) (lf 3424585) (lf 3424585))) (node (node (lf 100616656707719) (lf 86867056214046) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877768) (lf 140748629205030) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908905) (lf 96766955749396) (lf 1908905) (lf 1908905)) (node (lf 878307490117713936) (lf 1044939578295517222) (lf 878307490117713936) (lf 878307490117713936))))) (node (node (node (node (lf 77978150488493595035746308) (lf 927848735823216664) (lf 9002803834970951778346) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 7379472340983537303592) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 1099000916571226162) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676909) (lf 846767999343181844) (lf 15906676909) (lf 15906676909))) (node (node (lf 92918464454789) (lf 927848737836482614) (lf 9003074054247129382960) (lf 92918464454789)) (node (lf 103915728511141) (lf 927841584031383598) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724066449) (lf 8560036922513145774088) (lf 114912724066449) (lf 114912724066449)) (node (lf 17249001705) (lf 127554489745446) (lf 17249001705) (lf 17249001705))) (node (node (lf 10035389090457605750792) (lf 8264898028930557345808) (lf 1098986073969557572) (lf 10035389090457605750792)) (node (lf 11437233557518980268054) (lf 8265060184905422045248) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1007643) (lf 2097164) (lf 1007643) (lf 1007643)) (node (lf 3490079) (lf 129757942218856) (lf 3490079) (lf 3490079))) (node (node (lf 10671579275) (lf 864774695634288664) (lf 10671579275) (lf 10671579275)) (node (lf 106115691389105) (lf 1044951121959649300) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258181) (lf 1098986069003108364) (lf 7047258181) (lf 7047258181)) (node (lf 3490145) (lf 1071961175925571620) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1089541) (lf 89620801552414) (lf 1062952877561839658) (lf 1089541)) (node (lf 128105521160359) (lf 927833887450021928) (lf 128105521160359) (lf 128105521160359)) (node (lf 59929625468941) (lf 17181597886) (lf 59929625468941) (lf 59929625468941)) (node (lf 17248936169) (lf 8560081965106489327636) (lf 17248936169) (lf 17248936169))) (node (node (lf 2885804043) (lf 13087260730) (lf 140750240497714) (lf 2885804043)) (node (lf 61026049810471) (lf 1008916274136809518) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762089264516544363790356) (lf 8707664918298619166728) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153056760108089528) (lf 101166881374256) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 12013723795) (lf 7527172381168909221904) (lf 9003056057440805912656) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1008918473160163404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 104464745021452) (lf 1810525) (lf 1810525)) (node (lf 3326251) (lf 6494019616045590200356) (lf 3326251) (lf 3326251))) (node (node (lf 999903581552459926) (lf 918817895323631640) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 15839518828) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 12617629710) (lf 16443547813) (lf 16443547813)) (node (lf 3162479) (lf 1153055656032239652) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221798021) (lf 94568939110444) (lf 1153052357899960362) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 8265069178910537269288) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100949364644900102929432590) (lf 140753864745076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153052362330144976) (lf 104466222317588) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 25840603766799) (lf 109964250038344) (lf 1153055656971763762) (lf 25840603766799)) (node (lf 11879686313) (lf 7527136373262611120182) (lf 11879686313) (lf 11879686313)) (node (lf 2023641) (lf 1153049057083326472) (lf 2023641) (lf 2023641)) (node (lf 17248821441) (lf 134152364916786) (lf 17248821441) (lf 17248821441))) (node (node (lf 10268893319) (lf 8264852997332330070040) (lf 10268893319) (lf 10268893319)) (node (lf 12416639145) (lf 1044951121154342920) (lf 12416639145) (lf 12416639145)) (node (lf 1826975) (lf 801737494051029004) (lf 1826975) (lf 1826975)) (node (lf 3408193) (lf 7231916400593078714404) (lf 3408193) (lf 3408193))) (node (node (lf 125905692598437) (lf 774706002963824670) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 1062972118612672548) (lf 15503794375) (lf 15503794375)) (node (lf 1621353597059760168) (lf 1153019370671587342) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3441023) (lf 7674647266661679644710) (lf 3441023) (lf 3441023)))) (node (node (node (lf 22541666230281) (lf 13086703662) (lf 882808892869345328) (lf 22541666230281)) (node (lf 26941055131685) (lf 7527136367765052981292) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 12617580552) (lf 53331750412361) (lf 53331750412361)) (node (lf 958565) (lf 91270471270436) (lf 958565) (lf 958565))) (node (node (lf 927820697673220230) (lf 7379382255796850196496) (lf 8781695115361749106744) (lf 927820697673220230)) (node (lf 1089971177395601554) (lf 927851479636181050) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288969) (lf 1062930883167813644) (lf 6510288969) (lf 6510288969)) (node (lf 3244301) (lf 15973449838) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462613) (lf 774702704428941336) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565935550622) (lf 116012436029452) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925349) (lf 1071954575231434764) (lf 1925349) (lf 1925349)) (node (lf 3408207) (lf 7674674287159932289060) (lf 3408207) (lf 3408207))) (node (node (lf 1035927981128999074) (lf 7527136360068471586846) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 110514274869385) (lf 950360688256548912) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 12751896596) (lf 7315742763) (lf 7315742763)) (node (lf 711652308504789016) (lf 1153029267886997542) (lf 711652308504789016) (lf 711652308504789016))))) (node (node (node (node (lf 1335429) (lf 1008913529116033048) (lf 7231925411090868355114) (lf 1335429)) (node (lf 57727112224777) (lf 774711503340535848) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 122608298688568) (lf 15772262603) (lf 15772262603)) (node (lf 69826438324303) (lf 6567806583544469602324) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 92919001391241) (lf 1008913531129298998) (lf 846777896961245234) (lf 92919001391241)) (node (lf 846773498580123812) (lf 105557411708974) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085524113) (lf 855777396815904776) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248985273) (lf 96768432144426) (lf 17248985273) (lf 17248985273))) (node (node (lf 114910844559503) (lf 8264916043329066860560) (lf 140751448555600) (lf 114910844559503)) (node (lf 105015777091763) (lf 927847084810944576) (lf 105015777091763) (lf 105015777091763)) (node (lf 1810635) (lf 801730896981164044) (lf 1810635) (lf 1810635)) (node (lf 3227941) (lf 17181802604) (lf 3227941) (lf 3227941))) (node (node (lf 14765211796) (lf 7527136356769936703512) (lf 14765211796) (lf 14765211796)) (node (lf 141300197728441) (lf 14161313828) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 1071984262045827084) (lf 7315693605) (lf 7315693605)) (node (lf 3195235) (lf 9002893903664964468772) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630585349) (lf 774711505823563816) (lf 1062953977073467434) (lf 4630585349)) (node (lf 128104984289445) (lf 7600923341861002149928) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323589) (lf 1098994320709419076) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248936113) (lf 6789203541226405904404) (lf 17248936113) (lf 17248936113))) (node (node (lf 11476885643) (lf 927848738507571264) (lf 1153029268692303922) (lf 11476885643)) (node (lf 26941189365777) (lf 112158642372654) (lf 26941189365777) (lf 26941189365777)) (node (lf 974937) (lf 8560117987306438590472) (lf 974937) (lf 974937)) (node (lf 8523833403) (lf 114361021104176) (lf 8523833403) (lf 8523833403))) (node (node (lf 1677893651) (lf 8265060158517142978576) (lf 1153055658985029712) (lf 1677893651)) (node (lf 1515577) (lf 1008919574685155406) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 1098969576328445964) (lf 6241820749) (lf 6241820749)) (node (lf 3326257) (lf 855777398694952996) (lf 3326257) (lf 3326257))) (node (node (lf 303139) (lf 1008889885857841176) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 1004393987374891044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 1153011674090078222) (lf 7047274535) (lf 7047274535)) (node (lf 3252619) (lf 1153014974235623462) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617368583) (lf 864785697394393132) (lf 8560090987698906873904) (lf 2617368583)) (node (lf 58827026571307) (lf 864785690750468140) (lf 58827026571307) (lf 58827026571307)) (node (lf 113813078204559) (lf 801715503818178568) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153052362061512880) (lf 1062953975597072404) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 43432789794823) (lf 1008918477656555596) (lf 882809992917844024) (lf 43432789794823)) (node (lf 106114751733905) (lf 864791192469504054) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728663) (lf 9529573388) (lf 1728663) (lf 1728663)) (node (lf 3227907) (lf 107764488110136) (lf 3227907) (lf 3227907))) (node (node (lf 10671546503) (lf 6715371531134182948888) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 116008409006092) (lf 12953526425) (lf 12953526425)) (node (lf 1585320401457348696) (lf 882802288551657484) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3547567) (lf 8781442902787499622436) (lf 3547567) (lf 3547567))) (node (node (lf 1026913085091496068) (lf 86867056115742) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 40136939708425) (lf 140751649669156) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353596925313064) (lf 1071961174449176590) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 13086605347) (lf 7231952430489609371686) (lf 13086605347) (lf 13086605347)))) (node (node (node (lf 79790579942186610048679940) (lf 10939433006) (lf 140750106263600) (lf 79790579942186610048679940)) (node (lf 59926403964965) (lf 864785694911365164) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388905489) (lf 129751499767816) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523800691) (lf 101166076067876) (lf 8523800691) (lf 8523800691))) (node (node (lf 1187857) (lf 6198817656675055681552) (lf 1153051259327840312) (lf 1187857)) (node (lf 3825623061) (lf 112155823800378) (lf 3825623061) (lf 3825623061)) (node (lf 1843417) (lf 11140382732) (lf 1843417) (lf 1843417)) (node (lf 3326223) (lf 13960200272) (lf 3326223) (lf 3326223))) (node (node (lf 972861642219094152) (lf 864774695634190360) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565935550622) (lf 17181597708) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925351) (lf 1044936275599491084) (lf 1925351) (lf 1925351)) (node (lf 3391829) (lf 9002839860469435924516) (lf 3391829) (lf 3391829))) (node (node (lf 1384489) (lf 864777998329970718) (lf 1384489) (lf 1384489)) (node (lf 119311039013061) (lf 1044957720908464176) (lf 119311039013061) (lf 119311039013061)) (node (lf 16846282987) (lf 17181081620) (lf 16846282987) (lf 16846282987)) (node (lf 878296495538143256) (lf 1153035864956862502) (lf 878296495538143256) (lf 878296495538143256))))) (node (node (node (node (lf 1335431) (lf 819744752982736926) (lf 9002812842170206535722) (lf 1335431)) (node (lf 57728185999369) (lf 927833887449923624) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 1062965522885083192) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 8560054943508725055508) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6198790635083801870468) (lf 109964249595962) (lf 8707691962986127622194) (lf 6198790635083801870468)) (node (lf 1062952877965025444) (lf 8456192046) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 696403) (lf 855780695350837256) (lf 696403) (lf 696403)) (node (lf 17248887001) (lf 12752076842) (lf 17248887001) (lf 17248887001))) (node (node (lf 936845489248256136) (lf 819734302656217104) (lf 1099008064202113132) (lf 936845489248256136)) (node (lf 105015777091735) (lf 918844280784126024) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056415) (lf 882795691481792524) (lf 2056415) (lf 2056415)) (node (lf 3211559) (lf 6789149506826970382372) (lf 3211559) (lf 3211559))) (node (node (lf 14765490324) (lf 864774699795087384) (lf 14765490324) (lf 14765490324)) (node (lf 1153027620231119024) (lf 14161428530) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906709733) (lf 140753326931980) (lf 15906709733) (lf 15906709733)) (node (lf 3211625) (lf 9002947946860493013028) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2483200005) (lf 819747502097350696) (lf 8707746001783609655338) (lf 2483200005)) (node (lf 101716705222793) (lf 7527172394363048755240) (lf 101716705222793) (lf 101716705222793)) (node (lf 1062970472298815690) (lf 1099005867393450088) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906709681) (lf 9002812830075578630164) (lf 15906709681) (lf 15906709681))) (node (node (lf 42334217707533) (lf 1008913531800387648) (lf 1153035865762168882) (lf 42334217707533)) (node (lf 35737416605737) (lf 8456405038) (lf 35737416605737) (lf 35737416605737)) (node (lf 778263) (lf 140750105935880) (lf 778263) (lf 778263)) (node (lf 208915397443676) (lf 134152230699056) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10268876933) (lf 79173293604880) (lf 1153055660595642472) (lf 10268876933)) (node (lf 35737953558553) (lf 950349690455752712) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843421) (lf 828755793682972684) (lf 1843421) (lf 1843421)) (node (lf 3424567) (lf 8707628904894762926116) (lf 3424567) (lf 3424567))) (node (node (lf 1351843) (lf 756691601904173086) (lf 1351843) (lf 1351843)) (node (lf 918844288368394372) (lf 950357388916310052) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257863) (lf 846770197963816974) (lf 15638257863) (lf 15638257863)) (node (lf 3375485) (lf 7231916401692590342182) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13355786375) (lf 107213927120940) (lf 1153019372953288752) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 7084369473998944649260) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191291231262545068174) (lf 6272559592575707807752) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 8707745989688981749780) (lf 16577896691) (lf 16577896691))) (node (node (lf 87420906365067) (lf 1008919579315667022) (lf 1098982775032021048) (lf 87420906365067)) (node (lf 864788446778294416) (lf 8265060179407863906358) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 2023623) (lf 738671705165299724) (lf 2023623) (lf 2023623)) (node (lf 3350935) (lf 130854232637496) (lf 3350935) (lf 3350935))) (node (node (lf 31337759285257) (lf 7527028270378879615000) (lf 31337759285257) (lf 31337759285257)) (node (lf 67623924949035) (lf 122606955347980) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564942040) (lf 140749299908620) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293509) (lf 846774597486788644) (lf 3293509) (lf 3293509))) (node (node (lf 88858040197222780681601030) (lf 819741999237611550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 122608298541094) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257833) (lf 1153052356020912142) (lf 15638257833) (lf 15638257833)) (node (lf 878288798419763216) (lf 1071960076548161574) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 79791760605869320014209028) (lf 123151745310766) (lf 8560172052492199690288) (lf 79791760605869320014209028)) (node (lf 59926672416781) (lf 927836086876094508) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027448525) (lf 6493992579054663139336) (lf 14027448525) (lf 14027448525)) (node (lf 2023667) (lf 127554355527716) (lf 2023667) (lf 2023667))) (node (node (lf 26939175854089) (lf 711647911599128592) (lf 134153170813044) (lf 26939175854089)) (node (lf 7852154901) (lf 123153758814266) (lf 7852154901) (lf 7852154901)) (node (lf 1777817) (lf 1540108) (lf 1777817) (lf 1777817)) (node (lf 3358995) (lf 16376119412) (lf 3358995) (lf 3358995))) (node (node (lf 972878684850651272) (lf 1008889885857529880) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 175926222979120) (lf 140751649488910) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925315) (lf 114361826410508) (lf 1925315) (lf 1925315)) (node (lf 3359067) (lf 1044938478649671716) (lf 3359067) (lf 3359067))) (node (node (lf 57727112241189) (lf 918821193858514974) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 1004403883919212594) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 6789140490831622602772) (lf 15772246187) (lf 15772246187)) (node (lf 819744752580083736) (lf 9003083055948826001446) (lf 819744752580083736) (lf 819744752580083736)))))) (node (node (node (node (node (lf 90117) (lf 878307490654584856) (lf 846773498377797674) (lf 90117)) (node (lf 57728185999399) (lf 6715389554328785485864) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560226109437932765320) (lf 1044957721042681906) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429720636300764741676) (lf 8707601874500905631764) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 110511187370119) (lf 878307492667850806) (lf 8707908134668730171440) (lf 110511187370119)) (node (lf 103915460059301) (lf 100059450884142) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085573265) (lf 6494001586253917896712) (lf 123709085573265) (lf 123709085573265)) (node (lf 17249001717) (lf 96768163708966) (lf 17249001717) (lf 17249001717))) (node (node (lf 44533509398537) (lf 7379454313390888255504) (lf 140753059151976) (lf 44533509398537)) (node (lf 1387172460663029780) (lf 900825487046672448) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 680011) (lf 15838576652) (lf 680011) (lf 680011)) (node (lf 3359007) (lf 127557308317776) (lf 3359007) (lf 3359007))) (node (node (lf 1269907) (lf 819738700702728216) (lf 1269907) (lf 1269907)) (node (lf 106115691421881) (lf 950360686377500692) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876069) (lf 17181425676) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 936853187104210980) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335443) (lf 878307491057238046) (lf 9002839863767970807850) (lf 1335443)) (node (lf 97318121824393) (lf 819747496795750440) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162573) (lf 134154580099188) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936173) (lf 6789194534027151147028) (lf 17248936173) (lf 17248936173))) (node (node (lf 7379454317793767399556) (lf 123151745310778) (lf 140750106279986) (lf 7379454317793767399556)) (node (lf 61026184060967) (lf 105561572507694) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728659) (lf 1153018270757289992) (lf 1728659) (lf 1728659)) (node (lf 1153056760913526968) (lf 134151828045866) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 82814444134824463330082835) (lf 79173293391888) (lf 1153049061109858372) (lf 82814444134824463330082835)) (node (lf 135802505322675) (lf 1008916276150272072) (lf 135802505322675) (lf 135802505322675)) (node (lf 2056395) (lf 140748494503948) (lf 2056395) (lf 2056395)) (node (lf 3195179) (lf 8560036937906308562980) (lf 3195179) (lf 3195179))) (node (node (lf 1288081172555022350) (lf 7600977376260437671960) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1614019) (lf 14161576004) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 91268994875406) (lf 15906676933) (lf 15906676933)) (node (lf 3244397) (lf 1153051257985663012) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221568645) (lf 1008913530189774888) (lf 1153049059365027882) (lf 13221568645)) (node (lf 8560081976655523119240) (lf 918826688598081576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100949364644900102929465414) (lf 140753461993582) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248886961) (lf 8707691946493453205524) (lf 17248886961) (lf 17248886961))) (node (node (lf 9887797121270128132100) (lf 109964249694280) (lf 9003074055346641010738) (lf 9887797121270128132100)) (node (lf 11215841098488869093392) (lf 1008906378532044854) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777875) (lf 8560226073697495678984) (lf 1777875) (lf 1777875)) (node (lf 14093884496544902529118) (lf 107764085456946) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3691241495) (lf 7526983234382605828120) (lf 3691241495) (lf 3691241495)) (node (lf 35737953443865) (lf 1004400582565707784) (lf 35737953443865) (lf 35737953443865)) (node (lf 778271) (lf 1062942977795899404) (lf 778271) (lf 778271)) (node (lf 3522875) (lf 6789194542823244169252) (lf 3522875) (lf 3522875))) (node (node (lf 3020234789) (lf 8264898036627138740254) (lf 3020234789) (lf 3020234789)) (node (lf 5302198343) (lf 1044951123033391140) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 8781442890692871716878) (lf 15503777959) (lf 15503777959)) (node (lf 3359103) (lf 9002803832771928522790) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13356032135) (lf 100066497314862) (lf 8781478938181588418608) (lf 13356032135)) (node (lf 1053936882281627786) (lf 1008900880973905964) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535523156041) (lf 93467615510536) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056519836713138) (lf 9003074038853966594068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 113810124955783) (lf 13087260756) (lf 8781587028970692018232) (lf 113810124955783)) (node (lf 63225610002451) (lf 105558753935418) (lf 63225610002451) (lf 63225610002451)) (node (lf 6510288981) (lf 104463536914444) (lf 6510288981) (lf 6510288981)) (node (lf 3326217) (lf 13960183888) (lf 3326217) (lf 3326217))) (node (node (lf 10330573028832560988168) (lf 774702701878804504) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559213) (lf 122607894986764) (lf 12953559213) (lf 12953559213)) (node (lf 876647) (lf 936846584397053964) (lf 876647) (lf 876647)) (node (lf 3391821) (lf 1153019372147982372) (lf 3391821) (lf 3391821))) (node (node (lf 127004935774343) (lf 1008893184392511518) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485861384) (lf 140752454991910) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638012073) (lf 97866467393556) (lf 15638012073) (lf 15638012073)) (node (lf 1008913528579162128) (lf 140750240399398) (lf 1008913528579162128) (lf 1008913528579162128))))) (node (node (node (node (lf 1106053) (lf 89620398899224) (lf 1153018273038991402) (lf 1106053)) (node (lf 57727649128485) (lf 7600833269868454576168) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 140751649783858) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 855775198597922836) (lf 15906480301) (lf 15906480301))) (node (node (lf 92919001325701) (lf 100066497560630) (lf 1153051258790969392) (lf 92919001325701)) (node (lf 130304007577765) (lf 100061195714606) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556881) (lf 8781397851398063046664) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249001657) (lf 129753513033766) (lf 17249001657) (lf 17249001657))) (node (node (lf 10035389090457605734408) (lf 756683910691487760) (lf 140750643249220) (lf 10035389090457605734408)) (node (lf 11437512781245968695334) (lf 918839885556187200) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 104576584825608356753915930) (lf 747687700647411724) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522847) (lf 134155988795496) (lf 3522847) (lf 3522847))) (node (node (lf 12684845205) (lf 83568521330712) (lf 12684845205) (lf 12684845205)) (node (lf 141300197744825) (lf 1044957719029415956) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258149) (lf 140750642249740) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 1098982773689843748) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 107212987596830) (lf 1071960076816597034) (lf 872488965)) (node (lf 128104447402121) (lf 92364614352936) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 17181696190) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927441) (lf 8707655917696434176020) (lf 16040927441) (lf 16040927441))) (node (node (lf 10403045515) (lf 900827140743299136) (lf 7674728338052042227762) (lf 10403045515)) (node (lf 61026049810447) (lf 927853678659469358) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762974726248130400632852) (lf 8781451894593591590920) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153055660596461752) (lf 12617908272) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12013756563) (lf 900799095949033488) (lf 1153049061915164752) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 112158642438220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 882796790993436684) (lf 6510321749) (lf 6510321749)) (node (lf 3178801) (lf 6567806592340562624548) (lf 3178801) (lf 3178801))) (node (node (lf 999903581552459918) (lf 927825091759816728) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 46734412161093) (lf 16376389748) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 114358739402766) (lf 15369543845) (lf 15369543845)) (node (lf 3211631) (lf 6567806593440074252326) (lf 3211631) (lf 3211631)))) (node (node (node (lf 882795696851320965) (lf 107213926809644) (lf 1153055656434892842) (lf 882795696851320965)) (node (lf 1400875) (lf 1008898681950863400) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 666607512983797768) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1153052362330144944) (lf 1098981673104474132) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 43432789811215) (lf 927853686511222860) (lf 104466222612536) (lf 43432789811215)) (node (lf 106114751766673) (lf 7600923349557583544374) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777815) (lf 1153051256106614792) (lf 1777815) (lf 1777815)) (node (lf 17248821441) (lf 17181327410) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282175639) (lf 711652312464211992) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 1044957718224109576) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 828759092217905164) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 7674638258362913259556) (lf 3440961) (lf 3440961))) (node (node (lf 774711505958748292) (lf 8264916051025648255006) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13490512007) (lf 1071972720797663268) (lf 13490512007) (lf 13490512007)) (node (lf 13282128667113555558440) (lf 8781478919489890746382) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473791) (lf 8560090982201348735014) (lf 3473791) (lf 3473791)))) (node (node (node (lf 40133852274697) (lf 107215269134382) (lf 936852088397889584) (lf 40133852274697)) (node (lf 26941055131661) (lf 7600923344060025405484) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523123217) (lf 12751798280) (lf 44535523123217) (lf 44535523123217)) (node (lf 958549) (lf 93469494558756) (lf 958549) (lf 958549))) (node (node (lf 927828394321764490) (lf 684626313834856464) (lf 9003056044246666379320) (lf 927828394321764490)) (node (lf 133052920774802) (lf 109956800512058) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510288921) (lf 1098959680723648524) (lf 6510288921) (lf 6510288921)) (node (lf 3293453) (lf 16376103028) (lf 3293453) (lf 3293453))) (node (node (lf 101715094446217) (lf 8264916047727113371672) (lf 101715094446217) (lf 101715094446217)) (node (lf 12886466742) (lf 129756532932620) (lf 12886466742) (lf 12886466742)) (node (lf 1990885) (lf 1098976173398310924) (lf 1990885) (lf 1990885)) (node (lf 3457359) (lf 8560118002699601379364) (lf 3457359) (lf 3457359))) (node (node (lf 1035920284480454790) (lf 7600923336363444011038) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035271) (lf 1004403883784994864) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960491) (lf 127553281785876) (lf 7449960491) (lf 7449960491)) (node (lf 878288798956634136) (lf 8560226090190170095654) (lf 878288798956634136) (lf 878288798956634136))))) (node (node (node (node (lf 1597573) (lf 107212585287704) (lf 8560090984400371990570) (lf 1597573)) (node (lf 31339370061833) (lf 92362869424168) (lf 31339370061833) (lf 31339370061833)) (node (lf 13758980235) (lf 950367285863284792) (lf 13758980235) (lf 13758980235)) (node (lf 69826438324271) (lf 6789167512429386874900) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 110511187435657) (lf 107214598553654) (lf 855785096215986226) (lf 110511187435657)) (node (lf 1062946280693907620) (lf 112155286781998) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027399313) (lf 1153014972222357512) (lf 14027399313) (lf 14027399313)) (node (lf 16443580633) (lf 97867943788586) (lf 16443580633) (lf 16443580633))) (node (node (lf 114910844559497) (lf 79170474721296) (lf 1071984267414585448) (lf 114910844559497)) (node (lf 101717107957927) (lf 1008911876090396736) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056413) (lf 828752495148040204) (lf 2056413) (lf 2056413)) (node (lf 3309861) (lf 17181868148) (lf 3309861) (lf 3309861))) (node (node (lf 120958896783508) (lf 7600923333064909127704) (lf 120958896783508) (lf 120958896783508)) (node (lf 141300197728433) (lf 14161362986) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564549) (lf 1099005860212703244) (lf 7852564549) (lf 7852564549)) (node (lf 3309923) (lf 1153029267752779812) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1409392645) (lf 878296496611885096) (lf 1098982774092496938) (lf 1409392645)) (node (lf 101716168319113) (lf 864783493069537320) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898132676) (lf 140751649931332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040730801) (lf 855781795667787796) (lf 16040730801) (lf 16040730801))) (node (node (lf 13624500363) (lf 105564055699520) (lf 8560226096787239862322) (lf 13624500363)) (node (lf 35737416622121) (lf 1008919572671741998) (lf 35737416622121) (lf 35737416622121)) (node (lf 729111) (lf 1153022668803866632) (lf 729111) (lf 729111)) (node (lf 16846307562) (lf 127555160834096) (lf 16846307562) (lf 16846307562))) (node (node (lf 46730922074131) (lf 918813497277120528) (lf 1153051262549065832) (lf 46730922074131)) (node (lf 4362543159) (lf 123153758814292) (lf 4362543159) (lf 4362543159)) (node (lf 761941) (lf 140748628738060) (lf 761941) (lf 761941)) (node (lf 3506485) (lf 7231889378995314442276) (lf 3506485) (lf 3506485))) (node (node (lf 319523) (lf 83571340115992) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 1004396186398179364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 855775198195269646) (lf 7449927719) (lf 7449927719)) (node (lf 3449251) (lf 6567833615037838524454) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9597689991) (lf 864785690951942188) (lf 8707664940288851722288) (lf 9597689991)) (node (lf 90067113590792198824411146) (lf 94563637510188) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131405532717199) (lf 1098953083653816328) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153051262549885104) (lf 1071961174851829780) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 43433863667727) (lf 1008918479804039244) (lf 936853188446388280) (lf 43433863667727)) (node (lf 12953460905) (lf 7527172402059630149686) (lf 12953460905) (lf 12953460905)) (node (lf 1827015) (lf 801718802353078284) (lf 1827015) (lf 1827015)) (node (lf 3252619) (lf 114361557975096) (lf 3252619) (lf 3252619))) (node (node (lf 12282224791) (lf 756688304174596120) (lf 12282224791) (lf 12282224791)) (node (lf 12416524441) (lf 1728524) (lf 12416524441) (lf 12416524441)) (node (lf 1585320401457348688) (lf 1044931877552914444) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178821) (lf 9002803831672416895012) (lf 3178821) (lf 3178821))) (node (node (lf 1026915284114751620) (lf 1008893184392413214) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 140752454975524) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908967) (lf 1153035863346249742) (lf 1908967) (lf 1908967)) (node (lf 107214597963811) (lf 8560118003799113007142) (lf 107214597963811) (lf 107214597963811)))) (node (node (node (lf 79791760605864921497911300) (lf 13086916654) (lf 1044939578966605872) (lf 79791760605864921497911300)) (node (lf 59926403964941) (lf 900814489111822380) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395921) (lf 130851011411976) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986896951) (lf 12617809956) (lf 7986896951) (lf 7986896951))) (node (node (lf 9346855575561) (lf 6715326490739862650896) (lf 1153052358839484472) (lf 9346855575561)) (node (lf 7852204083) (lf 1008919572671742010) (lf 7852204083) (lf 7852204083)) (node (lf 15101272217) (lf 11408850956) (lf 15101272217) (lf 15101272217)) (node (lf 3375377) (lf 15570813032) (lf 3375377) (lf 3375377))) (node (node (lf 972878684850667668) (lf 918817891967942680) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819284126) (lf 17181696012) (lf 12819284126) (lf 12819284126)) (node (lf 1990887) (lf 1062950674377408524) (lf 1990887) (lf 1990887)) (node (lf 3490133) (lf 1153022670682914852) (lf 3490133) (lf 3490133))) (node (node (lf 26940786663461) (lf 8265042151815214858270) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035269) (lf 1071979318672736304) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 6272631656766815633428) (lf 16040943819) (lf 16040943819)) (node (lf 83565971005464) (lf 9003056034351061729318) (lf 83565971005464) (lf 83565971005464))))) (node (node (node (node (lf 1597575) (lf 878301993499017246) (lf 1153019372550635562) (lf 1597575)) (node (lf 97318121824421) (lf 1008898681950552104) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710789) (lf 1062972119954849848) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584176538449985582) (lf 8707628896098669903892) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7379382255801213173892) (lf 112163272884282) (lf 9002839868166017318962) (lf 7379382255801213173892)) (node (lf 26941189349415) (lf 918839882200645678) (lf 26941189349415) (lf 26941189349415)) (node (lf 942163) (lf 7674638242969750470664) (lf 942163) (lf 942163)) (node (lf 17248886969) (lf 107763548586026) (lf 17248886969) (lf 17248886969))) (node (node (lf 114361021636750) (lf 8264961079325340647440) (lf 1099009163713740910) (lf 114361021636750)) (node (lf 101717107859607) (lf 927851480038883400) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826971) (lf 1044925280483049484) (lf 1826971) (lf 1826971)) (node (lf 3227943) (lf 846768000416923684) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 7527172385566955733016) (lf 1302559) (lf 1302559)) (node (lf 1153027620096901296) (lf 1728700) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443580645) (lf 140753461166092) (lf 16443580645) (lf 16443580645)) (node (lf 3228009) (lf 1153035864822644772) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630683653) (lf 92362869375011) (lf 8781532978078582079530) (lf 4630683653)) (node (lf 128104984289417) (lf 900812290088566824) (lf 128104984289417) (lf 128104984289417)) (node (lf 1062970472097464516) (lf 140753059340392) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17248919761) (lf 1153019371074240532) (lf 17248919761) (lf 17248919761))) (node (node (lf 9887652990688889487364) (lf 105564056043584) (lf 8707908135768241799218) (lf 9887652990688889487364)) (node (lf 35737416605713) (lf 123153758814254) (lf 35737416605713) (lf 35737416605713)) (node (lf 974919) (lf 882809989696618504) (lf 974919) (lf 974919)) (node (lf 1711434936395595868) (lf 17181311024) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 83572884127876) (lf 1008885489824694288) (lf 1153052362329145452) (lf 83572884127876)) (node (lf 31339772715033) (lf 1004392885984198664) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810637) (lf 103365501861900) (lf 1810637) (lf 1810637)) (node (lf 3506487) (lf 8781415881189735350308) (lf 3506487) (lf 3506487))) (node (node (lf 1368227) (lf 756691602709479454) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 1004400584444756004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 855777397218557966) (lf 15638257831) (lf 15638257831)) (node (lf 3391869) (lf 7674638259462424887334) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10134610055) (lf 1008900885470511148) (lf 846777896827027504) (lf 10134610055)) (node (lf 129204227498123) (lf 819749695819005996) (lf 129204227498123) (lf 129204227498123)) (node (lf 8781650092566125297806) (lf 6493920521460625080328) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 1153029266679037972) (lf 16846332147) (lf 16846332147))) (node (node (lf 113809185431691) (lf 113262784921678) (lf 140750240546872) (lf 113809185431691)) (node (lf 1466419) (lf 1008906378532257846) (lf 1466419) (lf 1466419)) (node (lf 1630359) (lf 765693303332175884) (lf 1630359) (lf 1630359)) (node (lf 3178761) (lf 134152767569976) (lf 3178761) (lf 3178761))) (node (node (lf 10330428896601853558792) (lf 7600815246673852039192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1414162721943142426) (lf 116010288283660) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1153045214564942032) (lf 828760191729549324) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3342661) (lf 855781796741529636) (lf 3342661) (lf 3342661))) (node (node (lf 88859811120685952419553314) (lf 8264961087021922041886) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259970569) (lf 1044951123167608870) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908965) (lf 1153055654555844622) (lf 1908965) (lf 1908965)) (node (lf 107212047761424) (lf 1098981674312433702) (lf 107212047761424) (lf 107212047761424)))) (node (node (node (lf 84122371432583) (lf 123158389325870) (lf 8707746005082144538672) (lf 84122371432583)) (node (lf 59926403915789) (lf 8265069181109560524844) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858316945) (lf 6789140484234552836104) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023655) (lf 129753378816036) (lf 2023655) (lf 2023655))) (node (node (lf 44533509398543) (lf 711647914417700880) (lf 17181425852) (lf 44533509398543)) (node (lf 3825508373) (lf 7527172407557188288576) (lf 3825508373) (lf 3825508373)) (node (lf 761931) (lf 1556492) (lf 761931) (lf 761931)) (node (lf 3375385) (lf 2097342) (lf 3375385) (lf 3375385))) (node (node (lf 2080595987) (lf 83571339804696) (lf 2080595987) (lf 2080595987)) (node (lf 21475369016) (lf 140752454795278) (lf 21475369016) (lf 21475369016)) (node (lf 1925283) (lf 129754989428748) (lf 1925283) (lf 1925283)) (node (lf 3391835) (lf 1062952877159186468) (lf 3391835) (lf 3391835))) (node (node (lf 31339370061863) (lf 1008893184392724510) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107668971721) (lf 116011094655026) (lf 128107668971721) (lf 128107668971721)) (node (lf 9224444023324234301610) (lf 846766899831537684) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 878301993096364056) (lf 1153052357631524902) (lf 878301993096364056) (lf 878301993096364056)))))) (node (node (node (node (node (lf 90119) (lf 900827138058944536) (lf 7231916403891613597738) (lf 90119)) (node (lf 57727112241161) (lf 774711498777133096) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 1062965522482430002) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726061) (lf 9002749779680795328532) (lf 15906726061) (lf 15906726061))) (node (node (lf 110512261111943) (lf 900827140072210486) (lf 9003056039848619868208) (lf 110512261111943)) (node (lf 130303739125925) (lf 864791188308672558) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448465) (lf 6789149491433807593480) (lf 14027448465) (lf 14027448465)) (node (lf 16577896681) (lf 101166210285606) (lf 16577896681) (lf 16577896681))) (node (node (lf 10035389073414974177288) (lf 7527028265980833103888) (lf 936856487383924804) (lf 10035389073414974177288)) (node (lf 1499191) (lf 7600977398250670227520) (lf 1499191) (lf 1499191)) (node (lf 1007691) (lf 15972810764) (lf 1007691) (lf 1007691)) (node (lf 3408159) (lf 134154378182736) (lf 3408159) (lf 3408159))) (node (node (lf 1269899) (lf 8264961083723387158552) (lf 1269899) (lf 1269899)) (node (lf 106115691421873) (lf 950367283447365652) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315726437) (lf 1044942872669356044) (lf 7315726437) (lf 7315726437)) (node (lf 3440993) (lf 1044939578161299492) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597587) (lf 900827138461597726) (lf 1153022671085568042) (lf 1597587)) (node (lf 128104984289447) (lf 8264961092519480180776) (lf 128104984289447) (lf 128104984289447)) (node (lf 59929625468997) (lf 127558315655272) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960209) (lf 855780696156143636) (lf 16040960209) (lf 16040960209))) (node (node (lf 1006739467) (lf 123158389325882) (lf 936853188043735090) (lf 1006739467)) (node (lf 61026184060943) (lf 918844280247222318) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135043605) (lf 7231925392399170682888) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153056760913395896) (lf 17181261866) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10134659219) (lf 864770298930003984) (lf 1153051260133146692) (lf 10134659219)) (node (lf 135801968418983) (lf 927853679062138956) (lf 135801968418983) (lf 135801968418983)) (node (lf 1663131) (lf 792724797103849484) (lf 1663131) (lf 1663131)) (node (lf 3244331) (lf 8781397866791225835556) (lf 3244331) (lf 3244331))) (node (node (lf 105014032031887) (lf 918817892505059352) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630403) (lf 15570985064) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 96766553096206) (lf 15906676901) (lf 15906676901)) (node (lf 3309933) (lf 9003083054849314373668) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11074183301) (lf 92369916510248) (lf 9003074050948594499626) (lf 11074183301)) (node (lf 8560118005452542083208) (lf 8265060171711282511912) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100948774286038799349235726) (lf 140753462091886) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15638077617) (lf 9002839851673342902292) (lf 15638077617) (lf 15638077617))) (node (node (lf 9887797121270329483268) (lf 1008916278633300040) (lf 1153051258925187122) (lf 9887797121270329483268)) (node (lf 106114751766697) (lf 100064014319670) (lf 106114751766697) (lf 106114751766697)) (node (lf 1827033) (lf 1153035862943596552) (lf 1827033) (lf 1827033)) (node (lf 2105569) (lf 114361155321906) (lf 2105569) (lf 2105569))) (node (node (lf 10268893331) (lf 7600770210677578252312) (lf 10268893331) (lf 10268893331)) (node (lf 12953526455) (lf 950360685572194312) (lf 12953526455) (lf 12953526455)) (node (lf 1843423) (lf 1098971775351734284) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 846773497975144484) (lf 3350935) (lf 3350935))) (node (node (lf 88255274378863047984037892) (lf 756691607272882206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 1044957720103157796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 8560090969007209201678) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 1153018272770555942) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 107214597963822) (lf 9002839867066505691184) (lf 1122313)) (node (lf 128654337392778) (lf 94566456180780) (lf 128654337392778) (lf 128654337392778)) (node (lf 53331750412365) (lf 96766150443016) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 1153051256911921172) (lf 2007157) (lf 2007157))) (node (node (lf 711647915559436422) (lf 123156242088032) (lf 9002947957855609290808) (lf 711647915559436422)) (node (lf 100067571941522) (lf 1008911876090232890) (lf 100067571941522) (lf 100067571941522)) (node (lf 5973385289) (lf 882786895388639244) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 15570796648) (lf 3178765) (lf 3178765))) (node (node (lf 10330573028832560971784) (lf 774702702684110872) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12886450348) (lf 14966833164) (lf 12886450348) (lf 12886450348)) (node (lf 106994141370981130044981282) (lf 1044932977064558604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490125) (lf 846777896021721124) (lf 3490125) (lf 3490125))) (node (node (lf 127005875298439) (lf 86869874786334) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614661) (lf 1004399485335765034) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638012073) (lf 101165002326036) (lf 15638012073) (lf 15638012073)) (node (lf 107212048416784) (lf 8560172046994641551398) (lf 107212048416784) (lf 107212048416784))))) (node (node (node (node (lf 1138821) (lf 107212584943640) (lf 6789203553321033809962) (lf 1138821)) (node (lf 31338833158153) (lf 774711500521963560) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231115) (lf 140752455090226) (lf 5302231115) (lf 5302231115)) (node (lf 1067481769849749676) (lf 1153012774004375572) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 110511187370117) (lf 107214598209590) (lf 9003083061446384140336) (lf 110511187370117)) (node (lf 130304812916909) (lf 1008906378532012078) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432081) (lf 1153012773199069192) (lf 14027432081) (lf 14027432081)) (node (lf 17248985321) (lf 130853024677926) (lf 17248985321) (lf 17248985321))) (node (node (lf 97316511015049) (lf 7084324422609508073488) (lf 1044949475510779984) (lf 97316511015049)) (node (lf 11437512781245968695318) (lf 927847081992372288) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1827037) (lf 765702099425329164) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 17181769832) (lf 3178789) (lf 3178789))) (node (node (lf 14832607381) (lf 1008889885857628184) (lf 14832607381) (lf 14832607381)) (node (lf 141300197744817) (lf 1062965520469164052) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852630117) (lf 1098992666072973324) (lf 7852630117) (lf 7852630117)) (node (lf 3539297) (lf 140750240383012) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409359877) (lf 1008913529518686238) (lf 140750106214442) (lf 1409359877)) (node (lf 101716705222821) (lf 92367432925224) (lf 101716705222821) (lf 101716705222821)) (node (lf 130306155323595) (lf 950373883738456132) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040927409) (lf 9002803822876323872788) (lf 16040927409) (lf 16040927409))) (node (node (lf 11476787339) (lf 918839888039215168) (lf 8560172053591711318066) (lf 11476787339)) (node (lf 61026049777679) (lf 112155823800366) (lf 61026049777679) (lf 61026049777679)) (node (lf 729171) (lf 1153019370268934152) (lf 729171) (lf 729171)) (node (lf 1040507) (lf 12752126000) (lf 1040507) (lf 1040507))) (node (node (lf 7748434236364146507923) (lf 8265042144118633463824) (lf 1153051260938453072) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 1008918475173527628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 1044926379994693644) (lf 6510321741) (lf 6510321741)) (node (lf 3211569) (lf 6789167521225479897124) (lf 3211569) (lf 3211569))) (node (node (lf 999903581552427150) (lf 8265069170114444247064) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 55530505183301) (lf 2097363) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 130851414065166) (lf 1892455) (lf 1892455)) (node (lf 3342703) (lf 8560054953404329705510) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1006706695) (lf 94568939208748) (lf 6789203556619568693296) (lf 1006706695)) (node (lf 32438747504683) (lf 1008898683964227624) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858267791) (lf 9126903816) (lf 114912858267791) (lf 114912858267791)) (node (lf 1071986469257216176) (lf 882809990501924884) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 43433863553039) (lf 112161125466188) (lf 1098981675520393272) (lf 43433863553039)) (node (lf 12953460909) (lf 864791189650931766) (lf 12953460909) (lf 12953460909)) (node (lf 1728711) (lf 1153052355618258952) (lf 1728711) (lf 1728711)) (node (lf 3162371) (lf 12617973816) (lf 3162371) (lf 3162371))) (node (node (lf 10671546515) (lf 6346436649659320827928) (lf 10671546515) (lf 10671546515)) (node (lf 106115288604825) (lf 140751649439752) (lf 106115288604825) (lf 106115288604825)) (node (lf 12986944728738600517712) (lf 103365904564236) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506497) (lf 8560081973902582349860) (lf 3506497) (lf 3506497))) (node (node (lf 1026915284316102818) (lf 86865311285278) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8486430125394151096454) (lf 1098994318561935396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282128667113555558440) (lf 1071960074937548814) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506559) (lf 8781451911086266007590) (lf 3506559) (lf 3506559)))) (node (node (node (lf 40134926016521) (lf 109964249595950) (lf 1062952877964492848) (lf 40134926016521)) (node (lf 59926672416811) (lf 864785692092792876) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412305) (lf 107761266884616) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443654372) (lf 96768029491236) (lf 16443654372) (lf 16443654372))) (node (node (lf 927828394321764486) (lf 8264825971336519286800) (lf 1153049060304551992) (lf 927828394321764486)) (node (lf 1089971177395601554) (lf 1008916274136809530) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973286937) (lf 140747420631052) (lf 5973286937) (lf 5973286937)) (node (lf 3326221) (lf 2097340) (lf 3326221) (lf 3326221))) (node (node (lf 119309428007061) (lf 819738698689396760) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565935550622) (lf 129757338238988) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876163) (lf 140749434142732) (lf 1876163) (lf 1876163)) (node (lf 3539279) (lf 8707691955289546227748) (lf 3539279) (lf 3539279))) (node (node (lf 8486322021408760414342) (lf 864777995511398430) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614601) (lf 122608298623024) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 129752305074196) (lf 15906726091) (lf 15906726091)) (node (lf 878294296514854936) (lf 8781587019075087368230) (lf 878294296514854936) (lf 878294296514854936))))) (node (node (node (node (lf 1138823) (lf 878296495940796446) (lf 8707664936990316838954) (lf 1138823)) (node (lf 57728186064937) (lf 864783491727212584) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893197963) (lf 1044951124375568440) (lf 13893197963) (lf 13893197963)) (node (lf 69826438094895) (lf 855777397621211156) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 110512261177481) (lf 105564055535674) (lf 7674674294856513683506) (lf 110512261177481)) (node (lf 1062952877965025450) (lf 5637619758) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 15101206673) (lf 6567833598545164107784) (lf 15101206673) (lf 15101206673)) (node (lf 16443580601) (lf 101166478721066) (lf 16443580601) (lf 16443580601))) (node (node (lf 96766755192968) (lf 1008885487811018768) (lf 1099005865178857576) (lf 96766755192968)) (node (lf 101717107957911) (lf 105561572671552) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810587) (lf 103365099159564) (lf 1810587) (lf 1810587)) (node (lf 3326245) (lf 6272640672762163413028) (lf 3326245) (lf 3326245))) (node (node (lf 14765490330) (lf 864774696976515096) (lf 14765490330) (lf 14765490330)) (node (lf 141300197695665) (lf 14161412144) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564517) (lf 140753058463756) (lf 7852564517) (lf 7852564517)) (node (lf 3342691) (lf 8560226089090658467876) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2483134469) (lf 92369915854888) (lf 140750240432170) (lf 2483134469)) (node (lf 128105521160357) (lf 8265006128515753967656) (lf 128105521160357) (lf 128105521160357)) (node (lf 990906280989769924) (lf 1062965524495695952) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17248919785) (lf 7674647256766074994708) (lf 17248919785) (lf 17248919785))) (node (node (lf 909820593553129611) (lf 107215269298240) (lf 8781587025672157134898) (lf 909820593553129611)) (node (lf 26941189333009) (lf 113258154016814) (lf 26941189333009) (lf 26941189333009)) (node (lf 680007) (lf 104466222219272) (lf 680007) (lf 680007)) (node (lf 1711434936395595868) (lf 129754184122416) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5704458261) (lf 8265069165716397735952) (lf 9003083092232709718120) (lf 5704458261)) (node (lf 3825655849) (lf 950340894362599432) (lf 3825655849) (lf 3825655849)) (node (lf 761933) (lf 792726996127137804) (lf 761933) (lf 761933)) (node (lf 3359031) (lf 7674611236765148987428) (lf 3359031) (lf 3359031))) (node (node (lf 352291) (lf 1008889887871205400) (lf 352291) (lf 352291)) (node (lf 125907571875973) (lf 950356289404665892) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 8781397854696597929998) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 6789194543922755797030) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 878307491996762156) (lf 8781451916583824146480) (lf 10134560903)) (node (lf 90068884532267570048622626) (lf 1008900880973807660) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 131405532684431) (lf 140746615259144) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 1098982772616101908) (lf 1990771) (lf 1990771))) (node (node (lf 81604190059559036492267526) (lf 112163273293900) (lf 1044939579503476792) (lf 81604190059559036492267526)) (node (lf 11879653521) (lf 8265042165009354391606) (lf 11879653521) (lf 11879653521)) (node (lf 2023647) (lf 140747017928716) (lf 2023647) (lf 2023647)) (node (lf 3293443) (lf 127555697705016) (lf 3293443) (lf 3293443))) (node (node (lf 12282159239) (lf 7084306412609045069848) (lf 12282159239) (lf 12282159239)) (node (lf 864792845495894168) (lf 116009482878988) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1585320401457315920) (lf 1062946276330831884) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195205) (lf 1153018272636338212) (lf 3195205) (lf 3195205))) (node (node (lf 1368103) (lf 819741997492781086) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 1004399485067329574) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 1153049057485979662) (lf 15638257865) (lf 15638257865)) (node (lf 123158389325859) (lf 1153022670817132582) (lf 123158389325859) (lf 123158389325859)))) (node (node (node (lf 79791760605869319544422404) (lf 123151745138723) (lf 1098982774495150128) (lf 79791760605869319544422404)) (node (lf 26941055082509) (lf 8265042159511796252716) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 17180983304) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800679) (lf 12752027684) (lf 8523800679) (lf 8523800679))) (node (node (lf 26939175854093) (lf 711647909854298128) (lf 1153055657374416952) (lf 26939175854093)) (node (lf 3422855189) (lf 123151745450042) (lf 3422855189) (lf 3422855189)) (node (lf 1777865) (lf 11811553292) (lf 1777865) (lf 1777865)) (node (lf 3457297) (lf 15839248492) (lf 3457297) (lf 3457297))) (node (node (lf 7969822186296669536392) (lf 927825091356901400) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581121) (lf 14966439950) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1098979471933243404) (lf 1892547) (lf 1892547)) (node (lf 3473751) (lf 104466222448676) (lf 3473751) (lf 3473751))) (node (node (lf 31338833174565) (lf 918821191039942686) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455598217) (lf 1098994319367241776) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 6493992585651732906004) (lf 16040943787) (lf 16040943787)) (node (lf 83567380381720) (lf 1153049059096592422) (lf 83567380381720) (lf 83567380381720))))) (node (node (node (node (lf 1204363) (lf 89620801339422) (lf 855785095679115306) (lf 1204363)) (node (lf 101716168335525) (lf 92367432826920) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710733) (lf 1098994319904112696) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503584176538181550126) (lf 9002776801278559600660) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7379454313395251101828) (lf 10939433018) (lf 1153022671622438962) (lf 7379454313395251101828)) (node (lf 26941189349391) (lf 927847081589604398) (lf 26941189349391) (lf 26941189349391)) (node (lf 679955) (lf 8560081958509419560968) (lf 679955) (lf 679955)) (node (lf 17248755897) (lf 127554758180906) (lf 17248755897) (lf 17248755897))) (node (node (lf 936845489248256136) (lf 819734305474789392) (lf 140753461821550) (lf 936845489248256136)) (node (lf 135802102669479) (lf 8265069196502723313736) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728715) (lf 1062939679260966924) (lf 1728715) (lf 1728715)) (node (lf 3309863) (lf 855775199671664676) (lf 3309863) (lf 3309863))) (node (node (lf 10551960965571011592206) (lf 900803493995544600) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1597507) (lf 1827004) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 140753863868428) (lf 15638241477) (lf 15638241477)) (node (lf 3309929) (lf 8781695104366632828964) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630814725) (lf 92363473502248) (lf 1153029268155433002) (lf 4630814725)) (node (lf 128105521160329) (lf 8265042157312772997160) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970472298815684) (lf 140753059438696) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 17248919729) (lf 846777894947979284) (lf 17248919729) (lf 17248919729))) (node (node (lf 9887797105876965343236) (lf 107215269642304) (lf 8781695112063214223410) (lf 9887797105876965343236)) (node (lf 35737416572945) (lf 864791188308705334) (lf 35737416572945) (lf 35737416572945)) (node (lf 581655) (lf 1071961174046523400) (lf 581655) (lf 581655)) (node (lf 1720444884832141406) (lf 101167015591986) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1237015) (lf 6198817661073102192664) (lf 1153055660864077932) (lf 1237015)) (node (lf 4362543145) (lf 950356287525617672) (lf 4362543145) (lf 4362543145)) (node (lf 794719) (lf 104465013489676) (lf 794719) (lf 794719)) (node (lf 3359035) (lf 9002776810074652622884) (lf 3359035) (lf 3359035))) (node (node (lf 1400995) (lf 7084306415907579953182) (lf 1400995) (lf 1400995)) (node (lf 1026930679425286276) (lf 950360687451242532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 8781415869095107444750) (lf 16577847527) (lf 16577847527)) (node (lf 3416479) (lf 8560081975002093977638) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208351879) (lf 1008913530458210348) (lf 855785096081768496) (lf 11208351879)) (node (lf 94569476931722) (lf 8264961094718503436332) (lf 94569476931722) (lf 94569476931722)) (node (lf 8781650092566125265038) (lf 6789068426640514777096) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 9002947938064399990804) (lf 16443662515) (lf 16443662515))) (node (node (lf 87420906365063) (lf 123156241842260) (lf 8560172056890246201400) (lf 87420906365063)) (node (lf 3959873587) (lf 1008906380545622070) (lf 3959873587) (lf 3959873587)) (node (lf 2023575) (lf 792714901499052044) (lf 2023575) (lf 2023575)) (node (lf 3211529) (lf 17181376568) (lf 3211529) (lf 3211529))) (node (node (lf 10330573011789929414664) (lf 756688305919426584) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1414197357163462698) (lf 122607358050316) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1153045214564909264) (lf 103366038798348) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293511) (lf 8707664933691781955620) (lf 3293511) (lf 3293511))) (node (node (lf 88859811084653856798556166) (lf 864777994169171998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 1044957720237375526) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241449) (lf 90169885884436) (lf 15638241449) (lf 15638241449)) (node (lf 878301992559493136) (lf 140750106181670) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 92918464454791) (lf 13087260718) (lf 1153029268558086192) (lf 92918464454791)) (node (lf 97318390292645) (lf 1008900880974118956) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448521) (lf 846766899026231304) (lf 14027448521) (lf 14027448521)) (node (lf 2023607) (lf 134151425392676) (lf 2023607) (lf 2023607))) (node (node (lf 26939175837705) (lf 6346436645261274316816) (lf 140750643232836) (lf 26939175837705)) (node (lf 7852204069) (lf 7600959383852160712768) (lf 7852204069) (lf 7852204069)) (node (lf 1007709) (lf 13153894412) (lf 1007709) (lf 1007709)) (node (lf 3408153) (lf 114362363281476) (lf 3408153) (lf 3408153))) (node (node (lf 2080595979) (lf 7084369463003828371480) (lf 2080595979) (lf 2080595979)) (node (lf 21475369008) (lf 14161182740) (lf 21475369008) (lf 21475369008)) (node (lf 1990851) (lf 127556100358156) (lf 1990851) (lf 1990851)) (node (lf 3490139) (lf 1098981674178215972) (lf 3490139) (lf 3490139))) (node (node (lf 26940786663433) (lf 86869874999326) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 122608298639410) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 855774099086278676) (lf 1941613) (lf 1941613)) (node (lf 89620398686232) (lf 1153055656166457382) (lf 89620398686232) (lf 89620398686232)))))) (node (node (node (node (node (lf 548871) (lf 918841536568459288) (lf 8707655929791062081578) (lf 548871)) (node (lf 31339370061861) (lf 7084324435803647606824) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443769480) (lf 1098994319501459506) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676941) (lf 1153011674492731412) (lf 15906676941) (lf 15906676941))) (node (node (lf 84122371432581) (lf 918841538581725238) (lf 1153049059767681072) (lf 84122371432581)) (node (lf 130304812884139) (lf 900819985864507438) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027432137) (lf 846767998537875464) (lf 14027432137) (lf 14027432137)) (node (lf 16577896633) (lf 12752044070) (lf 16577896633) (lf 16577896633))) (node (node (lf 10035389090457605750796) (lf 756683907872915472) (lf 1071964476205285444) (lf 10035389090457605750796)) (node (lf 31339772796967) (lf 918839882737614912) (lf 31339772796967) (lf 31339772796967)) (node (lf 614427) (lf 16375513100) (lf 614427) (lf 614427)) (node (lf 3473695) (lf 17181573200) (lf 3473695) (lf 3473695))) (node (node (lf 10671579283) (lf 819738703521300504) (lf 10671579283) (lf 10671579283)) (node (lf 141300197744829) (lf 1004410478975811604) (lf 141300197744829) (lf 141300197744829)) (node (lf 7852597349) (lf 1071964470836232204) (lf 7852597349) (lf 7852597349)) (node (lf 3473761) (lf 1062953976670814244) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7158066364012550996100) (lf 918841536971112478) (lf 936852087995236394) (lf 7158066364012550996100)) (node (lf 101716168335497) (lf 864783491727310888) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 134155385421940) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960177) (lf 7231916391796985692180) (lf 16040960177) (lf 16040960177))) (node (node (lf 2885787659) (lf 10939777082) (lf 1098982774629367858) (lf 2885787659)) (node (lf 25841409253391) (lf 927851479636181038) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632900) (lf 8560090965708674318344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1108019664322756792) (lf 97868346441776) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12013707411) (lf 864770301748576272) (lf 1153052359644790852) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 927853681880711244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956932425629850) (lf 801731996492808204) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309867) (lf 1153012775078117412) (lf 3309867) (lf 3309867))) (node (node (lf 999886538786652302) (lf 8265060162915189489688) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1663171) (lf 15839420524) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 101164599672846) (lf 16443547845) (lf 16443547845)) (node (lf 3342701) (lf 1153052357497307172) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13221666949) (lf 107213659029544) (lf 1153051258388316202) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 927833887852838952) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100949364644900102929465358) (lf 140753864646772) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248690353) (lf 1153022669609173012) (lf 17248690353) (lf 17248690353))) (node (node (lf 1171471) (lf 1008916280780783688) (lf 1153052358436831282) (lf 1171471)) (node (lf 97318390276241) (lf 7379562420672666271798) (lf 97318390276241) (lf 97318390276241)) (node (lf 1777863) (lf 9003056017858387312648) (lf 1777863) (lf 1777863)) (node (lf 2105537) (lf 129754318340146) (lf 2105537) (lf 2105537))) (node (node (lf 10671562903) (lf 711652309645639704) (lf 10671562903) (lf 10671562903)) (node (lf 101717107875993) (lf 1004403881100640264) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827023) (lf 140748897206284) (lf 1827023) (lf 1827023)) (node (lf 3375425) (lf 855780697229885476) (lf 3375425) (lf 3375425))) (node (node (lf 95119098552453) (lf 7084324430306089467934) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893181639) (lf 1062965521542905892) (lf 13893181639) (lf 13893181639)) (node (lf 1621353597059760200) (lf 8781451897892126474254) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3408255) (lf 846774597621006374) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13745036271623) (lf 10939220014) (lf 1153022671488221232) (lf 13745036271623)) (node (lf 1417261) (lf 7379562415175108132908) (lf 1417261) (lf 1417261)) (node (lf 44535523155985) (lf 101164197019656) (lf 44535523155985) (lf 44535523155985)) (node (lf 958579) (lf 1153055654958497812) (lf 958579) (lf 958579))) (node (node (lf 7600770206283894702214) (lf 123158389571680) (lf 1153035866164822072) (lf 7600770206283894702214)) (node (lf 133053122240674) (lf 105561572507706) (lf 133053122240674) (lf 133053122240674)) (node (lf 5973385241) (lf 1044916484389896204) (lf 5973385241) (lf 5973385241)) (node (lf 3195149) (lf 15839232108) (lf 3195149) (lf 3195149))) (node (node (lf 84122774184073) (lf 7084324427007554584600) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691372703) (lf 116011630624780) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892581) (lf 1062947375842476044) (lf 1892581) (lf 1892581)) (node (lf 3359055) (lf 855785095276462116) (lf 3359055) (lf 3359055))) (node (node (lf 819747502366670982) (lf 7379562407478526738462) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147973) (lf 1062972119015325738) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 12617678868) (lf 7449976939) (lf 7449976939)) (node (lf 711652306357305368) (lf 8781532975879558823974) (lf 711652306357305368) (lf 711652306357305368))))) (node (node (node (node (lf 1204357) (lf 1008895936929988632) (lf 846774597889441834) (lf 1204357)) (node (lf 57728185999397) (lf 8264916056523206393896) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893214411) (lf 116011094704184) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 6494019607249497178132) (lf 1957999) (lf 1957999))) (node (node (lf 110512261111941) (lf 1008906383028650038) (lf 1153055656837546032) (lf 110512261111941)) (node (lf 130304812884133) (lf 100064014286894) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206729) (lf 6567806576947399835656) (lf 15101206729) (lf 15101206729)) (node (lf 17248985305) (lf 17181229094) (lf 17248985305) (lf 17248985305))) (node (node (lf 114908697059465) (lf 774698306382430224) (lf 1098992671039324240) (lf 114908697059465)) (node (lf 11437512781245968597014) (lf 8265069192104676802624) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1810643) (lf 792723697592205324) (lf 1810643) (lf 1810643)) (node (lf 3195173) (lf 134156257230956) (lf 3195173) (lf 3195173))) (node (node (lf 12617728148) (lf 83571339903000) (lf 12617728148) (lf 12617728148)) (node (lf 106115557171377) (lf 140751649538068) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315693637) (lf 140751447654412) (lf 7315693637) (lf 7315693637)) (node (lf 3162467) (lf 8781532974780047196196) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483101701) (lf 107212987940894) (lf 1044939578563952682) (lf 2483101701)) (node (lf 97318121808009) (lf 7527136365566029725736) (lf 97318121808009) (lf 97318121808009)) (node (lf 121510062301381) (lf 1062965523690389572) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248936145) (lf 1153018271562596372) (lf 17248936145) (lf 17248936145))) (node (node (lf 13624270987) (lf 918841539252813888) (lf 8707746006181656166450) (lf 13624270987)) (node (lf 1450033) (lf 1008918473160097838) (lf 1450033) (lf 1450033)) (node (lf 729159) (lf 855785093397413896) (lf 729159) (lf 729159)) (node (lf 1007675) (lf 107763951239216) (lf 1007675) (lf 1007675))) (node (node (lf 1220629) (lf 900799098767605776) (lf 1153052360450097232) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1008919572671791182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794717) (lf 1071947978161569804) (lf 794717) (lf 794717)) (node (lf 3244337) (lf 846770199440212004) (lf 3244337) (lf 3244337))) (node (node (lf 8191210140077751713934) (lf 927825094578389016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 2097375) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 17181032462) (lf 7449944167) (lf 7449944167)) (node (lf 3482023) (lf 9002776811174164250662) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 864785690750451747) (lf 7231925414389403238448) (lf 2617319431)) (node (lf 25841543503883) (lf 94561892679724) (lf 25841543503883) (lf 25841543503883)) (node (lf 131405666967695) (lf 792708304429219848) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153052362329948336) (lf 936853186030469140) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 43432789794827) (lf 112163272949836) (lf 140750106329144) (lf 43432789794827)) (node (lf 11879686289) (lf 8265006136212335362102) (lf 11879686289) (lf 11879686289)) (node (lf 2023635) (lf 1153055654153191432) (lf 2023635) (lf 2023635)) (node (lf 3195139) (lf 12752191544) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 756688303369289752) (lf 12282159251) (lf 12282159251)) (node (lf 12953526441) (lf 140752454746120) (lf 12953526441) (lf 12953526441)) (node (lf 12986944728738600517712) (lf 104465416192012) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522881) (lf 8707655926492527198244) (lf 3522881) (lf 3522881))) (node (node (lf 8412490009117514285188) (lf 864777994169073694) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 1099000915631702052) (lf 1646665) (lf 1646665)) (node (lf 1621353597059530792) (lf 1044939576684904462) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3539327) (lf 1153019372282200102) (lf 3539327) (lf 3539327)))) (node (node (node (lf 40134926082057) (lf 112163272884270) (lf 1071960077219250224) (lf 40134926082057)) (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 114358336749576) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 97867541135396) (lf 2023543) (lf 2023543))) (node (node (lf 927828394254614662) (lf 684626316653428752) (lf 9003074058645175894072) (lf 927828394254614662)) (node (lf 3825623077) (lf 109959619084346) (lf 3825623077) (lf 3825623077)) (node (lf 15101272265) (lf 11006148620) (lf 15101272265) (lf 15101272265)) (node (lf 3293455) (lf 13154893892) (lf 3293455) (lf 3293455))) (node (node (lf 828746454143238280) (lf 83566776401944) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12886466718) (lf 134154579509260) (lf 12886466718) (lf 12886466718)) (node (lf 1876131) (lf 104465953128460) (lf 1876131) (lf 1876131)) (node (lf 3211601) (lf 8781478931584518651940) (lf 3211601) (lf 3211601))) (node (node (lf 1035927981061849222) (lf 8265006123018195828766) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 1044951123838697520) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 134150351650836) (lf 15906726059) (lf 15906726059)) (node (lf 774708756306296856) (lf 9002947947960004640806) (lf 774708756306296856) (lf 774708756306296856))))) (node (node (node (node (lf 1204359) (lf 107212987285534) (lf 8781451913285289263146) (lf 1204359)) (node (lf 57727649128457) (lf 918826688060964904) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 1044957721445335096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503584176538450182190) (lf 7231889370199221420052) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 110512261243017) (lf 107215269134394) (lf 8560118010396182773810) (lf 110512261243017)) (node (lf 1062952877763674276) (lf 123151745237038) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8265082710607389065360) (lf 6789194527430081380360) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16443449529) (lf 12617859114) (lf 16443449529) (lf 16443449529))) (node (node (lf 114358941237384) (lf 819734300911386640) (lf 140753059168360) (lf 114358941237384)) (node (lf 105015777091751) (lf 1008911878103760960) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827019) (lf 104464610787340) (lf 1827019) (lf 1827019)) (node (lf 3162407) (lf 6494001601647080685604) (lf 3162407) (lf 3162407))) (node (node (lf 120958896783508) (lf 8265006119719660945432) (lf 120958896783508) (lf 120958896783508)) (node (lf 869299194305118384) (lf 14966718512) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778560549) (lf 1099008059235991564) (lf 6778560549) (lf 6778560549)) (node (lf 3178857) (lf 8781587017975575740452) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630618117) (lf 107213658374184) (lf 8560172049193664806954) (lf 4630618117)) (node (lf 128104447385737) (lf 864783495888109608) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062963875027697860) (lf 1099005866588143720) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906709713) (lf 8707664924895688933396) (lf 15906709713) (lf 15906709713))) (node (node (lf 42332338626571) (lf 1008911880586788928) (lf 9002947954557074407474) (lf 42332338626571)) (node (lf 35737416622097) (lf 123151745450030) (lf 35737416622097) (lf 35737416622097)) (node (lf 679959) (lf 1044938476770623496) (lf 679959) (lf 679959)) (node (lf 208915397509212) (lf 130853695766576) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 10268876947) (lf 1008885487811330064) (lf 1153052362060709992) (lf 10268876947)) (node (lf 3825655833) (lf 1004384089891045384) (lf 3825655833) (lf 3825655833)) (node (lf 15101305037) (lf 801734195516096524) (lf 15101305037) (lf 15101305037)) (node (lf 3408183) (lf 8560054952304818077732) (lf 3408183) (lf 3408183))) (node (node (lf 417827) (lf 6346436652957855711262) (lf 417827) (lf 417827)) (node (lf 1026932878649893058) (lf 1004399484933111844) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577798375) (lf 1153012773601722382) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 855780697364103206) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 94568939421740) (lf 9002812845468741419056) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 94566456082476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 78074452492296) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679219) (lf 140750240251924) (lf 7852679219) (lf 7852679219))) (node (node (lf 81605370723237347941498886) (lf 113262784577614) (lf 1062953978012991544) (lf 81605370723237347941498886)) (node (lf 12953460881) (lf 918834385179476022) (lf 12953460881) (lf 12953460881)) (node (lf 1826967) (lf 9932275724) (lf 1826967) (lf 1826967)) (node (lf 3326211) (lf 129754720993336) (lf 3326211) (lf 3326211))) (node (node (lf 1253401) (lf 7379454317788934766616) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 122606552645644) (lf 32439015923739) (lf 32439015923739)) (node (lf 1013431976714764496) (lf 1098975073886666764) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227973) (lf 6789203550022498926628) (lf 3227973) (lf 3227973))) (node (node (lf 30239724216359) (lf 7084369466302363254814) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 1004403883113906214) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 1153051256509267982) (lf 15638257865) (lf 15638257865)) (node (lf 878285499884830736) (lf 1044938478783889446) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 79791760605869320014209030) (lf 123156241842222) (lf 140750240481328) (lf 79791760605869320014209030)) (node (lf 59926672416805) (lf 8265060173910305767468) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396576851988690042896) (lf 6125057697579801018376) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800631) (lf 114360215797796) (lf 8523800631) (lf 8523800631))) (node (node (lf 44531361898509) (lf 7084261372214724771856) (lf 114361961513040) (lf 44531361898509)) (node (lf 7852154917) (lf 8456405050) (lf 7852154917) (lf 7852154917)) (node (lf 14564270233) (lf 12348489740) (lf 14564270233) (lf 14564270233)) (node (lf 3522833) (lf 15973466222) (lf 3522833) (lf 3522833))) (node (node (lf 972878684850667656) (lf 83568521232408) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 175926222979120) (lf 122608298344462) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990891) (lf 140749836845068) (lf 1990891) (lf 1990891)) (node (lf 3490135) (lf 936852087592583204) (lf 3490135) (lf 3490135))) (node (node (lf 22542605918217) (lf 8265060166213724373022) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 950360688390766642) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846250155) (lf 6567779561946705330196) (lf 16846250155) (lf 16846250155)) (node (lf 107212584632344) (lf 1153051258119880742) (lf 107212584632344) (lf 107212584632344))))) (node (node (node (node (lf 1335435) (lf 107212987383838) (lf 8560118005998136262698) (lf 1335435)) (node (lf 92919941079177) (lf 819747495050919976) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162629) (lf 1099000916973879352) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407344877774) (lf 1153014973027663892) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7379454317793297612932) (lf 123151745237027) (lf 104466222563378) (lf 7379454317793297612932)) (node (lf 61026184060971) (lf 105558753935406) (lf 61026184060971) (lf 61026184060971)) (node (lf 1728707) (lf 8707655911099364409352) (lf 1728707) (lf 1728707)) (node (lf 15638143161) (lf 129753781469226) (lf 15638143161) (lf 15638143161))) (node (node (lf 114361021636744) (lf 79170474819600) (lf 140753864474740) (lf 114361021636744)) (node (lf 105015642841255) (lf 1008916274136907848) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056403) (lf 1071946878649925644) (lf 2056403) (lf 2056403)) (node (lf 3326247) (lf 7231871364596804927524) (lf 3326247) (lf 3326247))) (node (node (lf 1288081172555055126) (lf 8265042148516679974936) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 565315) (lf 1728702) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 8707529813608332689422) (lf 15638241445) (lf 15638241445)) (node (lf 3342697) (lf 1153049058962374692) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10000343173) (lf 864783498371137576) (lf 1153035865225297962) (lf 10000343173)) (node (lf 6789194545579406164104) (lf 900812292907139112) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 1099008065611399276) (lf 1695823) (lf 1695823)) (node (lf 15906513073) (lf 855785094202720276) (lf 15906513073) (lf 15906513073))) (node (node (lf 81000834017446539126980612) (lf 918844288233209928) (lf 9003056040948131495986) (lf 81000834017446539126980612)) (node (lf 91880723694654925561987088) (lf 918834384642457654) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 974871) (lf 140750240153608) (lf 974871) (lf 974871)) (node (lf 1720444884832075870) (lf 12617924658) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 2080579607) (lf 711652307095502872) (lf 1153055660998295662) (lf 2080579607)) (node (lf 4362543129) (lf 1004399483054063624) (lf 4362543129) (lf 4362543129)) (node (lf 778319) (lf 882798990016725004) (lf 778319) (lf 778319)) (node (lf 3391803) (lf 1153014974101405732) (lf 3391803) (lf 3391803))) (node (node (lf 1466531) (lf 7600815249972386922526) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 1004403882979688484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 1153014972625010702) (lf 16040911047) (lf 16040911047)) (node (lf 3506557) (lf 8707655927592038826022) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13355835527) (lf 94568939765804) (lf 8560118009296671146032) (lf 13355835527)) (node (lf 128654404575394) (lf 864785690750566444) (lf 128654404575394) (lf 128654404575394)) (node (lf 8781650092016033906830) (lf 8707529810309797806088) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 8707908119275567382548) (lf 16577880243) (lf 16577880243))) (node (node (lf 113810124972175) (lf 123158389325908) (lf 1153029269094957112) (lf 113810124972175)) (node (lf 7717969971) (lf 918839882200645690) (lf 7717969971) (lf 7717969971)) (node (lf 9076798002143725928598) (lf 801722100888010764) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3227913) (lf 1556668) (lf 3227913) (lf 3227913))) (node (node (lf 10330573028832560988180) (lf 8264898033328603856920) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1414197357163462682) (lf 116010422517772) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 843877) (lf 104465550426124) (lf 843877) (lf 843877)) (node (lf 3375433) (lf 8781451909986754379812) (lf 3375433) (lf 3375433))) (node (node (lf 88859811120682653817520134) (lf 918821190502924318) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135164195684672269221896) (lf 140748629106726) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908937) (lf 93468420816916) (lf 1908937) (lf 1908937)) (node (lf 107212047859728) (lf 882809991709884454) (lf 107212047859728) (lf 107212047859728)))) (node (node (node (lf 110510650499207) (lf 100066497347638) (lf 8560226095687728234544) (lf 110510650499207)) (node (lf 103915728511147) (lf 94566456393772) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858284177) (lf 8560027915313891016712) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880247) (lf 17181212708) (lf 16577880247) (lf 16577880247))) (node (node (lf 44531361882121) (lf 756683905322778640) (lf 1062963873886077008) (lf 44531361882121)) (node (lf 7852204053) (lf 900825484228100160) (lf 7852204053) (lf 7852204053)) (node (lf 761883) (lf 13959299084) (lf 761883) (lf 761883)) (node (lf 3424537) (lf 129755526299716) (lf 3424537) (lf 3424537))) (node (node (lf 3959676955) (lf 7379517368183718068248) (lf 3959676955) (lf 3959676955)) (node (lf 175926222979120) (lf 950350790772703252) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990819) (lf 129755123646476) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 140750106165284) (lf 3318163) (lf 3318163))) (node (node (lf 57727649128487) (lf 1008893186406088734) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 950367285460631602) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693645) (lf 7231862348601457147924) (lf 7315693645) (lf 7315693645)) (node (lf 107212584730648) (lf 6567833617236861780010) (lf 107212584730648) (lf 107212584730648)))))))
set_option maxRecDepth 524288 in
private def p25789 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x48ae915813f0f1a067c385c7510e1549c67668eeb05fa39ca245c5370916155a0e5ca110a82072c1a28a030cee484c50786ad24be1e043e2926f8f861af2936c30d0e731ecc39c526b8f0a49a63d986fea49719ec33c8580a47b284491e924aa4030dec358817f0e8e1f14900525d8d624974932c1792461498e50886ad249547de8fb819e8397281c0e5926324c9499e3a3874d0f8a1e2c3818789033e13fc2a8523d94221504284914b247a497a0e5cefb24ce1eec789883106223b2c17c82f71be239fc02281caa4cf0d545038a1106620d2c50186ad244d49963628a0ea44f489c91851f3a3e61f0a931c33106f61d343c5878924bd492e91887c30f8a1e0492f523da4961c0a384c709247a0df2837c2ab20dd49863359208a4bf453c506447b8a7611ec2078434a4bb050c90a525b8e9a47e40d052598f161e2292bc12705c91bee37d815e814704fc90a40a18142002c051525586720dfa929c4b30aa11eee3dd8a10a4a31abc35b524f89f205ca926c3370619491e2a09246a4971f143c052018a824802924c54906ce054c0d452478aa21e043e292018e061f0c90047bb8cca1eec50651fd89f247f23ddc53323e21eec3de878322ee453c50752238a82488a8bec15122f949160c480d9034d1dc627384990ee1490e8a7924186f648fe3c4923d8f161d3291dc4f50bbe1aa2909c54509e2484a91cc6ad229e48c491bc781246b1f143e152338f02453a918c5410cee1af2917c4ff0d6d48b61aa86a8a45713ac2a852298d7a489e3e187c50e8e0dea912c543244714bc8f892050f7612c43de87830aa148860bf86af0a86050c16e835f0e7e1ef4382819ea43f19dc902521d827204dc01351778a8a14e48bb521b8a8a14e42ac5219a2ca1ada90bc7bd0f75482627384990a56482290ac54302fe067a904c1352411484e29c86c90ab148463b9878b0f7e1ada907c6b722ca453a906c4f906a247fa905c49909c648262559207a2ce453a902c5410d5a47c435e92038f761ef43e347718956057c37ec7710f7a1bf2900c19f097e1af28ffc14702e545968b287baa3fb052c0b951fba3f60ccc1bd51fb8a861d1c3a487c50f7a1c0c3dd914b0a121ada8fcc78b0e1147de1bd91f58e0647ce3e28746a3e31ab435b51ef9402281c0d380d911fa027416c82b707de2e5426f41c5807a07128f0c1bb23de0c7426f85c323c147be0dd81e922e319ec8b851878aee15ec8c347018f161c028f6c5a10c1947ae2f7825ea32f06fc8cb51e98bd60aac0548256844b16ec11291c480b7016c26f51e781520a9c12b51e5837e0c7c0f451e38cfa13d42f286a6a3c3018c0f551df815a09821d9c39f084e0eca8eec7210e19476e0df865d05d11d663bf8758a3b303c405d51d78e2e1c328eac5b70b01474e05380c285db06fc00b82eca2e3170c26f46ab808e45c2351c6a309921aaa3cdc7b10f3547461e7841923551b9e3db86e6a39f1c9436991888d9b1b3400446cf8d9e00228e6c5af0b91472e2fb85268b270e7c2c984a5076545160dc91448a47148c21c41d1837207423d0c5650f421ed43c741d18b3e07428e4c5a5238f06e40e843bf87460efa8c7c5e9036a029c213918ea38b01740f551c38b5207360dc81cca31f463c12b51c1806e029c2139193a342180a3d3c1b923251b6636c87a68e2f1ed438b471b837201242d581d08da71b4c38d47958aca1b643ca51bf874a017c22a85bf079946f60c68526a3770b048dcc7170f6a1caa8dbc581004e07942c080270d02055419741d3837216a432e81d3001e0ba2129c0a704d6094a8dac7190e471edc391443d843606e48da81cf0ace15a421e51b5801600340f5857104c146ce2f78260a36306e400681d2a35f06e40e951ad8e421b928c5c1b9231546ae1d180490b560eea8d4c3a3009216ac1de51a78372167c0e647218f6a1c828d2c67d065a132c353443d83d600541304437887a144421b51a3a2d6065a8d0c0c30f4b1e94375c77f0dd5467e37487578f621d5a8cec0a704e6030a8cdc1b9039546660dc80490b56073a3d1c7a30e231ec438842638bf202cc1315197824e465632e82eaa32716a432e82eb001e074a8c8c5f504c1463e301918d8e421ed43d0518b85ca0b9c007856b03a546260da8051054e0772076c7c50e0503ae075801501d9461e0c182ea997b013c2d881dc9923324464c829f197902ae26284c3015602bc2935185815a17bc132518392c604d45295181859e046a8bfc54509de12442ab517d81ba45ca8bdc1ff03e631fa8bcc54522ef13c43628558a2eb005c005813b032145ce0c081a68813062401344038812131c20151718746169c1df516f837216ac0e94945819225122f8c5f30be2149a8b6c4f702e9251649f80cd128945ae0c18185004d45a627b8176a2cf1e0c2e8c7bd0ee1173e2e8855f0b9d02d60c480b4a2cb1ef43c144b9897e12e435e51639906325c1018c9ca2c317d413246fb8e061f1437d515f8696457627c8176a2b71af40bcc7090f161f320b7c179099605ba8acc0b104c51dbe3aa87b70edd455e2d785eb0c3145560a68187035d454e19982dd061905860a0813502c1454604b840486070b74181514f8a7a138c2958550a29b06040d4514b8286067a8a4c52d0a7a11cc2a6c4eb0a99451e2bd8569228b01140e95143824e0ba28a0c1b10389) (q (ReplayFast.packedGroup 6 0x1f0c203840314d60f041d487af0952033c068802d026601cc36786dc8f7b0f1c1ff47b782aa1ed602c84de8f63053c01347af8a7e4aaa3d6c52f241d1ea629e92668f3f14f4929479389ee4a62187c677061d1e46295920a8f1f09cc8c7416189ce058222ec54708b907162cb81c48f1706f48f5477f8366479a1d9c58f07651df60fe917a8ea3081465e4253836a094a0d0c543034107660d981d88aab14f42aa41dd836607720edc1b303b5095e0da825684b306d412c4255836a09521d7c39f075d0ec61cf83b0888b14fc22244ab893212aa253c499094d154e29e85528d7b150435e419d8a8606720d1c54303451afe2a086be8d871504361444b8a7e112a224c53f0891110e29f8442888f14fc22347438ea21d0a285c78b0a151b5e3c586d68da31ec436846df8f621b7a3bac7b70ee91b3e3db86ce8eab1edc3aa470f8f6e1c3a37ac7af0de91be63de86f88ec71ef43b1475d8f8a1d72091c7c502451cf63e2873c8e8b1d143d6477b8e8a1e7a3adc7450eb50f163bf83c48ddf1dfc37746e18efe1b822b2c7b50ac91b363da86cc8ef31ed43d445658f1e15923bbc7930ac91dd63c885648a171df4285475d8ef2142a37cc77b0a1513063ba84c08daf1ddc26043c58eba0f12091c6f90245002636b80088da31b4400452c18b62077e0d981de833f150c0cf52bf89d6153e29e854ea57b097c2bb825d2577007417552b98302051c0d446c18a821b02245c54509154a2627c9288a51b13dc94651fd869647f292bc1bf24ad164e01d8592a3d306d48f451df837a477a8f1c34923c547160dd91c4a2fb15248be51738a9245ca8c2c1bd230946560df9194a2c306f48b043b787460eda1dec3a30779198e2508662a2b306f48ac412d894604b20e7c1b9039d07b60dd81ec83df06ec0f7425d837a09722adc5450ab515662a285588aaf15142ab41eb837607aa0f4c1bb03d1079e0dd81e6882f0e9c20b43b987460ee21ddc3a3077511662a384588abb15142ae43cd874a0f32132c1bd04c9097e0de825e84c306f4130445b8a8e116a22bc54708ad117e2a3845e85d706fc17542e9837e0ba2172c1bf05c90b9e0df82e6a28706fc8a1515f8296457a0d6c5490359069e2a481a6835315240d441ab8a9206aa112c1bb0449098e0de8262887b09f421e51558a92455295bc027243a05140b846ffa2ee1bfa419c5390a8a20ca95ac4f50bbe1a9a37fc6ff12cd06be2a481aea56704d4536514d8a92453237fca6f14da072c1a086fea5434a840af52b1826a057a957c53b03214ab60c08190a557067428384448f870f1c23f84068f67005c09d454d89d614f40b1926b0a991bfe275853d229e04d43c087850f8a1ecc3e186ff02be297e25f8a7114be1ac435e52a98a8e0f1c26f52a78d5a1adc2ef86650d4d4a9617f83011ec949162a4924487df0fbc26f52a38a8a13d4362848f0ab94a860a08a588ecb1e2c3b2529f8ee61efa94ec14b02e94a6e06c80dd004d154629e8550a533124c049817109b6101a94bc543027e067a942c46925094a569348162a52747cc1bc52918e8e0df23b0c7b30ec14a3e935815aa51b051c0498170a4df1f142a0926ea5171ac49185247a48e12cc258915aa51319f41a586a8a50f0ad40eb8e828ebf1d9c3af44a9893212a2942c3c307c11b56004877f0da948ae2a1922aa32306f48c85283827e057a8a5c54322954a0610c8c8094a3034c52847738f161dca8d9c10b0def1d4437b47678f8a1d9a0b2c1bd2365056e0b284b302b549fe0af927da4d21d2a93dc4cb24e7137435252658cf6174c350526389be1a842ef83cca4bf1d1c1bf51639f7a08648b1430f83ae0c3a8fbc54323ed496e09f91f586f647d490a52498a860adc064925b06f948a690b8748a2b715048ad48fd8a8248a2194c53d0a5e1ab447e4327864e1374194515ba2b6067a91ed1f306f947be0499168942345ac0c84a0f810e01ec0134a0d8d5e4842505c5490302069c8be80d9021e48740b8430d861a0d7c39b873f8f7a1cfa504c4990756129a39ac7c50e69281e29c81810a92051c279914d0ab20e1c0ca4a03a47e0dfa500c50924611d3e3a8874e936f1f2c3b5c7af0ed525362a1926491fb1af491b8550906712542ad47bb81fa3aea0e5c1cb22ee283a0e5d27b0d8e072a3c4c2ff02b91c0e0c09248839728442a08789136e20cc4a6813f039613142638a0d229e1e043e287030f86067c0d18509018e1afc3078a010192185447e845d1415072e3c489b71066253409f927b142248f4501867d039615043dd86a70c82177c321925f14121e043e287030346031c08d88fd0142281623a806b18dd20ce3c489b7247a280c0e591fd025e2834418c52b0cd6482a3c4ca07142215042a4926302a645cc5028a010d6220cc4a6878909ea2834504914f0f021f143e186bf0c2a282c06f88fd05b2028415b806b18c91e26508854924c6054c50286b1140245cc33e8a07039615043dd88310d4e174c8e2832d24be0b6c3c087890f8a1e2c39e87c30e9a49cc1ae48338a92054c8b9867d0302072c3dd8831106613e48af91fd0d4e00fc02991ef2439498e9318a02a4f71eec789866b14191176242845ca4f319f435252778d5a48c293ac06b02b93bf61d58efca4cb1ab4932914aa4a71d1c3a687c50f161c0c3c49253033d49ce35f829f06f9) (ReplayFast.packedGroup 6 0x9ac7a053739a6e3ffc13a8f2aa6e316940e6536f89f6153a9b6c52d0a9d4dae07180e1004d4da607c8daea6cf1e742e553658ca6113c325530ba61615422f6c5ed082d4d8e63283db1d5d4d8614e82a51d413a361508e8ca5374d2494d8409a69206b40d5815108110666044807d004d063e0c7851503314d7e244811ea6bb13ac2a8535b8ad60b9a9acc181255d4d5e2e593558ef61c529a9c1ef04854d46358926ea69f132c26d8404a69b3afc6f382f51ce54d2e33b8328a5e74bcc1d747af830e1eba9a4c14d22994d1e13a827b1c554d162e5807326871b843ce5341881a111a3b8c1350ee1213e0a8884ea62304d4988533f8306105c293450b8a161efa3b8c5330ee1484690884aaa26344c485c82f71f354cf638886e8a677139c299866b141a4b0a99cc6010d711cce148918505310c0e3998302a66f4cdc99d933920054cee13482751a754ce61378d4ca66f3d14797826b1a291ece00587b2a66b0114999c5a9235d4cc6006801d02751bee09f86fb252d48de02383be8b7313f42a843fb8d8248dc2a743eb87f60fac26f45b78b7216dc26f532f8a5612aa996c1b504d20712992d3251dd549be937854ea657049c09d53299dbe0e2c776529fa53e47c2993c65d22854c462999310a64b4c9475f455b8902156a992c2f71ce54c8e29d81948e671dcc399472da51619dc93687c88e471c8c396532199a2315c07e8da4a63f1ea41bd531d812e0d1c0a59168a6371b643015307868a19f4983526fa4de1e0298cc06902b54c5e27a85df07fd4c460a0866b262149e61a29278a62b485c35b5313815a009a988c3370ee14c3e35886bca61b0cdc0af530b94021e02984c3a70a4d4c1e363923aa60b14ac2a7530382f21b02980c0c902114bfe3359250a5fb03240d1524782fe1ac492352fba33e0eba533c0cb14ce111a97cc5e50d514bde0658104a5eb082483352f38eb61c52978c5e10d4506260c480e1034d259e1e684de819f033c4b384f324361b144b35167a2ce06723a1c35f0e861f02977c41308754bb692c8550a5d7052c0bb52e9878e115a973c50508554b9692c8552a5a302040a492d0a5c7123421c52e189ba05ca96fc525087129be2d383bc94db0f0c5284a5989f217841a986a892cf29bc4b38a5881a314ac271846f075603424b3ca6d229e1e0c2e88a6d0a56138c4b352dd80ba07ba96dc7970b914b66048816ea5af051c922917d24394b56032833102dd4b4e26384db02e917762ee8580a5a313e41a98174a59f16ac1df4a71828e45ca52cca6f14da033c8fe8a59247229c2962c4dd02ed4ade3b58786a563051c0bb5167897a1112535c67905cd29a60a492b694cf141c0ce4a0b828e282a4b3c12f256124362a081410cee1b5c3e686c28dfb459c3e540cf92ce1bf496280cf22ee29ba067c461019e2434297847508e611b45338a6914d60f1c2078a7108ae1ab430785510f0248d435f46fd92ce1bf4962c4e714d94a8e4db86c28dfb1bf453649c781c645ca37ec9670a664a8c09a866b25861bf42e8813f0f06271c95f818114de0d9429c8194a54714cc067890d12ce01ac53392a325891bf637e84aaa59b054c8b952cb80a645ca964c76107bd4b169628a6ea58f011c0c852c58a9e1e0c2e892c38a6604d495852b38cfa1aa2958c66b09554aae029809aa5431dac3835299826a1dc28bfc5050d85452e28486bc940303b491a8a012295459e3b584469dfb00fc04d4853815a46422f8c8532461114e2f88453082d3b4e0a0833702c5297e1e1844488f717243ba8798819f033c230926708f5284629c917e8f6305543d848538f9a1bfe8fc81a28c0f459c253447b8dfe033c537846110a6022404a8a6708d211bc5358a69081e14ec23d84390c0e0ef242ac53b1421214e37f80cf05aa118408f4851889226dc35f40d1895217443c1854e819f033c24a80d0909f053401346bb8d5a1af2068ca6f01a2259c06788510f0a49a4275884f00ca043c35d815c909f213c536485189d61552427c96709d6033c37f852b109e153c3c185d1095612a433283a910a2299c1d5848d14d1214627a85e50f87214c20240d181a229b235dc13d027e45cc4e340cfa4ce033c53643c18b4e0eea067ca6f019e0f0229ec6650bfa1aea1e0c8510a56259c275853d0a9e1e043c2923524d2297c0ae40cf94de14ac4b384eb0a9e1bfc03288510f06174425487c314d21e043b380ed0782033c4e348519da61bfc4b3885110aa04bc0ac8c6f00fa022404a916b14ce4abc77e4ed3a4ce3b4a77eca6907723bf2933c4f124a714e42ab520f8a0e1112905c58b228147ae2a7916709553b4e7698a6e8f5f0534096440b8b8207ba1e0c7810f061d9c2e884a907521f0c3d78a6914ce14ec23d84350782045c535840b018e1112427c96709d614ac09a854f24d6213a769c9670dfe3b4c1a48a59028213ac297854f0f0a49a4959815ea3cf1b543bb46fd8dfa05728c7c13f256145ee8bd8162a2df01248b7517ba4d21e142aa4cbd8f021552528c40d0885214e26c86a6909f1bfc4b3833106924a823e2c04707750f061e083c314d6037c20784588f870ea41d58a670f5f179420146d18da21ba21e8c67d0d4d033e4b380cf14ce04fc06884a907520f4423d8a6b14a21eba068c13512cd033e0328967027e03c437f81f110a6213c1e784f50bca))) (q (q (ReplayFast.packedGroup 6 0x1abc99c54418c0a1602a1fd2d7251950f630a8f44a877037c8b954398d5a49baa1bc5a3246d46ce3c684732365181e23783ab0c0e153aa1ac05703dd50ce239936ca86309341b0542fa50650b6935935ca85714240d047aba4520df23bac7750f5550a620680cb033a4a84222542785760e02973c4fd25cd50960c28194a8470e9424f84dea67f0074251933ea8435084843863721155086320863b210529a62658a68a83f367417b8d6ca073437c87884271aed4016802827904d640e2802d07b04e64012096c14502594b8626492e0a83b33a466c827719b9506e0df81bb0659506626784a105d60cb2818c26b206116762ce83bea82f1f1c39f835e80f3126429886f880ef01dc0008078936f1b044db9340a82b052c048834702ed206640c881b004d4ed62418557098e132c22c8525034d2ec60dd8bb08f4709ec3d153a183fe4e823b8c66b0ee1114e28884528be3050c2f847ad8cd61eb29cec26b27394ece10793b2a3d714ac8f553ad8bde4eb2971c2ff276938e61778e38893b050c97e43c58a764b8a091c49d02450e861d083c482c30cdc0b040b5882a02d29bcc04126f14b0e056825c838b139c96141b183620712140c2810f150ece01b83b28e830d7c3a0873f23f21f1ca014453815e114aa07c4eb09ce237a939c57d0ada19b4a079272a8271b1c1cd48cb86c6232a939c4f90d8e49caa08c2dd1bed503e2bc857d06a213e435983a7093e0b5c363839b0d4a062c0c684d50a4d50361d183a70a76123421a52118cd64842a05c63b023d502629584e3141b19ac50684aaa4e749cc92753ff89124ffaa03c6b30a4d50166fb8e4505de38129fdc22f039d31de295926e8efb31dc9fd877d1e460824644540382fe500635e9151897e067a465c2cb07351536034854c91830b4c1cd45e389ee0e8c1d285e322a122fe45f846508de230245fc8cb08d222fa9ffc3a3074a024c27b84009ae7352c6b9826d1a714ff62498098a7f731dc64e8f4d03ee3ef298bc3a3074a4c5a9fcc4f9093e0e9433e814b09bd4fde1a8924ea7eb378c17b8ddc9c630b7471842c5a35e0b148e353f3915e0eac45a53f191aa23241d588e28f7b036c20a845886bb11f43de435b86ba14241ad45dd8bb217722acc5390ab14fbe27e850924554fb65f88b3aa7d748e445a53e784ba097c00693e68bf717ec2c0475183661d4259fc05701312cee59d8b3ea7d34d542e453e78ad2073a9f2ca03229d2f9e02b811696db2f9c5ac827116d92f9e137827b17cd306e5ab8bb304e62f225f5cbeb04f2306a9f1c31706e12fc62dd81e89087210c4208a0e978b167c11b8041039d1de63bc8796969709ac9d44b3b96762d2c1048bc49677082c59d4b3f976e2cfc1088bf096eb032c5ba478f8b1e1e3a9eac5e904ad2cee10b8b3aa2af01740f34c178bce180a5ebc44122ad2f5601f809c976316ec9ea4b47982e2ec45a38beb03ea08345ea4bb1982e07c45db8bbf03f6084c5d893dd16752d1e0f881f3040e08245eb93dd168d2f560f88c1717aa4f7459f53e180ae07aa9efc05703cd4f7602b89bf8b7607aa4dcc9bf137101c6079804d00e126fe2a38549019a03244df53db89d22bfa9ecc52f248d4f5e9e98712a7ab07ac00d8580a7a71bac05d53d186de0caa9dec04f27794f3e1118057279b17040f553cb8a920dba9e4c04f03bd03ae07880eaa78f151c2a493c580a603ba9e1c5eb04ad4f062d785caa77f015c01353bd8b660772982c0ad22c129062368473148112be2a9855509f612bc22252f780ca4bda50cc4e3260926e62a385491372032c50c53bb883e28e29dcc5cb0e471dec38f42bf81520a7439182bea23717048e24c17a236305c5f5820b177d15662798558a76f13e435453b585f63df288dd11b17e2083c5db511b840e08545e2430b861641d2875cf7121d6082c83251159f0a0bf488a430ba2360a7c8194309861612fc18453b38416084464b53b189ea13e404f53af806e0ebc8cf80bca75b1694142860ca75717bc14091de8f4716449d387a30c054d5e2d79356a753029c9d153578b164d5c9d3c03522814e961fa91aaa74717ac14f82c30e471c8c12b53a180a216c415082c3237207729cfc55f0ac6180a9cec0a70536095a245c4f309154e6e30a86bea73313cc0b9539785f60bc47a05395a72a0bec1788f5ca72b3db417a9098a72737c473f82fb1db94e4602a8167201d02d607080b4a71f0fe42ce804307791f0e27a87c2a5ef119c97b538d89d211a42a7537d89d215520d6c15306ce06b27a2c7cb0f9a1dac92c8443095e153a641cd4d1e8a09ec8364c779906082c0ff821718ed320e9be821103f2320a9bed37d18f1403e01f809e9abb3d64807826f1ab93cbe9c68f2f1a7609c468a4f2f84e63cba9c6cd7b1ef609bc8144039807200f401a8ce4a3d7138c8f5538b8dee1e329c4cf771af209d48354f2f84f63cba818c27920614e1e1358d5aa70b416483382f305e20bbc8478e2f266a3d527d0cd211f4209e47a9538385ee399a9c0cf551a4609e47d1537f85de39fa9bec2051e2d4dee76782ef1ce94de6117919aa6ef4ddc9bc905304d23d729bcc26d04e23d029bbd0151ffe09dc795509b8b4a45127b0c1c31c630cd47ab4df79c6238e47b082ff1bed38e617e82fb1c7138c684d8e3106023d5a9bad3751a2209a46a4537584de) (ReplayFast.packedGroup 6 0x6e4a8482c4a61315240c093089c63070c718555585ba070c7ac55538272063a8bfc767246a45faa44d2350ece1854a4486c2aaa313e4352554f80820742aa6c20b274d37fe02882a103b900ee02b821f013d00e601c8dff19b200ec68c4dff806600dc6ff554b9e863dac0ff8f189ef739b473882151cf137e66fc82f91ee106ae0c081aa99073dec64182751af53dee13d82771a9934567bd8d1519055526aa4820b040e3b52aa4ceb3041e3aa2aa3c65b28e219b2a9fc52d08e6154aa92ce6721ea0bec7d453b5894219b28bfc449088e12ec8bf52a381be4ed4288851508b2299e26d81a68edb11b453387812a4a1db238ec1a3034212f425f85070a124a8c22547198f025372367c3172a7d02de1cf87190e3a1d5436786e1075e02dc0395545801e003414182610aee0baaaa1c02b0b0a109caa0c3db075d54fe10e81e6aa7b0b9417380170ae607ba460c34f118154ee1a893b6aa73125493355378a6654d6335921109624812a99c33f06f554c62f791deaa5f4c740e5552d910254ae0a5867d2a5547ae33591eaaa570d2ca0d44b9a46a03b425c54dd8346068425994dc94cf1d9c0768a668edb154c2aa84fb0ed9538e2978552a4b70cfc92d44538a4a114a997c4e3265d17e627194e2816717e40595263a4ca498a421c09110854dbe274936eaa5312ec361536f88ea032c9b754458a5e5114a4e55278cba19b2a72c52f29c9544e0bf923501da1ac4a00515b8286456aa15c0ed2856544a3b6c4b30ed950ae064942aaa4b13fc2a9476d81961db422354a9a9521e32500ca012a194dbe1e1936eaa474e3c02183bd0b4e1a9aa7dc46d29f512e60d081a30a1212e2a90c47526f9547e097883087030cf41c0551d8c8218d421b44398c16121c21c53158a124c543a4551b8bc21aa2a8cc0ed246a1afc360850922a11ea62d4866c8b731d1c3a687a9246a49642dc84b8aa2f1ab4a8ac333244d544e91a80ed09724bf268ac2791a29544633d86a8aa1f14bc2719210aa1b1e042a9550b804a004c09d550980261602a83c59f228949ae935815caa0b168433655038d5a1ae23c4c78902c554062f08354a9ff1ab49cd86ff0f9a12cc92c949c8dff4e6c3e680d30dfd53f635686be861f0cec1875297a4b247e49ae84ff252d456e33b915aa54f13d4953542f89d650ba972d2e50f9953ee3b380ed0196483e0d181a1097a483aa7cc13f034553de275949ca9131194a44523fa47e1552a7ac17f15cd53ce15a8108a9e3182c21c8437082202cc14b829505921c6a984c49f261153be29786b8a9db45ac2934afd88da2bf2a75cf3f1f4609cc69154e982960d1c9e854e78a5e47c2a72d1650d71538e29584a6a9c30aec15e81caa2cf11b4065876701da14242829166a2f711d4035917aa9bf1d543cc4a678196299c25e8448a6df1c1c076876b0f024dbc22254db88da14b42a7878101da1d9ca6d54dd89fe153aa6dc40d0196459a9c6c781257d4b2623492c92719536695b938c9987330c7ca81f71fd5535e2928190a89f14b4a2752c583863dca264c4c925894d7e04a82c726bd53562d183bea9a739fc0f98e8ea9a30eac4d854cf808e29baa66c27b1d69532e2d583bca9934bb43a654c7808a466aa62cc751cfe07dc747447f822a047c23f80eea9870114a2554c18786118c1ef54bf80ba07b23b6c76d0e160672a5ed1df023552ee2348b24a9730244a5c51598bde4562a5cc2d5023d52de2999210a96b14940ca54b38bfa35cc139827920015216299948480b7017c02d522b8a5e48aaa58c46515c150be297942ea95f1e9430154ad856e0422a55c56d004d52a63a7837ca94f0aec1be54a5a4fa0e02a51c095023d1c26384819e94db118c5364efd8f663bf2a50c6af0f561ada980c2b726014b269648784a93f182c21c549d8a5e1542a4dca95038a25ba973c60101724b9c99c54998e9e0deaa4bc4930ca552568df84dea6a70b1c9a9548b881a522a215c50701ea03ec2154543819610342a15493856e0af450d5491a4520de28b6c14b012e0d1c8b6548f8572242299cc5352671523629a9250a85303240658974a5431034065948a8a87068c950948a896f032c20685350a8605fc35781a128521c1425b86f8a917119c222548989762942085c4710215521e3798108a853150c20680cb08ce50a40ce84b50df21c12a42c1352421520e1348f7ea9031ab43578ae6a88714d4a21547f8ece112aa3ec5690c120994149540b859e502a3a1c74324a1502ea058292a80f15f42bc83a7280d10561d38415243944569f08176a1ab445486a547b88be18bc22c50a785ea429aa3cc32f064e19fc17552cf80924b3aa3bc3b9008e063aa3ac06b18e951ce02291c6a8e315a42b586b2a8df049c175546d83ce07a40309170816702cc132546b837206f414854698992132c1965467a72a390aa32c1270655518e022813aa6d331d49b48ebaa8c31324265832aa6cf132c264832d28364d9aa2fc0cb088951762bb8264a8b7014c04c5457a8ae3b5aa2cc6af0d5a28b2a2bcded02b231c20a7c327065e053c17554558ae607aaa1ac241286a0922a29c6af0d5a2be2a28c4c50a4d513e20684650c2a3d1436053418c2a03349a0544d8b4a46baa25c5a9238d4d9e0f0802687430e849b348e988de11cc474544986e60e5aa23c363031d51168b29250a887)) (q (ReplayFast.packedGroup 6 0x2e42c9818f0eb63a340b789a500ce04c400455d9894a092c05c89a4abaf01940b78e9f1bbe3a8c74a8e9b02b2109c25289a4abab3c3c77f95cf1bda129458c80b90495574e1339417005601148cd81f1043648ac1398f091dfe573c74585b1009e17343cc879d0eaa1b841d780b900e548ae74f8e9d1d363a04aa183db0b6248aaae8c2ff1d29573e78483db1dfd572677382731d2d571e13395bb1bc2572c2d295c9228a012402095c704d6377c74d8c6301fa573475184a5049557362d295ccab8f3784ae595bb0b4a099cae38d072b9b571430655c79bc2572cae48041189a012467e82672b7616948a28cd7094a092c08195c719fd572eae58cf304d233baae5c27504d639aaae4c267289a56eaae3c63b1a113786add8e9119ea099c1378e6d0b4a45146f0860d2b8a3ae42bb91af26e2003c17c82ff1d4e3aa41a482e8ab8b15dc33654dfa9be173aae1c5770c1957061e7809aab7f39dc31d8e7eab7b1e6c39255bbab723ad675a827904e63a4275ace9f04d63ad2adcccf51a0609b467955b7812256c2adac2b718c956ce35787aca807139ca4246fb82fe1bea907c7c70e0a1ac4a0147698ed21c1490752f989ea19f41a492f8aa27213c26f5291aa264a42ad8c4f92b610b461688091022911ae1e1846b0891214630a8850a297452c50c55898a0a5622ad8c35302ed56be1a888c114b2178416983630cf61a8c9999434ab5b0adc1be55aba2e6006c01080e8a4fb06042a486c9893e501a0add27d02b5157627886c90ab956a630786beab4f12fc35d55a588ea49baad1c04102dd0dde15983768df70cfc09a86fa8be714cc2729210882f17cc20b450b8d5e126428592feab4349443dc87bf01da496490a959f896652722dac5670b6a19b4350559d89ea4aa2495c52d08ca24aa927c145249d29a65348176ab3714ec0c092d70321566630a86b10d85550627a8406a96b14eca5a843aa31306fc0dd832699871624aa040058b6617ac15480048eff1c5c39091890ac61dfa0e0c1c11e42081466141c183820844661472383ba1c8c2e455978cfa0d2c27c92890d4a166ca935169812e45a24e3c149138d4a3e9478550ab2b0bbc86155938032007c07455918bd2029c06191ad04ad56160a381a68e8705fc3a15583815e03a2abeccf501e63192abdd19f018554ee1ed93aeaa530604411882122d550c60a487b4a2f345e473652a584e63ca28bcce9104de33d252ad17714a914de29b9178a19b1b142ac509186ce0ba27b2c385071a3bb271ed0cd1c793d667b282f305fa3d627b2cf6505ee4242866d2a52199505e11891a6a457537c2e64a0782d6281a8ebc02f2792475c8a04e8d845a3a328f0c28926f1281e01f8239021a516a49cd1e128d924de2c8827b274d1bf630a80cd0dfa1b0a492c767246a54a4528491f89d60ca248cc14b0655244e2b385bb120f19b435348f98d8e3bb2475c4e908de510c8b2936c8e831ac40bf87408e5b05fc915424b8496241c492957d120e2494363824b0cfa0d1448f817f0e5a23ac0a595512a7629642e985db0cda197419681eb00ae457a396c907124a48acac1424b8e5a246447c824b1225246648c891f02fe247c49c86b1121d1cb648c88eb02820cdc48f82dd0e5a24e2487c2dd282e4a2a125c91f120e249450381470e064ae449b891912720b74358928b0f8e14bc39f921728620d6c35c824b049a17f44878351249e495c851838d052930a6614946d1fc550c6483892506c6247c48786af286209340bf835b11f20b74abd492b8c2a10347a2939a920f45dc49b958f11d6561448c834b22ee24dc49c891324461994ac788eb0a5e19f427c86a70bc2177c483892b056613a4a64d4c906f94bb625892ecab1f14bcac6c4eb0aa21e343a79532ab1713ac19f8a032939562625d844aab0f018c0f5556b8a5e13aca64956aab0b545c49c5583a42624da3a1c6af05ba1d0a929c4f324a5452e8bf87808b731d1c2dc879f246a12c48a5558186d64ae2abfc1532299020e0a4808322d155f638188f8aaf71c0c48c52278672489a91fc33f09d648fc1bd52c9a6621ecc07451cf89d20f0c96445998b321a8a76cd1cf0efd369e14d829f053a3a1476c911b1b4d17ee24f84a10a3a147c2fd55799bce3bac17f8eccaaef107c1eb83aeaaeb13cc2ae557385ea0be473e4ba197422e7c26f51e186364782746c2890399096605385e904b13a0e30584369b47368c75b8e8d1b59368e6d182a5055a3a0a6d1cda50546368aab8cb0108d62c3aab7c015001a0272ab6c0f719e91c7e38f8729000b07740028256aad70ce41bd455b8d96156a506c533141955a60c381a6a547014c5ea448389064a8a384c17f0e11497ea1582b724bd559e18882e4aacb559417d82f52139559672382ef1c75558e0fb82091f8955866f882f51d95557e65c83db21f9557600b801d01d1556e1729257025205c23d1c4270f454fb69f6946caa931c6c8e3859f08094e2e9c581069ef755247bd51c9a3920a548cd55598f7e496450c54ab837252ac8e35557a0ee3f8c0ff81fd03e6445c65f954f1f19527e32e82e6833b05fc0a1819c881f14ec2078479293d5426026802b01e601ca850c733008a47248e382950ad2345605682649907320c68a43e1896612f41f04f7da1423df417790cca9db05bc0bb813909a2135c0a494ec858b) (ReplayFast.packedGroup 6 0xc3c19d8303037e06e441a88672aaa06e40df83831c610cee187856d004200942be8579002621a441b81cf04ba424425287f706761fbc1c1838524fa52cca06860d031a519a3f7c869004a15f48489554894b00942be909100420974939838309490c0e18181471d01129616e8d5c8607060418784a506064c8c9578387070601143f744a5861e12941c3838323361fbe3f78849129e0cd49624849866e3a747b981c314251fbe4bd8a1d03860cdc7b944a583020c3c9918303894a0c0c54c44a58cee1aec3e385d1293619dc35d87c7242e510c74e897286072ae4181897a861f0c3c4258a4f0d5e2954297896309d6294c8c19210881313ac9a5430f8fde072c18281d7061e1024743430f8396212c187833509490c3e4b28a6502820c3c39c87c924ed12960e581d7060a212425286c71fa912961828383094921268be81e68fdf072c425885f0fde0504426928b0f921ce418788489097072c182814705ae0d4427c93f70d8e05dc04393df1dfe212c96b81b91e122122425c1cb0ada212c0e78f0983ae3c9c1038fc49dff072c7ea906703fe07cc87681d11ee53b1e35186790cd93ad60a395b69d3b4a2c3e487390cee3a22536c7cb0ed629b274dd4a502c53a360fa905e9c1319f41a48e089d171f2439c8e8982820b749264381857a0e02740d2d727ed39a6a8c92329c1313c4362951a9bc3025cad84ddfa6f63b026e7c14706d606a267ec6ad198533ce8bf8746998748f435f4c63867e463a5f3c4ed24e91d666e7829d205d1d4ea3793270cf2554238cc14b232e0cb237dce89041e39a2378c14b22291b36065936f29f61c62340c67b0ba61aa2339c2d314b24bc42f0867b266a50d22e6cc97190a07cc63d45c78e6a454a2d9c5730d020bac19545658062330a181c66b026a071419b83028a033f4c1058fb489830b7419a9094894b0b747e382e724ae462c32e8e091e360c047ed449b84163c72223c03f0275106e02383b8881307a48ab81e70aea002c20443a189ce1bea171c04d07b601cc9a185ce83a716241ea841b075d041e13385fd020e3cbc1b284a5020e17f479781d304da0e847364107820e074c13986e319f9035e2d9844101ae18643a286f082670bfc73e4107894a04cc08381d304e634040e982730bfa099ca0b95b8820f318c0e9827304da129408383db19de33d48f08c4c82474b849db410783a609cc1368cf50246318c0e982e304e6099c083919b23c207340058c4d0ace07ac6788111840a1d4a083c3a904e617f41338107086e33ec1c2848d05b1041e12782730bd209b40da826719f60e1416c811119e216c415382a919a204346268031040a041a088ccfb022233441558d050b8218cc5f381ea822317141d49157021a044418b8c4d080633fc67b82192775106e3ac879d0b8d0e861c98e7e8247074c13984a5024600c467783a104e608bc62643a184e609b467a4123894a074c1368273024633d467785b10741048e0e9827304da33d409181d304e60b8c1d0c21b19e10b8e252813383a609cc677412383e204cc3a981d304e609b42528c4d024633d2099c1f10b1e074c13985e904da06d4252824f054e0aa40838c4d0b961e643aa83af08323784091c22f19dd041e2c7839f009e17343cb87990f3a1c5c2b286cd0eaa1b849e4849b2aee330c1d8807500e6050417186730836139c09981070de61bd43b38123088e14041d084c08b9b163c2e64c638bfa24a23a9c5b107b6163c9dc87508dc7099c8b741d3894a39ac13381d322de3a6a0e9c5fd094a39ac3718e8b0ea608b463183a903a63a8c746922b19e51d4e74584a51cd6099c3a994171d391d4e2528e6b04ce531c3718c63094a39ac13391991d36377c67995430ea61c5c8cd800f23860734751856b1d1a0be474982e9060a0c4c74081df809e16c410281de9d1b57446ef4e8b8bfa56ea371c5fd0dc656ea66bc26718e301048cd46e3894a39ac36dc26726f11296138827b19e5074e13391c3266a4ccc0f88029009201042528eb518e2505c10d822d0dc63a7c6f68eff2b9e3c24a2b8e8b036a029c1cf85b1009e01d436d87170d9a4f24090830503a63b1a371c2731bbe3a6c74e8e951d020f6caa18159009e1d6c3718074894b07c41338cd72b72340c67e8c4d282e086c116858f1a0233c467b83db0b62013c0ac84a49253572467c47238b621c8a004d5c700123a34137892880130024ae38267269e4de4638cc7104e6318a9a7c0092b8e099c2d2934f0c7a31d29a7c04127f53a36ae38e6b04e64d3a004d5c700123a34139826f269f39ec31e8e7e9e1f13643504e8d8012571c735892984f63a7c31e8ea48f87108407f892882633a5c1378e728013099c00495c92136063c004c131259e571c133922b0012169474695cd0c7a505c351400984e64b3c015806504ce3bfc00485a91d1a505c8e194571e12573c0f8821b0b123a2c2d8804f094b17349a18074801309cc6f692cf1dfe01947878009094a167c12595d501721f0c9a784f5045a05c45218069134948ae133922a82634b3cae38267026248ae8a285830b4a574a098c1311d2a4b3c74d80652b8e099c6ef816f02b248acae695d91d4548ae9678e9b1d3e575c2c79417238607c410d922a826304c4ae38267045a0e3c16c4131ab92019e133909b031d00261cf80a7036a00ac03284a50496)))) (q (q (ReplayFast.packedGroup 6 0x12b440c818106c112b6296840d08da14fc0bf80cb0ed2536c25686f8896f0d448ae44b58d8e0d4427c80130aea006c0a5867d260e49e404e81eb0e3205d20cec07902c620243af819c888b0bec75e439d8d8e0d4427c867d23fa1bc438c9278833b22e40ce88af27fe22ac234855b1169067645c88b5014711942ad407982c6202403c9213014654e43f040a3814615149fc888301960674383876b0e0a05fc3578537115e1034233853508890d86010801b028e4ac40d3810f01d101e60b180792426028e444882280f3058c4048361242614fc0bf840d100601e438280a280f31abc03c88b486c3058c29b9213115d058e1b087d10f2a05fc0b18809073a12d43fd894d102512d625a8537100d12d625b87d702fe13c409e801300361b142478e09092a20143f6809f08c61c248fb821319890e7686683618fa21e5425a88090a7e0d84206853502fe142c46f4361896a1f543e8879502fe20241ce88d311be50343f180cb03421c14076870b0e7e485c3a387cf11ce1ac429995030d760d848f894a70b1a17a430186750ce21e82458c66b243d1f4625a81630fa22044444c549093e14e43e9c181280d1f462a493f906ea56023cac4b5105a058c86687ea896b12d4357852f0fa205fc308c79f0f2a0dec259949d0f021e0c39e86108fa31abc3d6882a8f2b14bc357817f23ee4854382873f0c23485c1af82f324a112d60b188090af215f435786b3096a204c984853b100e24ac3fb44b58a5e1abc2a484f9028e508c25a87810f0648d490b888925164bfc47144b5a29e15249fc888d2a2e238a247c48f262d111629f86f9096a517a0b1c1632676496c41541638afa15e43598809261214a429c853b02c6239c47188d52ad6224c41a84f511924fc492180d102b2473a0b1c8090afa15e435993090a7214ec357816311be234c9138891106a13d446383c30756118c43d86af10120e8c2bc80210aea1854428861f04ca33f414e903a8653124c98b41638afa15e435993090a72503c29d85290d5e0e74a4e956b0652488c3c087830f0a1e3433784bf097619d43388767246a485c3b092690e9e1afc9cd86b906f60df4308858d06620d0c3e887d3110e1e549538465081a510c3988885088a0b0c07c81628fa31e343a7837b0f0a49a43b0839d106a13d43e8886d10de058c0ac80d110e5058e1e184690ea6058c1ef8589068611ea444c66f0cfa1af4449443387460e9c29d843290930b7484948099012236a278c67d09e1202646b86ad1092500c404484991b2222446d88492a2e22c246cc8f911b215149fc48f991b6235c433c6ad0f5921366fb940505e20bd47b844f18a8a13c4a1148499092222446b857d0ada19b4335884d2a162eac9fc484d9092222442691fd1011217e11b954e909b15b42be866d11ae19ac0098135109a3814a2391ae909b2124444834511ae19ac2b6857d0cda04d4722802505d638e2425c0e922e52126424921311b1212646d923911ad20d633e854902a6508a3f7c12f23f91d7e1a892728a33147c28c84de8ea713a4942461da716153a30dc61b0ac6187239dc28923851cde30494408e031d1439440d78bce035a365c5a92a4d1736119944a8abb17a49ce455b8a5e556497f455982824c32245c53309150c0e07a8c4c82c305843658559060514f66a58d1304d234e2181c1610d960c0c0c085392436156c265917325920642260c3c307561034a60875f0889122e90192fe82c3122c0b044a58cd64cba245c8f909160d9c5418a990cee1ab448f896f241a04bca878a9489170d9c245920d025e1abc252950f151512961b383030916483492b84f90706051c0bb803f070a1b1c25291732b5e0d8c16e92c3143a466c52b9375066a4032252c4f9028e05dc94587c7242e539c33286a325e2177c9658bd489170e0c363848b094a25b492b82dd1d95129629786c709d6495c76e949d1d961e0c179921724a1122e1c186c706c63b746f8939305e2462c765430da93a12c435d4161952e3d941b38a8d0d8e0b740b08979028e0d4427c93f7073605dc3a9803f06a22a3436395af06c6286c52a919b1ec1058654b8367151a2aec33b86b1060624547b28e890e761ce438087c90d86183c186834f143601a40b08ab6861b2a347448737242e0cdc0a0815705ba2454363839b06c60c3427f848b0bc2176c2ef8bf10142286c0e680690b99122e351853d0c950c0e245921315762a5c1b38a8d1d3a0c0c245921312f1122e181848b0a5e12944b7897b24ee1f1c90b92ff12ed12962528a990d5e13aca428ab8894b122c93b87c70ba2071474e8a9489170c0c1b3896d09d62a3c54186b1290a2a2a181c14706060d449fb927325ad0c0e433836710c606fc0a38eb506a213e441a8303098205dc08791728607051c8f7855d094a0c0c43b887b15522acc231959b155d0c0e16b814723de157423083670916047c04887ef08d20c0c54447ef86ce0c0c543455d828e50ea252c4610ab9122e230814723de4914165811f0236024406f84a50fde212c424887b10da122c231886e909706e40de887705220e1caba484989f2051c96b81728fdf0b2c06f8147156655d49cc838721411296230811f010e47bc2528aa708de2aac30587ef086d1296230811f010e47bc25287efa99651f41de44a588c211942348e8315490cee9ad91c68607) (q (ReplayFast.packedGroup 6 0x1f8498b886d08ea1f7c3ed47e190fa1f7443d80790a8e1ab498b886d26fa1e0491a927710ca4fe43fb940310e51f7e3ee887b262e21b4237940d10dd1f7603c84818902499a0b0c16125711f66276917a8e7f00f439f4071805601c23eac28327cd1f4e13a954c82c714b40b1476989461da238cc26d0e311f4618882e68077010401d44538a3a114a2e6c0410b991e86143915885630adc15880ce8f2b01e49314787a31246da3b4c4d128311d7e29992fe8deb13ac94146f38de61bd4076878729b91cfe2cb92f303611c6614e80a927a91c2601a842301ee02fa095c12b23291bfe13b827919dd1be617a82f91f511bc637886f91e9607fc7ca46f983f207cc83f46f19fd63eec1058f2084033db413c8d1283f707ec1009163042a084c644420183f632147da82171fa507ee0fd820103fa07fc658420183f6325c102905e83f707ec10182011939140628086f12a9607ec1018f4c8a031be42808207041e3ef237ccf191e2e085479146f183e607e474646c18bde47b22f1c5692b8915169c18e068a8742dc72e82f121c913c647488ed08e2267a25acce119d60bcc66f408d89ee02340b8444585ea111224ac2c12372076a247c283266904f61e783cc81df0d44073c4f92561032e30a86c080f312d403c881f0bc601e445480e701de202406586ad09e204f42a293f90026006c37f87f70d8a14dc2478e09092a21bc436809f106e118c0378cc481971ab407380ef09e204f440486f101961bfc0d1870b0f9e1aec25d85430a6e21ba378c6ad09e204f437f87da81df01e407788688d9b14cc45840ef803615d40f78021096a03bc1ba88090af2034c1b482651b6636ec154861f1ba1178e073921300f2225a073c0e700f2229225ac0e700f2222445240e781ce01e445440e781ce178c404807908ca12d430a88688ce745fca86460788ca14b425884bb0a9e4adc52845e380f2226a2c6c6ad267114fe10a820f18f1142e9be95190f0112d6356852d081a3d1449286c30f0212c42a7449f89ea10121b0c2b724a9039ea0680790fbe004c24f801b0a16226429d84b50ffe026c03580e70a921f4a073c0790fbe2024010801b01ce0d8440f44b5901201e43ef846d096a1b3440f450b890e4c5a0d0c0d3034112b61a8839886c3032c62b43459f463664137904685d3503440342a784d634220d6c48d1d05067606694f282c7138c30340799012058c03c819d035a0a9c174819d00f220440b188b9068a1c0c74e8890868b067403c88110d622024416813f0dfe21ea174c46d0a5e491c17492bf095a1e0c90b83450ab620aa1a2c55b0bc61c0c45a42e98ab62032153c81311ce11b429792bf0f0617440e288e2835b06b43f282a7035a067417483450d8e232a1a2c57d0af21acc2b68861281a183446a860110c215e40108261002615f4012856d05d646bc9ca8ded1752142c79742e9802615e42be8025004215b41a2834f05d2224c42391c705ba0d8413088612aaa0e3ca06860d26ed0d8600980250276511a165c84d1bee0bcc17b8df8854f06b40b188bc835b067403c816310121ac40d688b910061f8427582a710460b2c4418677104622e4009801b2a5214fc4578329117e0d8229fc549093e14eca03436786d64532165c8b90d62054c41a84f511560f0c2349173018e214443542a7833a058c0d6880300f21cb445c41ad835a0b2c15388170e062192153ce9d054d0d86296926e85970a9c0d680790e5a21ea153c1ad033a1fda0d6c19d00f220242bc85750c2a187c2c68367102214fc0d680c7054e20d427a880d100a11a48a542a78c2a15f4012857500360ba43fd81ef054e09343f882cb06c20b747e6436183ae0a6c3f69055069e0c1c83142a78af200841328672835b15e401082650afa00942ba801b035a0ba43fd81ef06c20a9c339c2dd202d0a9e12682a7053a1fc41658fc086c337446de83611b6a0e2414d8dc28a7f15d42bc861f0042202400d80ef0a7d0d9e2ba85790c3e0084404807900360d9c077861506ce14fe2bc802104ca3a846d6824d01a64d8440a82cb1d6d0d9e30a853f06ce3bda29fc6b10a7e224427594851119178e29792ff111916362f1858d0fb1178e03c87e3033a1cb43eb458d8e0606743eb88090fba14fe33b8e8b2b310d866e38dcb060e36d2162c0fd169506760ce8351004a15f41b0830505d213e400985790ada0b141b191af0cda1acc29f850b282114fe012857d060a0ba426a86a5070e0b745fe44b5828e56aa162c19d06c212d429f8351004a15f418282e9058a217c2c642c58af215d40ce83610a7e0d44012857d060a0ba427c856d2562163416294488b1b3d647be453f8afa15b433644b5896a0672285c3a7093e12de0c591bc896b0d442be856d0d8e19b4351419d86c2067403c8163101222e43f0846d117a1ac433b88b509c631da256d2e525150d860ce84f902c62024010801b06c21f8444193f9106a208c0738b7486c3067403c8361096a19f425644b591221f74404846d06a2004c2bc8025004215d400d86c70bc2178c16988850d9a206490688c1286a187c339828f0c9512b63638a5886c31b1c1a8819d00f2202400980250042006c25a88910fba11b41b084dd028e48ec40c86cd11090d860ce84b50fba01e4448835109f2202400980250042006c44986b1096e027498b8487110e) (ReplayFast.packedGroup 6 0x5f4a7c95030f124a0c2f3804d005a479a224c9f508b6092c2248b2929fe2c942428a8d056652e4521444988b654e412543c388920f0a22dc2b70d5a2a346618b290c2a1204592430da8561e04186949d0f9a12cc8fc92fc867348c419c92928893183c30a845b1649110e15e834300d20df447e874b097e12c494a43c3919e2334a7e87cd24b20f0c5948449293a2694274943f16310f0e46788cd078626942798a0b24a50f0e2418b2514222c641e194fd0f961dac35684ed088611849334449a9fa1f3492c94f68887110c2248503018e24348b9815315ad1b7602f84cd0a4e1144ac1445d807e045a08ec0df22e6051c06f845d090a1b7408d917302a61374265845b0c6218b49168d3b05aa066408e495194420cfc19989509443288419b89549b7b38fc7b382f5212536ee711906505f24132533c4eb251d1b7622e80df090a116c36e811d05aa18b43189173099613740a9814724591b7622d80110032117406f848502360b54318917309ba054c0a386dd013d117606f848505ae046a22dc0df090a116c22e852514cd207e6de8dbb04ee207a6dec2ef05e63e82543ca87213a3d8c17e90c89b7734447a082791eb90d361a692d89b733c4c1808df0950f2a1c7b982f721e936d69ba93729b67013c2d89344854b40ac1528db885c700c41714d3b874e34ea6d6cfe3053640d26bdcd7b1966081c6514d7b841a4bd26b9d02d290641c26a1c3a5074e115c03c480d901a115a263c4c71e1d2036429826308b114c6298880c9a770e946a18078909b213469d8d7304d635ea6b9d0291a7709e41368d3a9abb534c75d4d43890a116269cd04d1eae09dc84c4a8fa8f20cbc09392e08dff2a3c37f8e7b04ea340a547ce6d299a33d241ac835151d34760208bc526661a8a67ec26b1c4238b41798e2299df09e47ff4ceb99d6384c81182f9201933ae6758e1d05e24062675c2ff05e63842670d0091a8a09e48224cdf85fe35da66dccdb04d609cc7154cdb99ba09b46744c97a28a15aca374c8985fe41d25e3c25f04ba15a48d84847978e55148d74837908e20da643c26904ea351a62bcc571ea92a3e5478c8704f64a92643cd0f04e234d24a6d565129a381a5e4cbc904f22eda63bcc77190e388c17a904c990f0bec1778e2098ef3d0c9cb8df498af402c1378d58986b422c13d8d5897730bcc5dc4c2f9a463d541358f3e97d309e45f4420184023d0a616c2791ed92ff6a928bfd05fa0bfc7034bfd9c8e0c047b94bc78ad215ac95d8260978704d4068477997861de47194bc385de0bc46fe4baba70a40941358d7697530abc9c0827704ea366237dcba90df63a125d4cba91daa07d473c4ba983f2080c7384b7597562dd4938919717512dd65ba8bab9d9a3afc17782f305e23bac73994c31bcd2ea67668e7305f6379a5bacb492af24654007944a96930114a37856b238d2cfe8658f75167e0bf417d90f9232e392259fd0cb1eea0bbc84f4ab3810e05ba555caab041a084c7a64aaba0be08247b54851819a2142553c2e7293e197caa84aa5828e05c254cc7812a7d2a3e41a8f4f200e09bc6aa4a8d86fa1d1c3a68a89a46a4964186484986662122543c2ef05e63ea2541ca83150e415c1778f52950f0bf41798f40950741947a182f720991e7e0bf879f06f50dde19e83768fa319743e84a578b1e00dc1d74a51815a03a2373ceb118de03f467f46dd86aa48ea05ec6dd0dce02f2527c58b0422450250ec5eb0552095a06bc0a703ee09bc06b4a13820e340c74f826f1cf517c635685f09413088488d496d8b4a0a3c8a249659f1a0bbc8544963aa56223a4a6cf7305e23d8a46dc8db190d24ae33594448ef30bec7ad46178b0a179c2e487790c2d24962cd86a891b7236c7eb48f9941e05c23ffc6a710be1ffa474c04503a1236e1088f1a91b3454435d48198d620dec47e92ed0e99205640a88191869235e290850f0321232e143878a9183040416148bf917e082c1048b48917f2ce410b8bc2910f07fc4434815884220522b1c563273922d69e9872691630a7c9e148a989421ea23adc75b0dda0312452c1770275226e290850f0329226626884c302ed225e11a81d09113089c59f48878b6237fa442c04329a921f62c581f90b62172a43dc113052521ce1e780a090df128c436c16b088d21ae290850f032d21a69cf85c88447088c9ee48658942128c175476f8986514223bc3af0ede11da028c0f700a12186133826d228a336a426d06d1a9a09cc8014847a96635cc1359020906f52cc8304835906a09d413c826b1e7120d64158d1d04d2350a415c26d04ee3432411c27504f22f1a40fc2fd2b29030e3cb87990e2e1b9c9608001018520662138c2c902f16849da4815884630ba406c4e5141112e625c8780901320246c59121084644923e1c3d70f8511462a384cd08a2149a404c809225a10846cc4809883e109c6c7480786fe47cc35f47ff9c7a4b8c6fd82fd1c951fee00b801d01c9035e2f582a9277a46d412b405180a20ab405280d68cff19fc8ea47f7863e54f23f8d4e50aa914f629e87f11e8609ac79647f184ea09bc80047edab9645e23f0c34905cd1f7e15b942b0192521a3edc87d0fba21ec03c87df08fa21b4274846108f221bc9b687850ec21e0491a86ad0a5a12143ed854724ee21949fc87f700d621cc1d583df097649ba3efc7dd10f6))) (q (q (ReplayFast.packedGroup 6 0x25f285bc6b114d9427e427914ca13b55cc76483011cdd1c2e38587cf29f9393e8878e4f06023e0a84ac36d21273ab467d80fd18d542466fb89ec8787319c1e18cf6a0eb2c544cc906fa902500a836d4990f8141961a5929ca0c7485c907506182a6506c2df81a6a08b0714125503b82a60daa815c7b90ebd297e2999020805b00b427f8a5ea053099c1b250218d5a54d280bcc651d5e0f6c7595003a67248a4a535001a676248a7f5d21726713f6e29a80ee895714cc2554fd7814e37027e3d42b0e8e56b27dec06d147d240e23989029cf70c6c73d412982520b927dac26b1af13ea60a6956894430e941d38a209efb003c1724f798f6602f27bbc5e10bbe02727bac4d102e93bae0088023027516662d08598826304c467c4681807e3baa001c00311610a96152868097af1c045eb488784ce09822b2c3db29be159215fc0f9057d015602a87b485430a848dd88869d6b0104a254693809e1c8a1f7c6850d260fbc75a4f718ae20992291c5130a453db628a92de9ed7069c1b74f6589ea02826e0d1a11b813d86238847314793d76188836a9eb304940b4813a996f13e41aa4c7d8b62162c2e49355274d236e46d8cb703f2081463e4a4f8b1608449f48a4e996f3de465b81f71fad3d5e87f8f7704f635e27a7c42714ad3d162d885c89e7319ac12545b58ae616f42da4f2384ce097a78ec5492a253c6e4279172835f213c0d74f198b7a187a787c349256503163d8832c8183030400180c49e1319f41aa4eff8f664ec2775c7b3013101ce01580729dab04046374ebf830604ea75ac09d014213e4a184dcd8e420012152c2a5053e0a746e643bb879e0eea754c0f101c93a9e753933d274d3a9e01a91d2982f463460b4ea18ac24e7274fc0f527413a362f4829b26361c7a05ec16b201d029601580a5017a5422745c21d22353a2614d81dc805f00bc9eb8a4e9d0b1c844584e8384160a6c740c58b0b6221f43cb87990e2e1c3c0ee8001228139ee18e84de9cdb0a6c2d885cb0ef61c7a725c5bb0442471249bc1f910fa4d5449b4e49806e040421092fb0189295e01b957b075d1d6e01b8279084e1d6c52b4e4784ce5132722c16b031d38f61ea84210b124eba71cc585084e54ea718d4e1291e2442711c3cf092d370e2d88dc28cd30cfc3344c6389ce318a016c02d23e248a4a994e0780d2381a70ed55f2205384e2fb8d149c23269ca68899e9c0f01ac51e4e058a6a540a6ffc0b323951c8e2c287228d6717dc3594dfb9d463ae41358d069bf309d473949a59dce26947394df78d5a500a6f8c1fd1e4d30b613a8c2c98e331c48cd804502dd2d1e5a3874a9bdb15acae14de78342185498149b7a4422be22d9d4790b6607aa206c61508ce03344db439d8d8e0e721c6c0cd08190b36166941287170e2c1c6905a9ba301e406f8d3a9b9709ac67c4981a926245415b82b3121125fe4bf83ab1301371e98a837c80db01ac03689609b8707dc8eb4a438996290a6e0c585182d20ae13c882a8e1309ec3844a4f805e293a52bc42714ad1b0614386c08d9f017436747d38b161f4a229c51708a502de01580b6922715cc4894c29985630a2661c1f12aad1c26052870897af0aac5eb41c180ca0702181d3212afa03e418140cb819a185415b95ad0196330c3a384bb0a0a51fa235c61508d52cae3d788f888c75364206c40d08c523e60a3924511f105ee1d283a702f52ca62d993e08ddf1bbc93b41e182aa07841964b259df239d417b8ec096333a9c75c82f71cd92c1e03c84851a85297e09f833f23ed118e2318a5e95e355748aa4ad7a48254fa3dec2b7156d04763de811c955b23f41bd84bf096249fa536c61514da4e6a546c9ab0c0f1854303944e9487137493d82290d41288622c80788983139423184c0942319ec33c873694171d2c19749f588de24ba4d2c27b19f1201e0a38549031216fc403802692cf48d4945888e819748f406549198b9e4d0c03b490f86920922486c5df09ea0d72471c34925e1233e30a80cb2b124e6a466c2b7151920ce33e89188293052403d8176900f17d4a18474b89be45c4ac346efa3e60dda06ac6ef01a912ae94f84aa8d8b185440346819b8241bc8014145802e05144b341d38b5e074a334c3331309199e90c949c8beb14840d345c7a4520dda2dfc18901c6009a235c0cd08d5141e25f92948a0705240bb44f386824c62241c34b0cfa55420d6c48d059e13cc08f816b0c16123416781ad251a120a279c60b028e12340d682cf23de120e241811f02364e3c982864c890746a4149444991c62384013439da51217841a884f90d020e721e1c0fd1d5105f62fa85bf0c3d05ee22f807881df05ec27989f509062694595870315ae19dc0be8b290a5e0f0c125927714e205840a38af10d62233c46680ef241a014c90e890f0312141c592846d28790f0e0a38b2b15e21ac40be8b29119e2334224943f28760f0c937448396562bc427989f50e06120a279caf1165605f49ec8b2882f705ec58344839d3a2b5a0bec17d24262c1a22dc4b30962171c3a3417b82f62caa224c8cf119a13a42758b19287e26921e1d4bb163105ee1e1817b13e90f0e595817d1652066c556958f089226920becb2b0d8a20cc125845b155905ee556845b0786092a016c13f0d5a54cc3338669067e1d1c3a4874b11fa47dc0769519242e49a4258867502f6) (ReplayFast.packedGroup 6 0x19b40c786c7071e1a8a072c2cd0af200840728261059a0234009856d235e20d2072c2cd00f2151c2bc80210ada006c306853b052e03940c086c8889315b4224801306a213e400d87390d8e3ddc76347398ada15f4336835109f205dc363927a889301e42a393f90e7245dc224473980f2151c9fc84810e721e7c9f588828f3f219ca8b888c8e73224436688de8893004c0128021003622f4449844911ce0ccc9214295909a0a54046471d86da2c92381c66b02c516e6448867711cd154e8e78552852f01e423c8a2082e33a5c6e58eaa819f0a5c797808d811a05c406784e30cd6511453244fd8fde20c21fbc2dd06f61d1c3a6873d24b20fdc2a844fb8a5e5682257d241293905c60b8808c891716e41bd446baac239fa0b8c867019d037e271852b0aa21e149348c62819f45dc25780cf1222216c42e846b2b3650fc96b8a71028e29dc53a80c701be023453d84c100ca13e40b8446b8e3a272a16dd19b1be1033e5408a6305b6297424580cf0d62545216dca8105b6272c24580cf14c613ec33e91fd22be04dc09c84f90d62216c42e880714aa29ec9cd87cb0f9e1dac3a7846b06ee54bc53a44fb8916033c27d84fd13950b6e540848b019e298c27d819b01e219f416d92908917122c257c4af1501122e531871d13961c0c0468a5d1502122c945471d94c61c74097808d0d5e1d7ca5b87b9096248d435d8a808e3b298c8fe8a5d24ba2a0237ecdc7249113f64b58703019e298c19f837b0e92485c3af808c89f725ac92d8a62895f02346fb896a88c714bc3cf43f789fe13f41af430f8a5e50e20bcd39b02f21c72158c46d09d645fc65e416188da19cc27e84fb10a212ec37e408d811a45dc53e408d94c202344b481612b1e033a0b0ca7f011a25a41fb89c90e063a7452d408d87ee27245388147018e0584067830f04960ac4539808d14f211b40e5837b06fa0cc48b494e083971d1c3a6876724b212ba046c4f7061e092c1fb89c9028e4ae4538885910ae271c0708a53243a05cc0b8808d012e0c440e582d922ae4a1c52d42b182c2033c187824b07ee272453880c710b2215ca9084750f1a1d3c37b846314f2271c0708a53243a0ac4a5692d506fd118e187824b2a421e0491a876707ee272453880c714fe233c529430f87ee272453880c710b2215ca1f959b01be29cc07791cf08c629e20b0c3f71392051c381816114b629fc94582dd0f921f3439c9259061e29cc7a281cb03ae474a7a2c34f22d10c3e42b885907ee27243818a5b061e5484125430fa5ae0d3418743f794fe4f6453043e987d20fdc26f420384063d1261ec0631cf507de66481f71fe9306e5e98c3d04222d3a0e0c1c118dd2db65b68c1aa36346c46f242a7854e3a92594c2f71ce10c9e0a58b29064d47de17e8f12a2b709cc8054fbd9cfe3c4413d8d0892173ef44854a8f825e46e2193c14b151e0c9a7becaf926762cca7a7c1c501dd11fe04a847e9c7b163c7a7436389fa456a166cf7d06c60b32483c7830ba2129233dc0a71c7917662b985d90cf6241a36ec2410dba50d26ffcdff04c947ce173949f0cbe1a928f6c5d92a213b1e76386a88a0702042814c87990e1ee28ebc4eb288907ee0fd8eb50a0108367cf90ed041a33228eac85f0991474e19a8308a39f14b429580eea397261499d8adaa37b12cc93650458f0617448224f7d86c64ca219dcf7d067535760f88ebb1d1e35740fe8eb518e937c68e591bd2ac637c265fd077197e03f46c151cba37a32040f98c8ca37b328cab18f5485db07a40f3857305d91bd6a1686f4953350ac54c51bba7be4fb28dcc4eb027e49ac9ae51b79cde0bc473851b584f241aa867c4eb0b7d0e2e1c590cea3630bf46ee51a19dba0bcc7654e818dba07aa339c0cd0ce523e61678e808fff199409787ff02e905160a288f8a3371a6c3be518fa6fe3b2a8c6cedd1d960c1c74745f5808252aa0c3c54922ae17d4a364145828e15240c387af034e0b9c06f85730cbe0512741cc751d7603f46844c5d868201a462e467388da18543394e818bbe525a08ec4852876136c0a6811c8c3b11cc30e4c7d83f231f2150c1ff0541029607980a49c6307e47404db384d23a0a415c2791055185e2d78616975716149e0438b870e0e2a419c34b1065244e1338baa903f0abc40f414589460512430c2051b6520ae430882a8dbb19ec48944ad89a61b721cec5c507c10dce16b839d0d8e0dcc25642db8e820b6ca748e30990f48d4ad44c3584ce30bc3c58ba9975230d49c04c579512540a617cc57190e30ba544c7b915121efa8c5cd4704f63cfa2dcc7470b7203b491a84ff09fa500281dd173207606aa333c4e327b516fe2978666811b051c3d7808d0b7d187629680b90c391d8ea9f91652a7e11cc3c1876325cd2bee23a847315f53a4675283931d2146260838f10a30709ac823517b84721aa28b1cd5922c6422a831d06323e145e66198c41084e2dc28a8c53522a145be6608c55084e332a8b1c42720f945660fc8c8ca2a30eac272866b253e129a085c06b02153fae7f59426a29719f4892c14b06960cb288dc2b729413f6e2998fdaa12342444f840c5a8364efc062403b846600ec1964b5b96b609bc5da434782960d1c0b95115a16e03ba7f5cfeb0e9143fe01f932aa1f337dc58140098012340a44ad25d112943d64cc90cd866e2b42865c9892516)) (q (ReplayFast.packedGroup 6 0x14f617782fd1ad50a9e1538eba870b0e4c1c28efa8a370e4c543946f17f912e6009909e89330e4c15782cd011a342473f826f1d2112061358bb687a736d463b853d05de0bc41e941ad85fe0be40d6446399fa12d2224c44920460bbc80c444985fa0bdc806443387220d521fdc2cd0fda023213acb59176609d45f243d39be609ac66c43a789e2269a140c9a5050204c21d2c3a5074e0bc44158e0e874f33bc69b43a599b609b413982f11a910e8e41b839505e20d6a19cc3390746426417c90ee87470ce417f82f121850e568298d6704d640521c5c2cd178d0e268ef82d086e7399417890c486cb0bc46b3435b99b6386a19cce631c6e0bcc7214329a68e507213dcbeb16c50916122827b211209d412243098a1a146c0c84297896e2f245ab42778a4e1dbc2678925276909365da882316a909166cb82771aad075e541881f1a7230b46ba82f71a25070e6af8d6f05de345a0dec96d2b4651320d6d3872099057e8c4808c81bb4b1c21b40238cfa0daa00fc01f01ba06f44108023035a20040af81351165057e275949d0f021e1491a926902be1564440415f837606fc33e815311760cb419895a702bd06f606e801f035a2004011852f037206ec0de812f285e46e4198834100ca20fc2f08244837b06f409f8771116506f627581b9037e0cc4165866527de16fa0d6c01f01ba54b40eb8821112a22ea06ec0dd0652008c0e1824c81bb0ca40978023035a0374357950f1dd6055c1b9888a81bb21fca9580dc835b0a5c194801f06ca008c0d6889d0d9a229a0d6c333060a04bc29786af2a1e06f456b8339035a03ba0dec24b05ba1abc19981bd03720b3c14985fd0d721ee43e087350e7a1d3c184835b06f20a6c4384373aa56202a194c023037206fc1b984b10652138c47043298d5a488c19488fc86e714bc0dc81bb037e1544a64878d055e1d3c1bd8331067a0b2c4a686650d1a488c120884486730dec2578747096612c4275873522a61fe2194c66506620b2a174ca130fda18f415ccea51cfe09bc68441ad94e206b42079592852f15fc0dc856f037e19b499240dd81ba1ff427584ae838704bc0dc81bf038620c444e424d903a1abc097950f105108fe7fb82a92275075e0a3801f2a560d9a0e1c46309f60bcc17e8e6e81cb39fc76582f71e25037619f87fd2a560ccc43f4023a2ee239401182af003e22dc06e86ad06f21d1c91a923101c9037619980dd111d008e00f917711ca008c0de81b90386023414988a10bfa075c420860b11a238143dc834912cd075e47288b70bfa075c30588d083af38143e0874f06ee21da0e1c1bd03721fb20bdc6f90a8903964b1880f28062372011d1770045037619f952b101d008e00f88b7037203740468023067a070c15c8f4281bb15fc0dc856f037e03743368a8681bb06f40dc81bb0046140431a8292813706f40dc946b266e0232011c1b90376008c420401f8d8e007c166808d037a06e461740238bc2090200fc09b01ba004c2bd8023070a004400f856f0afe0e3c3c382cd011a0b4c41c81c310c60b3404681bd037221fc1268e6a81bb026c1c781bb037e463204dc0dd01360b3404681bd03721b1c6b940dd8d8e0b3404681bd037206fc7bf90a3205a35cc177826907120e2a04dc1b9167e0e5487d40798e8e1d3407692592b3e068a012c01301ba4a6c01383110f5d008600981bd2625006e1239507047d004e03c84810026026c01040138036004c6e8802510220dcc45c40258042006c03c80131ba212142a383a3281a00949fc837306e222bc9f9846f22090096009940d0042006c03c84850af215b4174880308de0b3404686c70c1a180489640218036004c583860f1ba20ca445588c7104a232435686bf0f9a0dcc94b88048037004c583860f1ba20ca400d88c7104a232473488c280370dd403c80131ba20ca42a383a30136006c40993f9281a0dc49f88eee8037026c1ba801300360094583860f1ba25034010402586ea026c03c8013003613a4583860f1ba2151c29a846f0a160fec3f5867727f2206a010c8271cd203ba00dc54100f2004c3ed8b070c1e374424285470746009401085750036204441693f9281a1ab444885b903de0dc446f88d302861b0c24c83ab09ca1f347ef91050dae075c1e988431975026e0098d3b018e2c1c3078dd109da026c072882d0e1653e2072c013160e183c6e8817b281a209c29a85510f0248d4a7e409b802634ec0638dd111ce20bca0694f911aa03b429a846f2719004e03c80130036112407283390972026c14b83a50fba231c45c806b074e11e42198d430fb6189cada43a7852e1f7446987dd074a0ce414b80e50972231c22480130036026ca3a88b900d611c41d386472b6a1f6a1d3cd43198a18c43ed82b719350e9614b807909021f8a14bc33909d60a5c822949c852f12e40728297115611d419c806b0892004c00d809b00f20e8c6368c6f08f24fca14bc29701ca12e419c8079074e0e9446487e5117a01ac23a937d0f1a1bdc2be947b018e52b43ed457d8fca12e44648475067201ac22480130036026c03c83a31982331423c93f0897301e41d1890c82f713ac94b93ef0f9a1afc3078d4302f6118406384b90aa90ce6224807909022044409844901ca200c3eb8297919a1f6a130c6ad0671039607282610c8a18b46a142618ada0394224857d2a16) (ReplayFast.packedGroup 6 0x30217dc2fb1c023e6417f8f6885f70bec72e82fd1c810bee17d830121c922561b68e4e91271824a9386a29123124c1e64255807e4ff4807425384a609542f58d1e8c230db4308488f9b1a0bdc6b146f58a561bd2446d0911281222e18b835491030e84440819b110728cc2ad8a26910327042ad89ba90ff27044dd933b12791d0691b903682f705ec7b18741219121ee1b6911f1f1a0bdc854487790ee3e2c17c8f5a90ef0c0485348719c6637f417b8e548de31bc4087877c90c7256c514933b148d217610b8aaa90b7447c7c683011cad21566dc8e7e90a7214c17b8d63216631f47e448539b1a44a463e8fee900339dc76282f71e091d061808e3a81eb3ac467f80f51b5518468878f8305ee42922d9ca45147a292c2608a4889fb472c56143a1a2ee270c0cd8a3486eb23b499d8920865f45dc5798b2f267626b2193c11f11fd0466146811885eb21945c88b7d05ea2e62115d3311001066e0cd84fd02fe1abc29786108337066c27e917704560e844da8a5f24020bc43a0422b833613f48bb925b1361066e429819b22ee2b6c299885509fa418c56e419b8456066c1ba836e8457457c1a5814b0cfa13e40cd917710660cbc432832700ae08ac3a585b318221fec19e8b7713722422115c14b069619f4197915f106613e411583d1232e47f242ad1770cd62b6a27ec85d15ee217442d8853158a13f442a485d90b62154429848b06620cf427c8867244a2b0451586650cfa1784353485b90a645dc561885515f247f40978a5f15e921663a3874901da48d490b922f11b1215e2978c5690ab215409f898f10ce262a42ad17715f2227c451802d131904fe275813f067e4c7a429d51722ee26dc199814323ea490c57b48519ffa3c9c17b8fce909f169ca9193b507d117662b385d8909b14cc8f84847859e047a3f6c49329450c9e27c834b23fa457ca0a8137064d1376ae2888680471374011914c8b7b16142d882050b9516e62718461120e1552246cce1211209cc6ab43959ffe0e541398d488823178432643c5a2ee2c245898b1722a22c0216bc181255e007c2dc848d023a152499882d7023e00fc09d858109461fb421b83c5271e1044326861f0ace16f41f483bc8fdb0604957801f0b72123416b811f007e4cc43058e4702ca1fb2422c66b16190b5e16b9029059d210e1d48841a40e17e241fc181264501e606480792b5920e6251955d089a1b22417c4f908c60f44535482da4ae465c241426784ce211a21cc2671bd9023621c808c8e671ccc046482b91f20232166c2cd011919fe33f808c901b099c406482984ce541a413c267192d20961338bc69047099c68e482190f602320b2c26702c91806300808c903f099ca63481d84ce469a40dc2672a61204e13394169023099c8e1440f881e0232405d0a10119201e1339332900b53c40464803a6be0232400d47d01191ff6a05808c8ff34d4c04647eb84ce426a3c5c2670f151f961338bc48fc7099c9f347dd84ce214a3edc26723211f5e13393708f9f099c96147cb84ce4cd23d8c26725791e9e13391de8f3f4604046478784ce4662131c26704c51dc613387a68edf099c8a3428f851e0232145c28b0119071e0e3808c8e9b099c8d7428d851a0232144c28901190a1e143808c850b0a1404642838506023213ec27d011909fe13f808c84b7096c04641cd84ce07320e7c267039d0b6613382d88c0b181404642cf859e0232164c2c90119182e305808c8c1b099c306429985320232149c293011907260e4808c8c13182404642918522023212ec26704b90b1e163808c8e73007c168440d88ce103425d88508e6f19b4353473582664654222415f859a057a224c4491e563cf41798f2c8e171c5c6e6401380262caa37cc01326d505160098144818b004c06246d780264182364c0131e391b060098f1a835f004c0d746b98026201a33fc013142119b6009924a8c4f004c33f460180261cda0ccc013033117760098a688b73004cacd45818026213a1cdc013287d0e5e00994ec8713004c3d84387802617721c2c01325350d3600992d6868b004c50742d180264872138c0132345097e009916a837b004c2c040278026009a055c34529d609c48c5401b86a20d3409c801b05ae0e1a00dc385015601ec00a834d059a023408a825d00ba006ca6381bd106902ae1c280ab037b0b340de808d0f161fb2055c013070a0d3400f921d02720b34046825f05a202b441a80ab2289097e1a68385026e0b3404694c7106a097c2b4857705d619b40eb434d85ae004c0b7807b25c22acc1a682cd011a007c6388855031e1b1caa883fb0d822ea21c3c39707360b341c3944d228e31c41c482948157004c2b5856701224b6409b82d728de16e4975936728e20b4414a818d015516e696c809105ae0b3400d92dd05a1083610685b9041e084465945b9a5023dca122c2451f410e1e1c382cd011a4cdc64185ef0c7652f22bfd14317f90cd64a88335067a0d044be41338afe16e417d81328b733b6c1808e70888b16e422291b68b73378c6f282ef1bb915fe8d88dee8afb1684a934579849207aa2bac101169515b67aa906705de41622acc559177a307417b8bf68ab315645dc8bcc8ab30bbc17e8c068a8b30845e982ef1819150676e91f71cfd12062408b5688c713e435341ad9bf633ac0d684628a7b14f46ba82f71ab5))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec2e286090c16007c33f86a308c64ad463e85c90f8a16b477e87b30af2114a001c0bf11c2182c3558119000618ec3118691005e162c0d887150ef6173c2e483d50b5e227a017cec305de3b42001c2090232238430586ab017e162c146800302aa1c543bd8605051a17242d685af05862fcc2a3861e8007082408c88e10c161aac05f858b050e0cac01785ad0b8217243cb87990e421c3c9d391411a7e000c6c3402f8656082408c88e10c161aac40b80bf0b1617143028287051e0a342b68327047a449c31280d7207a362c8908227014e04040178cc08adb40f46c580a7274e13168ee88b08657046405f858b03621c543bd91cd023206c438a877b0412238430586ab102e02fc2c585c50c0a0a3c14685c90b9e16b41ed83d5064e08f4195862501ae089c662432ba18e3334177822721e50c9e2a3861f18890b0e19388170b8a0a3c146823d14b21ecc195890f03dd08f60f581e903c630f4161420982320c9c470860b0d5602fc2c585c5050e0a3c14682cd000208f412085c90b9e08248e685b108a61aa49db84c528d20cac19a8c8507b63f42229c63b0c463fb4697889d1fcd0c6680793910f6908f6470828f017e1714146823d048605ac143860b0d560464000858b0d220d2418c832a8003162c3cb87990e2e1c3c0d893a7228205546958d3f000216c4744432b902e1714305828d003e17242e785ad079e180432d8efd096e102c242811b08a6194218cc2cd0a920dc45b28c7d17b108f605f8691047a2f8c63e8b72847b238408c8691047a182c35580bf06560c64228cfe318fa360a18cc34b059a06340c58697064e182c40b831909be5414205865b08a23daa205c8172a0a4cc432d85ed096d0cae166835506d60b3495c8881221622746c1423d8232238430586ab017e162c14681550e2a1dec104c5c90b9e16bc2d88fc11f7218941ea8fba82ab06c49d38d508233205c05f85c5051e0a3410581f9023214043488fc48233082c0f881190d2e24e48dd831717d904660f88229276502fe470828f051a0b3405f8155023207c41048817047a08a45558cb1040f081c64e422984524f8211ec23d0d2e24e2104c1f1065615b417b90971806300482889390412102c653456d83e230dc84290eb1872082449c8cc7081700fc02b93b0823302fc0aa811908160bdc2b691290c7644e22b6c0bf02aa046420582f71b260a348428287208204045a591350c4644e2205c119017e0554143828d217e359482890130b2a00d405391410e1a1c8445890bd0c464302195c2ef05fa42fa08cc0bf02aa23843058287051a1aac08c840b05de3594856905120260cac05381b10c4a1c3474290bc8817417c86e8d71203e06c4053889d0e1a43843908625116243a2195d0b31aca42b444e9050864f007c33f42c3803e018402b824903c645c43a586590c01078e00b800b09f204ea08cc817017e0554470801f059a046411e82c300c601840f186010cb21a5c26f42c3817e055414682c3062e102c348865108c2241a161c0bf02aa3bca11ec54927c6309208cc11903d608a62b995048233541402b805d0c161aac143828d0bfa15cc0f483170232189431d9421226e36548219369169504663058287051a0464114875906060c9a114c40320fe354c83c87c319390556147828d0c6a0b0c00f85bb0c0218d43048605051a0b3411481f103d24f840f591c50c4e018c0aa823d0d2a35ea11ec6630a3245cc1b7869f065508a600f85bb0c02128431a828f047a2a1c45182290d3e24e211ec6350c6e238430586ab0d2a035e11e88a1217102fe470860b050e0a3c48680bf0c4218d42b6859701ae1aac34a823d847a0bbc6b6889d216108f686f889d1aed035e0979177150e214406b88d1066201940b5823d0546286c4a7852f14cd165e2b68635051e07cc10388510d2a3f522b6c635051e0a34161c8d30d2a15b205fc28d017e414417b82ef210a417c1468691210d02fe48688e10c160a1c147828d003e0b341618bdb17ba3f2c6968fad05ee0bbc01a8101014e3fcc7e986ab1fca165c210889d017e07c43be86e902d61d5c1aa83af0cfe1a5c3db83cf01790b0e48688e10c12182c14381f31222040444e874105360b0c397872b0e221c84463489d8202108444e81b0922307cc470860b050e35946a082f71b261aac6c2932d0e1a1c2c6c886231b292436483828d0c6e18d48408ff10c6a188431b88e10c160a1c14781f3226244bc81f86ab0e164484386932c920f3c3431d8f029203003409d48f187aa23c247cc58b22821c543bd85c90b9e16c41ea8d2a91e3162472448e7930228d21bad17706e921de43b903a91cb03f405d483386de20ca470c28f11c2239422248c9919223c2286c50d09bd2396348846a91c30a3c46a487781b20662438c87710e1237e34888d491bb3cfc70f83012095236618982ec91ab42749fa8dee91a73d5484782f720b1035e46888d305ee406c6b68cad01ae3f3a469d04b1b3a3ff406b8cce91a3431c17b913e9193066c48048c79d424e9a45ec8651179230ea3780e4917b302c5e882f7188d22ee34a80e4917313e48ff48b7a2ee22ce4ca89890ab6265a457caab10ba08447a148ab90ca1562453cedb16523af22eec13905a250c42ee4593806e55ec2c948a3981a2f4c17b8c4891430bbc873489fa1c60bbc85a489da67a) (q (ReplayFast.packedGroup 6 0x92c0688904807b281423a89530ab62572017c00700060b341b583111125001e00182cd000e3d74003801f0ba6180431a86210c6e000c143828f051a0b340179077222244746c18575206900be0f8803d005e0d5201ec1f10cba00bc0f482db02d62152017c3131985001e14786350006007c2e986010cba1502001c02f017e00f42e086210c460a3c00180070c4a181430f843f11c2182c0398a870d563e7c6918f9b1f2604041ea80370b1202f205fc28d051e000c017800700e62384304860503e202fc42e80d7007e015c9ef822927620f4206bcc7f042a31ea05fc1f1003e2ec44df8bf10942018431381e3168d00f6039800311c2182c143828f017e34342248f3b0d563ccc01b80d70c7618d479a803d1e6d035e1478287017e000c79f40bf80060a3c05f8fa7051e000c05f8d1f11c2182c7af80731ede0bcc7d286ab000e0a1c31d86351f2e018c7ce40bf836a01cc003800311c2182c147829f0bd602fc6918d131a2218d41798d1b1a4216bc3558d19073e162423d85c905c21e5c3908252817f001c001828f0aea56fa039c02f00060a3c16680bf00e615249f18bc0817f001c017800311c20a1c147801f09422e4c4378b3916aa180407e85c10b762f2c45f8b4a817b108423b4073800e00bc00188e1050e0a3c03986970d22055449c81f106a60d2405f85c1017a3cfa05fc7b303dd02f66918c811f4e029c07e93a280e700bc00188e1051e0b3403980bd127205b44458f8c817b01cc01788e1051e0b344718a4303160dac0d4887a80e7001c017800311c218243058287051e18ec31a86230d3a055449c81f106a60d243d981ef0b5a170caa087c500e63e5468d8f370aea3e72039c07300c63cd47cb82c518dd01ce6908d1f1a32344468685870cae17ac1cf81b708f5018e47881011e664ea47c74007805e000c470860b050e0a3c1468bb5176e343c7948f41036a3d5431d86350c463d2c7a68f510b5e17ac03180bd1ea6161c32b869d02aa24e463c81f107ba03fc23d85c9000e1e743708072817b0a34147860b11c2000c6878f550c763d2c31a8f4d0c463d44348806395061aac7a48037007b10840e9402f805e18d4031402f851e000c73c802f003e19fc892800311c218243058287051e0a3406b818b02a6069c1968349017a39fc31d86230d2200f400285cf079e1f140b485b1017d05a66858f1f11e23c8205ec153065a15242e2877d10de00fc029945b017a03c408e86f107d2102c58c81ff1e2a342c33d8f1e81af000c14782cd06de39d2031c28f000639fa017c2cd051a0a3c47085c502d2000c14380d7005e132c031869d051e0b341b3887a80c71a8c31d862300c5035e166828d051e238406b816983e214043be816b06a9035e06b8003051e0b341b58f8c81af000c143828f051a0b3431d86230d22018e1b5806303863d1c0808f8280c70dac7c481c31e8e2d2c798402f803e19fc2e2800311c218243058605050e0a3c14682cd0e6e1a8431d8623005e08f41aa81f1048600f401f8095000a1f1403185ce817f17242c385891f21018e001828f003e0b341b583850c220f547c0402f8b8a000c4708287051e0a3401781f104860d4c01e80050b9e0f3c77e40058ef61cc40028f251e763e5c68f829b118100160028f211e2a15d468540058ef61cc43cb87210e2e00141518d0d11823cd201ecf531e523c5c7a885870b621c2c96d402f91c20a3c14682cd06aa05ac3be802f0316373a017d0951191000e470828f017e171414680d7005e1df4001858b007a18ec311885300c617242e791cd0b620f746454063851e1714146877d0c160a1ca1b8000807b214463e941e805f00bc0d88209007a0d2c0f3403d841200bc47081b102da05a406b803d000602fc146801f00ba018c1818187063a079428c86630c01061e14682cd03d2061c2d683711192293c1058c98841300bc1a981b181ae00bc00180bf11c206c43d981f10b160d240f785ad149e17243cc870f274e08220d8c8e10f660b34017888b01ae00f400180bf050e0a349e681eb0b5a293c64881b119420bdc64a41b1859a45dc30585fd0416239c47f8a17129e11cca2c84eb0fe1035e01e802f11c200fc0b58889005e23840b5803f007a02fc14380d7041606c417b832b064e16c463e8d691a6e17ac6d98ed9079e4aac66943279f9a3eac1938d268657188c7e780030c46114ca0f41b1817e035c47080030c12182c14381b10c460cac6ce845398fa02fa195c003051e21420d8c1b11f5e34c47fc8327814e13143e941b18416162c19381b1274e36246a287c5079e36ca193c5b127d1035e00180bf0b160a1c14680d706560bdc8048d57211a0c9c7e1432b8b163ecc82a8d491ffe0c9e0fc870b05871c349d3423d82d6047a06bc003051e0a3431188d2807b00f4001828f051a2c6201ec0d7000600f4a0f420998a60bdc628403d91c2035c05f802f0006182c143828f051a18ec31187fd111e046c437869d286e05ac105858b26624f1c0aa800111f2473401e8d8682ab089c49c40d7817e082c07880030b160a1c01a93a70e261bac05d80a701ad04668e6845281af3a4c17b8ea2805f000c05f858b050e0a3c1468a830a7a11241058035274e029c38986eb23b20a3c001828708920a34541853d014e02fc2c5820b274e1c3439088b111c2162c10593a70e2a) (ReplayFast.packedGroup 6 0x26921b2c6450c6e0a62158c61505610d6e1088bd08657179c2ff87750c310c9e544858c82b7056c1bf432383fe1c8a190c26f1d4d037629d80dc863b47240df42fb85aa1fb217bc20910450bb6814800085c71984359426784ce0a0a170c83505250a4644382cc837f4cdc1484087810e01ec0dec25f032905160df865d0379004e1cd834d23fe051c8a680130622051216fc16b1ef10b6e1368e8c858b07fc736417981a618540bc429f8d620cfc09a8aac8533320c14c4285850a0a42147c01f0302561499886c0851b4cdc142c63d019d097614a87eb266d094e4a29429127d08a6305843683a7341c78281011d7103ee029802081eb03d407d8cd10202369207dc0fb2ad905960e3829882573aac6fc8cf8816f35bc65790d30f864342052c1650509000e3e585a9100e2044371804102564ed405287a90cb6000c11480b718be2cdc0e982da845307c471584390bc2106414f40b780061ea42bb86cb025602dc198881103e21b8c3e585e10452106421c825d0746396472f80fd0f4e0b8c6cf422990221784001812b03e21b8c3e582291cb2159472f42299022178400187a90cb602942d493b503e21b8c3e582290aca2e1c672826b03a6385a114c0030f52196c05285a9276a1f2c1628b8b03a5000e3e588110dc604ac36587a9016e0bc4114828d02b207c42f082530872097485d90af01fa000a129c811016e1784371812b0d961ea41788229051a07c420c82e104d6094c16f428d83e2414c82784390bc210642b2905084531b2c4038041192a02942d493b50256201c02086cb0f5232a45a18c510cb609ac64781d38f4208a429340a5816e20440f88807008200a400686e30b52549c3d4828d0872178420c842d051e0bc40528c6f192a329c6528c5103a609ac65587db191d0296178841902b202948288565209d029620c82e104d603f416f881b05da42b48598dc507ae0292176c56512320f7485542e19aca15946b042dfa0261594808428f9022201c02087cb0dc60a342f087a9087210b420c81f1001a0a3c32887db053e0b1416d85651c2e09ac67242db98b209ac62542c59c3209ac673429f9c52316c2b28e26851f1b1c814428d8b521f2ca93812b016e0cc413183a284bb0d94674412b84a604aa128d1770336276443389da841f0cdc19f90cd1bee2b32095c5fd016e1f2c2d48771074904466b682f119d902de403800d0b52571444387a90cba0974348812b051a04441ca915b02561b8c0889005073e06dc408825d046a08740f88807008200a43e5835b200e327c7df90830242029c1ed804f0b62162410786d5016e0b7c3a882510eed0a36146827923050a366a3826d1b310a1e6848f1104f23aea129c807001a094a12ec807001a04ac41b82538b521372127cb6117d23062121c4c31ee904ae09582298a7610e4a82412b82561f2c0c8412b8dc6204428a8525025608a43d087a9087210d431d902904860d3c1cc42438706244a114c807001a0974add420f902207c440380410dc6044464f907b1f7e420c02792c10b120f6c05b4111900e010462787cb19ba00a400688110dc635441cf8d550b1e1ea42bb86550cba35240db82f10242352c11a821d1aa63494088804f0b62221c69a85e9049e479a104c23319ad04462e686e3189e04446a841f38cfa118a0f7c18b02a6069c0598e13096d079e3ee811a83cb56f410141e38846040406086e90dda1e6c36c886883ab075417e82ef181107565e782f31775070e0ea81c31cfa075617e82ef1d91070e1798e6e8363307c17b8bbe830f0754614416d92ca436a0aac7791b790466a618eb502e9018e8ed9327249d00be8c78edc800f42a472b82f121b5000e1ed89188003000c2be8007000600040178353105d00be000800700060a3c146802f049243fc099403999123892017c2cd00c600bc00081f1000e000c3058287051e0a341a492572a7a090c4428039030e04640d88155112a18ec42d415582da05520d8c28f005e000c000834924ae188c42d416d82022d2c0b641879c2a40cc1808f3082db441c44e8f8882ab35f447c8d1680c700bc0318002823306c48394001800600bc0008063a29a00160a981288003007c166867f005e001c001860b051e0a3400082ed062620bc95a816d21aa001410a820f1e8d00167b3820b20b900060aa86230c7600bc0038287051e0a34000902f20e644347f08f851afa444c0f9857480030b3400f81550cfe188c31d802f000e000c3058287051e0a340d88187000a118c1a5925705ca225400794d50072018c2c5800103860462031c0631a2d070e63e88f88363353c7a38c7d1f6d001616681550c4618ec017860b050e0a3c0c3816d079e173c3cc80050e1e1f4c69e8db31a51061e0ff849a82db01cc1d0888110fe11bc0cd8a2e82ab0b341478003005e001c0aa86a3062605a67c68451222d0556173865f01af1a8c65b86a0817f45dc27e40bd944e5024519402f80060b34003828f051a0dac1b7831106460c8418f8501048200bc2be91770c76001c001860b051e20bc95a8073017a0194050943b22fa45cc431900f018e0bec23485b2817b45dc0038003105e01cc31d860b050e0a3c3fe803d017a04bc0778a4b08de0bea05ec07322ee00f4097813505f613c44ac4073947628fc6fb8956807b45dc01e8a45149a4544525403d807a))) (q (q (ReplayFast.packedGroup 6 0x1b608082010bbe178405b80a10786086c0368c66816f178400280b7027207440e140b783ae074c2f085df0c82040400282cb1172217c38d915f04520db405b410182021a2495a410183ae001410081c3235219042f0822903a2102c022845103aa04040a0420183ae0014144868d0d36070a0ebd02903a70014166839106e218d40e9868d03ad074e31a837107220b34002800310520ce2002c68d000a0b341c883710c6a0bac133826310ca09140e9946f0cc212dc12682fd04f5074e0e9820105fe114c6fa42eb800a18d41b895bb05990b8e56b924301dd09b64cb819b129105ce02f83eb089a0f320a7d17715ca4cec589407582e6052c0944039a2ee0d0419e88b2800b190c34d814f0c6a1a34002812724ae0b8442f804522be04ea002c00506de053c31a826d0c52177c2f0803905c207448d4800b137e0b8c17582ff00ea35bc053901c85d7394c7058ce31ca2393470a82a30f1d0b8e1859109223240cc3c78d80807300e482e426d906e09b424682ff1c4909b68188d7f04da34f20a7c0050d1a1a64344869b0bc20b8c194857705ce0bac1b780171d02053a171c2e304ce21941d880b3096d0ca634d826704ca007439a41d386020ca2002c643000a1a3434d886504ce074c173846f85ca15dc1f4c01d04c9074e2a481ef0265001631a82e10d361a2434c868d0a92217c43280050b6e137c32085e10bbe1c6c0e88b492a3a002c45c83cd2876102c1e181d30dce0bfc1f4866b01dd0fa68bb84f118ba0fa2205c21b051624cc4fa840a8897461c132442586de2c921d8c36f1782304417e8c26875f00ac47243398672075413c84511b75075622584b4836307540d88bf882830cc42a182ff05e638d203ace3f21ae43648688d6f084e164a018c5850b62013c01883db0b7a1e5c3cc879d0e2e1d5437093c9075e0ec403a8141084a4a62234c31106d9114ea0e82791c05114622882ff05e2415a228ce2d05e63882225c44b1ad60bc46ba444b85fe0be46ad4449815a0b8214bc135048509361268296887b0cdc0cd830684d32e4c5ad826904d62d5221ccdf7162510d627c835323d910b61a483d0872b554c1ca4421827247f220fc0232b39102e10d828b0496156c49143fb8d361a74a4a864c87d33d841f4846f121101b6485806d125e01a44d043e9947a240c51c406d921601b4037824287bb191c31e8f5687af220c51a43d39f3e3c9c1028c8086eb1a8478486a2820f55c423a8afc8013041c00443378436249a191c9f1049e27b2183c21b11f5035e00f866d0696035a14ec13509e50a2e8bb821b127509f611d917a84eb217c2e686a884bb1dac225424f8cd62132121c8ef046245dc476423190ce092a10dc24b0d5a1eb48bb821b12361b34125421b843647f41ba824a843704bc52f824a8413221c1e941b78cfa0d2c0a584f90a56138c8a787830ba217e43ff84a8832f054c4e391fd03120b4206ac4a328c5023604691a9032e03540d9c51d0a1e10ec07781b30c8e45e20dacc41084e30ca0d9c81516ce2dac20f8b68832f0a2c0cb84cf0986205c40986a681ab235c06a87eb051503564328ba701aa086c21e8b93036606dc10d94c3032e303c0da8bfa836f10f45c9821b10d606ce144881f0e7609cc13e40d5832e128c26884c30366011406a88a4836b0bcc61140d58366065c11794c310be03520d9c50f0a4206cc28e850f011a46a421d81b5051221aa0dac1970486133c268832d011a46a440981b518262d845a28b83182a109c1ed8135133506d60da8337041206dc5af420985e20c1c5bf41b7811a46a45ff8b411802109c1ed899a836b02348d481b5036e04d4178897f17fd06de04691a9170a2e2459a842707b62b4a0dac08d23522d9c5a8813512fd065e116819711360a2439d881f0942128c17587d504ea09f41398b92832f1f5c145408d832e4b3c287851d0dc6023207cc29b009e0c8a06ac4cf09861a9a026c29d0e3203e402680d50e4d065e0da8231032e01040db88071c8e082412783dd07ae2d4417f8b6e836f08c41e784a109460fa4454800105062e4c175825d04fa06dc13a43e9846221aa0cbc4c3099a10140cb85e510390f761278b8d05fe30fa1ebc5fd04f2093c5c082ff17e909f65a88b6f05f22d7a13acb8d187e0be4602425d98622e1417c8bfe832f06e426184cd080a10042cf850f0a4208c40cb8001050618ac2ea85fa846306e428f851d0946133428784c3008a04ec1188405112e0e5a118c4a3008a04ec267885f012e05ac75a8462836b148428781b523c206520dac1b5008a13342618405046255220dac4cd098606d4202881304fa0a2c5c983cf16a62e9c5d181b7814e38f20dac5210a1e06ce8f08196826304c43c582cc835b06cc0da81b71f5504c61668131035a09740c781ad82620b3421c82750b4a25b400187d70e9a003c1a782eb035909d609883fa839f09d4240826f04d22d72098c2cd0872541409882cd05a61f5c21c838f0a3504c616681310b4a0b4c0e743a38af618320e1c1c3114d0e4e8138fb520d50c5634f84df062a04a210cc2190a7d0dc61d1839307ae0dc416643d787460e4c098c13105990f563df92590aa90e9616884f90a050e8e1c9863d07460b3416987e2874724a416641cf8732073a1cdc05501310e66022818e872b14ec0de43838bde169430643718f16) (ReplayFast.packedGroup 6 0x53c1288b332052041c16b840f0516032c5974107a2ee053c1288b3315ea1ab433e8fdb04ce0cbc08e828b056e23f4a5084bf096219940838e9a84cf3f6c07786ad22ee4e6c53687c7163e485c9534251a2ee514ca01420f841e0b5c08e9261048b473c07784eb0aa256343c08b15153e5204a448b0c841f02fc33e803d24c2092c275852f293a56343c08783162a520491a92170d7a4a9c25f87d916422bfc40c8aea81bb13ac58a8a33293a247c03485070f0902fe01e8083017e03741078ad126222c52107c083007a02fc06e9177087237dc2048acc81bb26648bb899712fa19dc865898926961f2416e91bc817f00f48bb8083017e03744da8987131e0fdc22d837a81bb45dcac78f7c817f0374ac79517017d03768bb80dd03af545c4c240dd8d5a03743dc92352462075a06ec24f2a2e260a01ed177010600f406e833f066619a44c381d790ce260a06ed17721ea1ab410789970f5a265201ec083000a40a401e828904a241d40028083007a40a4144825103ae00140419029007a0a24128948101ba500c54f40dd800a020c814803d051203741289481048a0b5c08e82fb28062b8c57f9115161909160028083007a19f4814828904a2099c2759481066e09ec95a824505fe0334422840f239e2bec2a8878524d249bc25f8be721f22bfa066c0cd056109ee332824484cf45dc0a7899684a30cfc115424da44625ec4c7852f223508ae8bb822b136626c44bb88cd04360b5c08e8a8d01dd08ae814800122ee08ac4da898d12f21ab43af866b0a661ee43df9205246a1dcc25886bf2736129c30789ad0c9a103c23e8e108457138c433892b131d0376814828922ee08ac19f833d01ba257c4a9896112ba086c2ad82d7023a2564232895a845707bc1a0814f146604d405e41ef9332075e4c486b12052000445b899508c21d7c643864c81bb0cfc4af894f119a258201ec1530cfa55fc81481ef0592191c8b9822b065a1da416780010302020c00281d7256a028409986fb025e4cac03980dd0079075e8b9902905920b3c8ca91972aba4d6420f81d684571fdc02e8e810d1e070a0f7c1ef010640a445593b50456143c9564245867e053c86792090d5e2b8a0f7d0290002152412281ef052509160a9824483af020c8bb840b03ae020c8bb803900e608a419f83d6848b40a4000829322e634542f18132845325744ac915112c1075e0eb83a7067e0f120ebcafb08ea0cf403941b3838e0b82083c06900d6292c8f18b1e8107020c08341978c5e4c143cf4083832e020c00281b3045204bc0cd917703ae0744332879113e6139425589fe845347f40eb4201ab5a274a0ebc19b22ee075c4ff84e30cd651144f241d78d9a09420d9c19b032e020c00281b303ae1e4c18341d7833645dc0eb89ff13c619ac29986cd13b652848b682bd0741075e0cd84e30cd6511443389e48367066c0cb808322ee04bc4188a5f13fd020e00292b9028e075c17680830365075e95c91fd06d506ce00f84f9002629c400281b32b0207448af85e3232e014c68a914b17aa087c17041b3803e13e40098a712052560416492a322bd065e002819703ae560453881470302152427c81d1069619f48af91fd0bc6551c4279029031a345400084ad09be06cc454829283af00140eb81d10cca066c8bb89fd244627ea0ebc19b13fa545c4ec4197800a007c27c8013033627f40cb8353069627044ec86ef13a1065e0cd801f09f2004c4f0819706da2764424949f105d065e00f84f90026075a083c01f000a13e408380132052065c58a89ed15c6497456681d783a247f48cb8832832f520400f84f9002645dc33585330d6e065c4f78ae503ae1d0c1a58ace832f1efc92c8197143206140c18461068a211a0ebc5330cd645dc4f78ae50d5e1d0c567814b23fa47bc09785f31601065e3df87730f7248d4335932f025e47f49578793032e49dc58181631615065e56381631591041e0839177162e065c56792770f8e485c1278b12832f45dc58b86ad23fa04bca9b8b12810737840414107803e00148bb852f03ae08043338337048a08a40cb9481020e0f5435b42298a5e08a41268b03243e2b1a126c47526fa058c3c185d1242e4cbca73812f26b22c2a114c6670a5e08a2122c6670a5e199433581d104532c545668aff0d5a19dcad2420183ae091419b852f0cce0804114866b159a4c2c58a424583ae00140e886650cce08a6a4085be8403279c191847522ca4df20ebc4f9000a075c114820111ed08a600281471bc24ae4041c4f906d607441a591fd232e020c740914a840327b4191866b0f7e49643b98a190bf211b41d4835d13d5075e0eb922115ce48e457141d783ae14bc3df92590aa212cc3dc80ed151253d40cf41d78a5e001410081d10cca075a100cacd0ebe2af20ebd4e724a22b9a0eaccb1276631ea0e9c4eb07ed07461a581f2836313e40a3811882ab280427f83628293465c01741418c9e4c1408d406d86da0552002c69b029201b410080050d1a1a643448141059615640d885e10c82177c18c811e828301b4100885f0281052634d806d000a040434c8149031a4b640e8868d059505260368101003e075c10080010292097c0c882d103a6217c22486410235074e03682010283190408f410182722aca036c68d00d9030637c86c080db1a6c03640b78b1e109c30187a50181)) (q (ReplayFast.packedGroup 6 0x14166807510be4a241b6800680eb029403a83530106001432e894c814b0b341a984f9010647fc002823b2512527c03640758002020c968801f0116097c002835309f201d409680270526096c1c392890db901d6041835309f201d2041c0a5000a296433c8005086a0d4c06e87a9010503762f0867d286902961a9818b031a001427c80dd047609f426784d5014a03e4a38852681f304e406e8097000a0d4c11d86a314de063400f83a509f209f4052859925de15a4048850322ee105424b8f190c9103761a9800509922962052c0051d8d001e1a992b909f2001404185a9000e1f2c16682891d8e08dc849843c800f001427c91f3000d020e1a980052aa21a8c11b84c8800f0014003403d86e20b340028171000a0b341b88039025604c429d8195030a029201ccee71d5609e467c402583ce1932002c6c7205200140418025007a37a477c82ff1d9d009608380dd03920014041802506de37a476782f12a4e3b02002c2ed020e0374119821d00720094002817f20520a0c07c4083820e020c022932b02b6041c0a7848f12da00e401280050d220dbc7798ead19f63a647438ef51d9e06a62c281e50ab9056e083814f008a020c06e8039004a087c0ad80f106061fec09d415b820e1f2c247896d01ba07c401c8005007a3bcc7568cfb1d323bd42c28b4b03c63bdc3178ef0829f0374083814f043a00941b7802502b60014a3083d0829f041c4b6814f020e03741198039004a00148148283069203e61b48ef31d5a3a647438ef501f231aa0a7c0dd004a00140a7815b86d23b0477c82f31d9d053e1a491a4820f03740a783490d22041c01292570e39053e0028083007203748148107049200fc0a7800105264cc42f18264829f4cac0e14107829e0374083815b069211bc3f0417f869203720adc1330e6a178c1f4414fa052000401c8292820f237c22240dd804a020c0838665029e0e8406e819b127a475c4dd414f820e056c01c800503f6041c0ad8039000a3dec09ad44b0f52002ca2a4107a052056c01c80250106001409a810700e602f40a790ea826b041c38d8283000204d405e414f829e066c15989cd03360acc49f933b02fd053e33581a91329041e8bb8335020e0f4419e834109c2265c4c4892b132904d676b8cf71d2a3b446d3878e817b04d405e814f03362654ad98988829f22349f28946826b45dc0d4813509ce053c44693e5141a278a0a7c13503361bd40a741a9a2ee06a40a7819b13f506a627581a9095e22320d4c19b0e5a2b8a0bfc9d103362a7a0adc08300720094002815b06de3bcc7438ead03fe01ca0adc0830d3a1a2c219888b06362e7c0ad84d31741056e34e8938817b45dc13640a39cf237ac1808f0a80e70e8406e819b10fd00e601c9029051209fc0128083000a18c432382c908661a4421283110002028c77a4039a0520b24814828900020094041917700e600e405e8107067a0d044cb898912821abca77817f0f721cf41af82ef06de3e1a01cc083004a118401c8107874203740cd833f1279037651389550e5a26f205ed029051209fc01280050c62028e1b78cfb1d323bcc73a8ef11dee108c05380351b8101ce767803d86de0096814807301e200f404180250d220d540c08549003e0004164836b01460b940d481ab09a202f40e381b30166384c25b8870817b0dac0d58355003e12e422482332125028e34e868b0a92007400784a3029a2bc48aa883925520fea039c03d010600941aa8331003e0014814800105920dac0e981ab26920e148be887701b2071c0d98f710ff1009601e8083000a083c345869d00e602f406e9029000245dc05f82d7023a0b3c81d8293018e0094230849301460f14197810704563df48bb815b155e2adc8a88aa882b718546798376820f26d44d3898d12f242dc4cf40a3820e48fc051410783de41bc122402582a64914167917d023a0b5c0008549003e211c32680410bea105c01284a3096d0376041803d041e054c19880f1048601a603480cb26b20372065c7b32662212a034d177020e08ac0a78069057a056c06581351665090e041803d041e0cc48bb8243020e08ac0a78069057a056c09a8b330d5a110a121d029081e020c01e820f0662037617180dd116e11cc4c840dda0de037205ec20f0302144ca3880bd28e6064205ec03d0106083c345869d02a651c4002869100e640a40008331259a02f48a6829306220abc1678647140e148c09780bf246e100c1268243100109368bb83c5020e381c0ad424388e62bec114d3e501dd02f628992ac80e7054c0398e1322e501ce0a99173016640a4141827f0002054c0c08549260a34543268571238a01cc28784df00be11344488a5080e711848148001032245d4293812f04aa1334251877d0276011c202843b00e608a4115923f017908ae8bb82511495083e1a4803c83a70cdc121828b0436248c0e9891c817f090c125821b200100f60028083017e40a401e82cf045607ba051c24d041e26bc4c789b3014626a2126c97712de25cc0518974841f1ab4107939b0c0e1f1c0779217049d083e4d5895b0b8e093a01ec08322ee00f405f8243020e083c4ca89b3119a25da107c66b049a262445b940908e604bc9ac8990820f265c4da89b112f219ac42682b72921032e35691770886286c3628a48817f02fc01e91770106083c1288ab722ee) (ReplayFast.packedGroup 6 0x142fe82e101560b3a062c0071eca0312061c0d7000a478402080cb0002030c38d91c70b063c4478085e92381035e02580051d49030e02580051d4a478400280c31d75032e723806c8187040414d826b0002029c8f08233019607c442f800522ee035c8998e9f0b62375c08382571162158489d80c3083203e4404810f089e125c1e785cb0f2e1dec38b873101b9041e39287210da61cac06ec1db06660b02061c0c30582037439740c38666030c10140f98002217c8f0800508324e9432940d782020a6c13591e10466032c10f81f110be001406b855d0e4a1ca439086d30db21cac160833303b6157c07c939e8203087c0028e8e81f317a41398419084646ac9d283cf22563fc4162908081af217c002821f01ae41f489181a91fd103763cd820281af09cc2f4858f2381032e025800520ce40941358001052643c4020885f21da032c8e3871b0ace437c3c7829b27c23f52065d0f10b0a17a40f8821f1faa16c416282db079e10648d59038817b001466f8cec81630bfc83340a5806e0ecc8cf80ba80e702c4225404b80e60a0c002800700964cc413285770bc6230a025c00700e60a0c000827f059a001405e864b0bc2176c05286952a021a7c0bd804b08d2216a05ed161003a01cc14180af800a21548ca846a80e740a403985e31e4501ce3d88073071e0e2c0e140739196209437f406d800a0a1a02fc007059a0014036805f11d201cc92b8355005d01ce036805f11d2001c00280af0d2a01cc87f80e480e701b4057805f0d2a23a41e78001000a01cc7888d091cfe03947808313084e531439f40af8cfa01b402f88e909ea001405740738cfa01b402f88e909ea001403980af82921a92039c06d00be0f9c33e88e9000a1a5445e8073062a049cab38c2a80e70014036805f11d222ea036c5e5000a01cc27a86a125f20b3403640a1827621b4023849e80db008c036407380be06340c58073012a0282039c5e3000a017c97c80070f664cc40c684f500020b3400f80d704ca0b2417081b30f52035409d865b024a4aa4039847f1006152499f4073819601b61b4806c80bf13d400382cd003e001406285e3015e035c354833100be01cc7868c75042e02f206bc4d90cda169c24f40c5800e00141ba40af80020014003882b0d010296002894d2a4e2ff202fc00700be0d52050c191000e3bf40038005175e0644041800109ea028413e86a910de08cc17080b30a4e17dc998826481430014166808325f2495c05082330d0e008c43d40a18cf2001435187a9005d020e003868080eb001476e406d800a3bea034c00105c1017e025869502a619f42a48007000a40a402f82cf051209fc2f180690b6a01b45d684de80db187c0c08455034d01a605f902900020cc40a98549000a192403684df259a1134034406d800200149da8c4118762f445b88b931886169c01a81b51fad017e34a8001000a192c2f185b50c96054c8b993650c3d012e814806d000a55fc188804b171e311c17c8c0a80971ebc0a98181034e19f42a4815309be001435085df0bb64994000801f000e46fc0b9805f26b2193c3ca83b7059e0a2437c80a1009501b60a9914d0622001433e86a100ea011444b4063831e3afc0ca401b85121502009c0051e2100260fc8e8e800f001c002959700c6527c003c063000e004c00486950696512c00585a9039a000475a873b0e360cc43d4857303da19940028f111e1a3c046ae8c7500623a3a009c00906a20d2c009836b00c61a541a5800709f200140c38168802700241a890288013002427c8063000e0404a25801f0026006c002806d06da05b2036c009003e13e4009801b1065002603184f9000a00240368139031a062c09b95470106152495c8a71028e4ac4011827706d602bc0624083800e002404180630e760dbc6ef406d800e002404180630e7613e48ff883300d9020e00484f9000a018c00380830362046475a843d02960db465f4083800a2534052808300c6551c00082930316063400280b304ed02960049028810700142a2400980c6001c27c8005059a20442f195470012029409c818d0316020c0b380d70522098cab7827709aa48ea06bc063000e204427c800504d20b840e785a107de3b1a041c2cd003e020c1cb813104c60b82052c00900c6001c00285e3059a20440b781230bbe55bc104400980c6001c1668811088a0b340318007000a178c791881109f204e400480a51d8e166450940a58b361a1431c8f77276a2db402a4009859a018c2f18f2309f2020c0988008810705dc26b8899099205bc00f853b0bba551c209839680c7018c1668007000a0d44351881d2aa219e4241857f059a0014351881d150d01d600280e480c70014241800709f240a4000806300ea020c1738aa710ca04a4172856b0aee19e400b800f01ae556c7bb82cf06120b840a084850f29020e03a8063000a05ea03ac005105a018c2419581000a21ea031d029000a120c0038289010601d40b594730ace56041b68063087a08f408a8461297e330c4404083800a55448ea86a280eb00142418007067613e404186a110be2a9403a4083800a120c003833b004601d61b68005223e42a417c8e5680c705ac849400789f200141a98083000e1a8c93d8175046e2ff2003c08306a605bc002800705ee020c1a984f9068e018c4a64007810602441a984f923fe)))) (q (q (ReplayFast.packedGroup 6 0x283412c4007800a000402582ed006202ac009801b000e324c5a78b4d199e32048cb805f0b2232b48b782ef064232cc0f886950d2e332449c80088063001c0028c75000a40a414487bb20520a240098001025e006c02580051e263a9475d919700be029c0288ecb1e021d6c05283d906b252da009c2ed00250006003804b000a40a40008069051201dc04180311996411c8458ff701860a6c0fe804f0dd21b9436987210ac60772018c08300ee006c01b902900d201c414480010096001403a871b28961ea401980290cba027407e80311f623fa434a80a71c723fd2018d029000201a414480770106006c01b80750e3600cc038944b00521ea432e809d066207f434a8030813b012c0d68005201638bc8b1907d1f8a4164053919d073e013c09086d080eb01c414480010662012c00281f1046a0274019802b00ea402c8b18fc50152467203ac04b000a03f40188fb11fea3fa40538e3880630004025800500ea40f4018904280eb00ac14d807480670004003804b000a324c6308ca3191a45bc14d80332b21027611a81c700e216a414480070096001404e8c9318c2328c6468cc90bd20a6c01985852b220b1420c83ba813b0a24002809d1d7502a6002804b20161ba437286d30e4202bc83b825905ba1f4482c409d846a012c002809d1fea035c821409d81fa01c402580050b0a02747d88bdf17c2029c2f480c300a21b9437687210db24f543018dad083a10a4357948d0fa21ee47e783570eb9027601581c710c20f3c537408380ee40a40348289000200dc198801b000e012c0028c551a8e36646ac8d330bd207f404182351b2a16142d88031058a0b6c8e88d8a810740a40348289000a35640038c5500ee34cc0fe80011b32006c01b807106621c6c34a8d8b0062365203bc01b006e40a40348071043a04d203ac0a727aa564439391630dd6030a038c2890002001c02580052096333c6ce908f227a029c06186e50e421c642ae88b11bb63ff4745913e80d340a400080370036001c0028f131e2231d473f846b0b22527ca9383050626166c7478dc31e1900de8148036809b09ac8474037800a4e4c00080750036012c0028289006e01a40888083017601dc026807105e2406c05380c30dca1c842ae88b11f9e2824863407180ee0a24000804b000a387c72580a8809b084c00080830096001403882f11c3e01346d040718096001480d8dc9009b17a4026819b057d01a600d8075006e01a42cf952680d30a24000800700960014733904b199e423c6ce913d02b2029c06182130dd21b9436f872100e215744588ddb1ffa282489f403785120004025800500d2399c825908f227244f417890c9006e3ff43fb911e80d31b2c002811100d201de0038005013a3182034c069051202ec10a80010106161407e80768177001471782f120b1020e002837280ef0a24025800501060bc470f80771c5d020e144804b000a406c82c80778bd201dc0624069800a01a47304077814e00ac05d86e90dbe106421380770512000400380050152091c38d808280ef001409a81c701ba05640418077079e0f0206ed2cf1cb5006e814801a817b00140658e2f04d602f2065c04b000a409417f82fd05e6387c79f88272035006e02580051d4a001c002801b18e902a67178e6501ae383200dc0a90cca0014065801b000200147888d091d763a3c06bc5e9018646b49ce40cb8152001406587f71df5032e00291a08153001c025800520520004054828918ea3a947888d091d76030c37287210e3215746d78e8f0d9e3bea062d4af0187029c1d740af809e07640ef829b210d02a6332800510aa039492b83111df50276003800519660bc46564083800a437c17890b080d3001487682f121810146053802b116a0962026c0a9009900de2c285e9042a0a6c2d8871f0ef6080a01ac04b000a057a003c007005f0014684400f809600146178068800f012c06180cb006e0004149802f0472020c02580370002030c149802f047200d40658005000e1a1c34b8baf05ea02bc007839a805f030c0028051005d017e02f94ce80a300d432e80c328de00149c94035809600dc00080c305260b3401a80cb00a208e40624051818600142a04037800a030c02582b8806b030c025800501ba030c0258001052618b4025800101860a4c11d80cb006a014c01b804307f2027201bc04b0002030c1498645006a089411d82af000a00dc8238f3f20923ec481e85e70f4607d48128a070d2a237201bc0050002202421b82cd22ee00dc50b8a9b155e0cf4114403780020014028823f014e17a401b4051a24e0aa47f440378b1e00dc8c940358096000406182930196001432280d7044603dc01a9049207e01447d840f7809600146df8db11ba637646db80a70b22108c60b8a1c806b012c00080c30526032c3228005006a03dc7834035814e001410d80f91f3644bc01a88b523d103e62f4842301f23e9c2c894af0e1103e615591e908821c0430d40d78002012c00290472276375c89682ab23d2110407b872904361d1430d40cb81ae000400280cb1e21035e06b80c30096001406ecc2f0c7202aa06bc0d70186001406e826f1cfd037606b80cb0186012c0028001052620847d19133021a44b42c58dd701ba44ec9e78ff703f21dfc16140dd97ae47a206bc0cb0186012c002904705720002065c0c30096) (q (ReplayFast.packedGroup 6 0x6e429d817b030d04c620280868197121c04340c58152004c1ed8106814303f4057407180ea01b4102807080ff08740fd8615047d0016002815880c7143c0614005829e05fc01b803f02620694065867d000a0b7c09d80a100fe018c01080ad024a56749e240a1818a0e6a031c17f019600dc01f811b07da0ff4050850d00c504ee0988037027609c20a7c0bf026200dc09dc7cf027504c60a7817b0095045609a9185009502fe08a8303000d029e2ef85d30d321a241e686c8810b124c043402390be23a40ba4007800e09cc011828b0a5e021447988f51e720ccc8369250810b0a2c79c852f000e09cc27d91fb122d01560428086800f02fc00f80070cfa09cc8bb84f922be0d2c06280cb014e015419e817112124c740984007849620c409791fd000d008e0118272835b128c3644023804645dc12595170666490c49d4023804645dc48d82311239008e0a9818122e6031c011827b04fa032c8bb8915025a09e409887b909ea4aa43b39235126a233c49d4131810e092c4988131035909f68bb892084f7092c13d8867124509eead9824a84f3060409689311e72523213bc3c7010d06ee2778086835f06ec005801500ba06ba01ec03d2795006e01e801a84e700f419b4023807a008a138c03d207509be01e836684db00f4a40426b807a0b62134c03d15a1099e01e8b0a84c300f4582425d807a27a212cc03d1591095e01e8b0884ab00f44564251807a2c32126c03d1621091601e8a9c848700f44c9423f807a28c211ec03d15c108ee01e89ea847300f45654237807a2c3a11ac03d162908ae01e8ae2845300f44ca4225807a2b32111c03d1625087601e8a36843700f44c84217807a265a10ac03d1331084e01e8a26841f00f455e420b807a2b7a104c03d15c9080e01e836e83ff00f454841fd807a2a6a0fdc03d142907e601e8a9e83eb00f455041f3807a2a120f7c03d12e107b601e89ee83cf00f44eb41e5807a27b20f1c03d13b9077e01e89ce83bb00f44f841db807a25020ecc03d1545075601e8b1683a700f457341cf807a2b3a0b5c12b02d5068601a8107015e18d431d801311e20132095c0670256019c01b8009001e1dbc40f87cb0db6204c116888726621324231412b8c7a00d2033c00100ce04aa049c093010d05e62018086812f025c04340d382f2142406981790342379c2828707097609720dfd2e9010f06fc8bb8086837f06fc57795b3164106fe0e79177010e06fc8bb8867010d073e01e801f09f2035c8fe834b0cfa052c9758421026e0314065815909be01542f085d903e60f348ca86b927a1073601e836a81af00f41b580d6837f06fcac7899c837f00f48bb808703622bfa043c08715d906d615b8260810f2c8c04381b513e5021e01e8b01039e073449688c524ba2b540df8086839b00f458081b5039a27ca0dac1d30d622c7c8158a71018e23143b3923524622b548fe8421155204dc37c88cf0369074e01e8b01133e0a7c58f41cfa4b6267a0e6cfc7155106fe01b8529025e408458f41bd825e297a0dbc33f014d021e043915e836b06d48bb8b1c836b2ba435787ad163506ce020813481ef03dc0558135015e18d431180130202162c10587d326aa47320b5c53b02d506c6a8f8036835b0eac08341a9835245dc51241a9943e1abc3d68a22834b00f41aa4025826a052408f87e50049013e0278030833715bc1d140a1824a02820cac03d06d1064e40f8fbc807336646eb80f319950006000803880c7000403141918002236a0c7c00107b906360008392831700040db4187800206f2095c00102550616000836482cb00040b2417f800239120bdc0010731021e000808680cf0004033417780020a320b9c001050905c6000839482df000470e416d800250920b5c001100905a600082808137000404d416780021cca0afc0010549056e000927082b300045ba414f80020c720a4c0010529050600094b482770004405413580020a62098c00128ed04b60009322824700049a64121800209c208cc00121f904460009068820f0004770410180023ba207cc0011fb1033e00080ce81ef000473940dd800243da06bc0011dbd032e0008b9a818b00045ce40c38002065205ec001032502ee0008cb48163000483540af800233e2055c0011d5502a60008c68814f000476640a58002353204ec0011b51020e000905a80ef000488040758002440a038c0011fb901b60008cb880d30004838405f800243ea01ec03d006901468a480b92365013e00091b51af101360008ee2809700040df40378002063a01ac0011dd900ce05681a51bfd00c60008ee6805f000441f402b80024e2200dcae529622b7a009c0011dc9003e00089a4801300044944007852e092a002c03f1dfd000e45781d48003012c000800700020b34001838f0011000e00082cd000a20441698002800b001400780350001003e00082cd05a61f5a002c02f00020b34025800500da1fac007804d2095003e0178001059a001406580bd04d602c2004c06d069e1f5a003c499001d00060028d0905da000400d804b000a00c4055800700be3c4a003c00500363c4c0028f01000a012c17680310156004c2c78427000e295c0538ea4800f0014000804b05da00c40559197000e00ac009812f07b60f640048f3f2036410c177869520490026213919d0dd21b943ab87210766) (ReplayFast.packedGroup 6 0x52405680bb1d0619041238eb31d5a00cc10280e90d16016a019cb95172e4d8c1dd842f08f200cc07540d9805a03f46818cf1054600d432086931a010356037863b1d0502ee002805d1d061a6434e8246814301bc3178e8280bb01bc741863b00b901ce21883ba80bb02fc02e8005021a0884054806f0292000405681c9038e03a423c82050776028480b406f809a01cc0378103000d024626584db04310226238847504ad01f6355803680e731346328ed5000d01be06c8006807b4c1422b402d83e2001200dc02d03e20564012801b000a00dc097803d00ca044c933809100de299c8dc834303c501be01681f1000a056401e811324ce14bc048403d82b200b4012801b00e601bc29c803c80e700b41a0801a80df024401b812f02b2009400d81b103c61bd4115403d822a080c03780ba805b0564016803d0112007c03e825f00e6030a01ec03d02da01ce8bb809100e6006a01ed1770122006c01e80738a76563c06f403d805a04ac09f81c7003e045c0bf815904d605241a4867d0036055c03980d50242005c0c180db007a37fa090c01f022e00b41a4867d004e0784a2e946e80e70564016812b04d605fc0a4813f038e045c1a4867d003e02f4090807303c1037e01691770122037c00d820b178608aa0bfc5fd005a45dc048801b01be13b40dd949d04da539209fc159025600b41358117069217841244117a2ee045c04840df82b2037c04885390229037e08d8127027e0614332842d02b200940bf801b041e037c4ea413f82b2009400d89e1027e08aa0c2d2090035053e0c2814e805b056401289bb107a20ec109801b005a28b20acd177012206dc11591770122074c105801b09d650cc3c2926902b20a7410941ff807e00da0e9c1d30a6e02420e9c12b03fe006c207823d019a074a103c51129ad05660958159040e006c29b8091081e06dc13f81d2840f05fc55f8207041509fe11e80cd03fd081e70481b0837745dc0d8c1b7012105660ac81b1036f563c00d41b183620244a9f87830ba2006c0e2822a836305fc704820e82ff006c0bf9177012213ac9a581d282ff45dc0db41158376045200dc01b02b345dc048407b825e019403d401b8036045e2a5817f036e00dc09781b08037045c103801f09f2052c1a5867d003615240c08a711172014c2108159026e176435c8097027a018c26f401b822e081c00d834b02b1006e00f80650036025ca9084750f1a1bdc13f828102fe006c4ef930115250a06040817084ff006ca90878d0dee1e143b0847504e605fc00d89e126022a52139c4e902c60eac33283e30b8a0742103c11722be152c0bf81b71582152c0bf81b710ce20c4562812f00f506c64188ac081af064c06b417f836208aa096c4a50cd604bc0b1800f1549045e4c786ad22ee02443d6898a81b7009c1c4946480f713e4832401b803605fc139401b803600dc0979177012220c48bb81b722be2b0200dc037027204bc00f9177012208ac03d812b01b6082c00d80d105a2003c0b485b9040d036e01b812f045645dc048812d0b72182c7b6401b806e04bc04891eb08c2006c06d811680f708ac8bb809100f6024c0b880d10415082604b95b0836f0ccc0db9243012106de048802f13c2122c57b402f804a490c56b802f01dd035e10282770431024657c80910412035c15b8a9681af2bd410487ab049d024604880d6829f053c10c40d780120012048c0d7069202444c681b7041102461a484f901224baa08ac1150aad09f60938277010d09ee4e3873884f30aec30e4207810e1674103427381220562138c27708b103c607895c084df03c4711409981e20262074c0f101d1047e0788872800f047c0034117822e001a0ccc199000d021604280068127024c00341138226001a044c089000d09ae163800680fb01f4003407b80f6001a06dc0db000d0096012800680130024003417786a60e920b9c17702e5092e1e783bc84630f3c1dc4087880e021a10cc3ff010d081e2008086840b11f404341f787e6021a0cdc3f5010d06662448086832f0fb4043419587ca021a0c9c5df010d023e0478086830f0ed404341858bae021a0bac3f1010d05a61e58086829f0f24043412789ea021a08ec3d303ee08448ac411b8bca021a08ac0870922001a048c091000d043e233934081a7185406940ff9d6e31cc07e8d0481b3319437380ff19e9029e089822f04d5027e61a8383050d02567a7821a804b047400480a70236009408a403b956e408455d4025806e026c08d80d9000a047c0cc8127007e0e142c08095069a00943f5867f0076027a012c005006a052401281970821029e0538084821b045405f40a7821a043c004802f22fa06040618037079e106c04d834d008a4cc42878035014e0312087c009021a00dc01783cf083604d40c2863b02dd043601b803f021e0a3a04fc26f0329003e27b80868007000c10c8aab040e31fa004c2cf001e18f400482cf05aa1f8c0b4405f83d20c5c18f81c2801f003c101805e801f0b3c16a8037103e027c00782cf0f9e033a04fc037005e0b3c16a814f0fae0d34086400f859e0b5400787d702d1003e16a8037059e003c3238192801f0b3c16a9173022e29c48be803708ba027c00784db09961e1c3f283fe82d305a4167410d8c7e0b3c0ba810d1f5205ee223803682eb045c9d582e8829f026c0cd82ce8277))) (q (q (ReplayFast.packedGroup 6 0xd4c28191ff05a204bc070803b081a2cba02dc023005a011402d835306961b340d4405b804600b402284f9037a47fa022c00d003e13e453880c7028e45dc5968b33149a0d4c28195b123fe0b44032809701c21304598402da2ee002415e833d005a2ccc1bc8749242e1d7c00d402d804600b48bb8045067a002415e8a71018e06041bc87470e921d9c91a92170d76093c33784bb15b6522c1a591fd08422cbc09b86d6808b00340778ad90fde297a016d1770dde1b3455b4023805a01bc00680230012011427c807913f254fc3c6874f00be27142f0835313fa19ac418884102c604bc1d4805a80f3008c0048045119a219c4e8405b812e016a011c045001201e403f92232a2e219c3328023151501fe004807915720034004807900fa154c03f87810f5a19ac8b3884102c60ea401e8ab480ff0034558407d801a0024239847508da03bc593803d0cd6210a03dc473009901be016806f0cca01ec011c14b09f207441a585e10046056a03dc04522ee19ac56d9517166501be006802d22ee01bc4fb89ff0a6a47c43e0874f22ee0114100800880df00b4006804500de00248bb86ad1f8e21641be8879155e21d429a91f1240a1ee43df84bf097619c433a80ed0ece54643b292a10346067c195842a80df01140069177165a14d40048abb056e1bf2022d177008a07b403781cf22ee075493b87cd23f2050c8bb800925fa07d2037d177008a07b48bb822300de07d43e3870522ee075400486bb097e4bf2037c00d22ee19ac0ea86ad04ae00242e8853100de01ce11b840d03e901160068009008a01cc0fe84f90a5a11cca9f81d90f061e3435681550ba2485c37b81f3069607e40c5866b094a0ea41d586b5025e00f40c9805b084e4bdc122407380120114064807300f654fc54c878101da1274134407b801a09642f8826680e7011400480732a7e1e3437b87830ba22a64239823509f20d2c0c584a507520eac097803d0326016c1268065012e1db40ce807e80e7003400480ef229e1e04a158266808b079400680450f0a1d843c092350ece002412e847303be077408792770476079c03780d100f609ca037c4f9040a01ba022c00d001254fc12e402d801a45dc004802d042e076c10a821b153207ba016c00d001245dc01689b51292269c022846708e226b40c98127007a25e4064925f0be20cc44c2807d07a10116006800922ee269c4da86ad20060024026800322ee26d40228979040a0adc3ef80751d7601943209016805b002401680eb04a60272016c009010a0134102937d0f0248d4274809500e61f9c3f4894b127e0c9c15b830f29fa000c03a8eaf1d7619c433a8613005a0eb4320847b1d6501ce026820509d210fc039897b0fea1fcc285830f0ce219d4195885680e713a4004804d056e0324039827900ea3aea04ac00d001226a44a1942b12e50216006800908e626a44a1830d12e501d6323864500120b24001811f02dd01ce00480c9009a1bcc323930100ca0002037c14b0a8e064c01e827d0cfa0d2c42783d080c30464323811080bf0e04004405d84de0132027c2490482015c0784013884e0292004c00900ce00142f08035015602bc00980f7000e041c0d088f10062013405b862f0bce0402024c00d013e0a9a023c00d012901164bc89ad01a626d201ec12701ad00ae006818d00564eb4027403980ba3aa2006c00d02d5006608d81690261004600c801101e100a60e281f8801b04ac001860b0281002e093814e8007002c0038085026a00a40018047008a07dc0ca819b02ea159c102803d0c660b24323806f01d602d405f8039009200340f591e500e607a40308325141500f60148047008a066c0038205001603ac2d380bb060500a602281f7032a05d4003800b0ad6169c0c38029007a017a037c64700e9017e2a488d5038603947ac806f174a137a01ed46f014500a6022800b0b4e159c0428003008e066c0038029026a024c32391c51cfe342478889371d1d00a60c08567026a024c3198647017e00e400681eb00be06ba006c00d1a66366c66a82ad1c61003649b93571ff5002e022820501960214001804703ee066c00383bf026a002c00680290c660b2432380e9007a02fc90587150ef621f4067858b0b9616bc89d40cf8b0a172c5d585ad03d63fea05fcdb1190203cc6914085886250dc01b4003808a07dc0cd8007017e001c0228175033606540fb81f1010a191c0018b3b00e622fc5f78bb504222cf2042c1f1010902fe3be8647023902161068c1b00e630ec1ad8b4c80e739eca364047810a01160038037008e01cc0678045085e08c2039c5a300e502d660d89b916f501265b88b4d01e62de2022c037008e092c2b4816d04c900f66ca8dd501e63322007c0ad00a603a2003d2cf0276001c3d98036800f001c2d58049001e1c6c0dc92cf049605c404b8503045a0002003c71b009216ac13592cf0496001a012c0b5004a45340a88153024a136c0d580210f9e34540948045007a059c2f180bb8c8e039205acefb004a453400f80b50b0201140b94025a29a054409292b9004a06ac48080e880df1a0c03740a18326081413e403d816600f2049c2c9039204d2037c68b038501760d68026801f092c007405ba5a604c2019c6f908b1001e0498199000d000606a806f000a02a4086805d014203fc06c8b95172e00040e381c9017e) (ReplayFast.packedGroup 6 0x248bb8007011202e46c7401d801a45dc004801504de07c400b8305000e022400284eb0a5e15443c287610f021d9c1649081003e0e3400e824c803f0014004806b000e091424a85b10ea500660028009002a01ac0544017800e0014275852f0aa21e0c2e88157008d005600284eb0a5e15443c185d1038a005c00a800509d60024003852f0aa21e0c2e881c50032007c3c0942b019a079433e81270a2e1474003815309be09dc128401f800a13ac003852f0aa21e0c2e881c52696089200bc00703f1005600a86ad0031005600b8205024e064c00c8461000a13ac003852f0aa21e0491a801f269608e41e8801b06924c3c00a823e803f00142758009000e14bc2a887830ba219cc0144019800e14bc00284eb0aa21e0c2e881c50469005e006800509d60024003852f0aa21e0491a801904aa099c0fe8017285609c40df825d01c2038c30786c30cde00e200ec007000a13ac004934b0472420415a88e3047d006603d8008802f0034004800704ce098433981fc802b14bc00280090cde12fc35383310a99002ea22801a800f001c0028009001653dc3c0878d246a1d3c93b836126222ae2005c007000a4c44002917700122adc0da8b32800f0034002800922ee0cfc003800b001e03bc59986ad1fd600542218a4a802b45dc004834905921ef4041400f800a4cec00d400bab1e0012003c007000a45dc56d8df715b9001e002800929ee562c3c182b70ba207145454005800e002c0048005023e008c00f800f007a010c04c8013802a005c060400f800a00640028013005a006c35887ad12ed0016006802314e2031c016800b00ca001c0098009000a11cc43380ee800b003400485530f1a1bdc08482af0009002e0038005001a00b4157800b001e0cc400e802f001200b45019520803b0034016800b001211d48bb802309f22a9401d805c801f008c073800d005a002c157802f005a0024a5495208017001c009802d0046002409380a1001e4ac400e800b003207bc01994e28033004c0168009003223341214019802600b40b08008801f02840038013005a00240078019003b253c0b0895a80330034004802d000e028400780190662004c0118a7122be031c8e781a9003a0abc009802d001219cc0e5837f03f50076a8b823e80330034520400f8326049c0038023001e29c4552915f22ae06440c981270e36530c0bc81310c8e131a007c0a10326049c0038009005a008c2a481a50016003c38d808d02f224e43238070801f001c011800f11b20c5c0128122801f047432381c080170034239846d1345001e0138019003a0b240118009000e003c025802103fe002a010ca7106a6020404588b9026e0082007c00700320074164809b004606042a48233001e29c427c8081117205dc056814700c6176401d8149027a19fc26f400f8032007400382c900820024005c0f100a603d2003c02b0032007416485e1024e00dc0078007039208cc10f80910432002c26c86a7008a05240be8410808b18140a2832d039a0372007c0230032007416480370bc20604004804b026a003c0228091034d01160068884806f003401e8007110a04d2015c00d002600b401b8008803b0034009802d00120074015803788e611d404b821b119a25ca00ec22f05d2098c00e818f00ed0076006802d001211cc23a846d012e268c13b880c8033009c01b801d0092006431d81b2803b191c053801c803300dc0138019040a008c00480490c7604d411980451172081c078805900a651ea022c02700120064102802300761ecc078403b828e062413d4037804e006401182c9013600ec0a3808b006e062409b80c08077009c164803b02ca071c01f86090c762154a93846a8077003401181810032081401380c30a2200b42748461239e153c3c0923500260024078805900a6117c30794fc804f002409582c9000100660958018803b18fc7de4019801a45dc004826f024e1784001801d0412006426684a311ae111c098401d8006049c2f0802309b605340a3817b02610066006801d059245dc2f0800904de00640938027007602b40a4863b1e1e073477d403b80460b2404d81270a92002401d81490126096c33684df032e0c0a01dc2c90136049c2f080090cfe18ec01d84df098e09d49b44027801a0b2404d9177001209bc01380e902ca023c31d9368803b00340119177001209bc2f08019003a060400480e9034d00ee164809b024e002409a867f0c76137c0cb8e828033049c02a81690032000c043402f84361c0c1144013805e004c10a402f801a008c0098235005a0024133847314321e3437b87830ba229c4063812d0cd601940b181d90212025c15a821c8027008c009814714e200b40178035066222e48ae807d027204dc07d804d0c76191c0a44013801a00ec4b0802d001226a43b182c912f60adc009403b801a26a401680092a7e00ce3c6874f00bd004e016800908e601a405880030c7601840098030805b45dc01689b5005a45dc10b803303ad00e60048277024e028401e8043007100ce0069177005a26c401189b50d5a054c33e89a7101e15240048979081a26b48a88277024e028401e820509be010c251851d006500b60119177003e00b40ea86ad006e00348bb825714e2002409c81370df201ca016c00d0046007c27c917714e20024016804500b603bc5258fdb0d5a)) (q (ReplayFast.packedGroup 4 0xe00782228003003400a8001000a002403584eb000e14bc2a8878524d23b4c12c8703044900060028009002a01ac00b800100a20abc0334001802a00140ab80090002006400f811e80030034002815722ee002400380150112013403a8001001a45dc0048007002a022400281570006013403a852f006a00348bb8009000e02240028157009a09bc035862f0c7606cc078805900a651ec6d185110a4a077c54780bc8007005c00a800509d600240ab80110006047c00f800b001a0014004806b22ee001c04484eb0a5e15443c292690ec21e2425e84bf07c20f7c026800d002600140ab8009023e0b240f8806b22ee001c04484eb0a5e15443c686f704de18bc31d81b3006203c421380e300b2042c082801b28f60a8405980f926a2057c30b4003801a00140048017002a001c008801300d645dc0448c6f000619040624011802a005c0098005001201ac0ab8011023e01b2009c8eb003500460028009002a01ac03682c9002200340028009002a01ac8bb8007011213ac29785510f0a49a43b0815701ca21540978025007e0574188839d009d0046004800502ae0054008801d038e004c078401f800a055c0108008803b003400b8005001200540359177000e02240ab826f198a007c00e8ff10043015c10f822701e200fc099401f801a) (ReplayFast.packedGroup 0 0x3000a13ac00086650015000e00391770005000600391770002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25789 : (runProg 6 (evenMask 217) (s25789,get4 s25789 0) p25789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h31 h62 h64 h70 h78 h80 h87 h90 h93 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25789 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4082,Z7568,(R u1 Z3 1)⟩,⟨Z997,(R Z5313 u87 87),Z997,Z997⟩,⟨Z1885,Z6514,Z1885,Z1885⟩,⟨(R u62 Z2754 62),Z7196,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z175,Z4474,(R Z7677 u64 64),Z175⟩,⟨Z1125,(R Z5502 u127 127),Z1125,Z1125⟩,⟨(R u120 Z2083 120),(R Z6792 u64 64),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u107 Z3045 107),(R (R Z7307 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z369,Z4789,(R (R Z7786 u30 30) u64 64),Z369⟩,⟨(R u26 Z1327 26),Z5756,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2305 45),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3437,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3437,Z3437⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4994,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6186,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7014 u31 31) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3758,(R Z7461 u31 31),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4214,Z7593,(R u65 Z30 65)⟩,⟨Z1019,Z5353,Z1019,Z1019⟩,⟨Z1956,(R Z6568 u64 64),Z1956,Z1956⟩,⟨(R u120 Z2867 120),Z7227,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z192,(R Z4534 u93 93),(R Z7703 u30 30),Z192⟩,⟨Z1154,(R Z5546 u87 87),Z1154,Z1154⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6827,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3099 124),(R (R Z7329 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4854 u93 93),(R Z7822 u64 64),(R u1 Z414 1)⟩,⟨Z1398,(R (R Z5806 u106 106) u127 127),Z1398,Z1398⟩,⟨(R u109 Z2324 109),(R Z6944 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3517,Z7405,Z3517,Z3517⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z5028 u127 127),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z6264 u16 16) u31 31) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7052 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3810,Z7484,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4294,Z7625,(R u65 Z64 65)⟩,⟨Z1037,Z5390,Z1037,Z1037⟩,⟨Z2006,(R Z6698 u64 64),Z2006,Z2006⟩,⟨(R u120 Z2883 120),Z7251,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z271 u14 14),Z4596,(R Z7726 u64 64),(R Z271 u14 14)⟩,⟨(R Z1223 u56 56),(R (R Z5657 u93 93) u106 106),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u43 Z2225 43),(R Z6868 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3236 u31 31) u64 64),(R (R (R Z7345 u16 16) u31 31) u80 80),(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨(R u43 Z522 43),Z4927,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1427 26),Z5986,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6966 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3595,Z7423,Z3595,Z3595⟩⟩,⟨⟨Z883,(R Z5202 u106 106),Z883,Z883⟩,⟨Z1784,(R Z6320 u31 31),Z1784,Z1784⟩,⟨(R u113 Z2614 113),(R Z7109 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3879,Z7509,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4368 u127 127),Z7648,(R u65 Z128 65)⟩,⟨(R Z1091 u87 87),(R (R Z5458 u93 93) u106 106),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2049,(R Z6763 u64 64),Z2049,Z2049⟩,⟨(R u113 Z2937 113),(R Z7286 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z341,(R (R Z4690 u106 106) u127 127),Z7754,Z341⟩,⟨(R u26 Z1261 26),(R Z5710 u93 93),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2242,(R Z6907 u70 70),Z2242,Z2242⟩,⟨Z3357,(R (R (R Z7363 u16 16) u30 30) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z589,(R Z4951 u127 127),Z589,Z589⟩,⟨(R (R Z1490 u30 30) u31 31),(R Z6062 u70 70),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u49 Z2491 49),(R Z6985 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3654,Z7442,Z3654,Z3654⟩⟩,⟨⟨Z970,(R (R Z5262 u93 93) u106 106),Z970,Z970⟩,⟨Z1862,(R Z6399 u64 64),Z1862,Z1862⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z7176 u16 16) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,⟨Z4012,(R Z7541 u31 31),Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4096,Z7576,(R u1 Z18 1)⟩,⟨Z1001,Z5318,Z1001,Z1001⟩,⟨Z1889,Z6528,Z1889,Z1889⟩,⟨(R u120 Z2773 120),(R Z7206 u30 30),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z179,Z4488,Z7683,Z179⟩,⟨Z1132,(R Z5525 u87 87),Z1132,Z1132⟩,⟨Z2088,Z6801,Z2088,Z2088⟩,⟨(R u124 Z3083 124),(R (R Z7315 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z378 u16 16),Z4794,(R Z7801 u31 31),(R Z378 u16 16)⟩,⟨(R Z1381 u31 31),Z5763,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u45 Z2311 45),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3465,(R (R Z7388 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R u109 Z659 109),(R Z5002 u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1656,Z6214,Z1656,Z1656⟩,⟨(R u49 Z2525 49),(R Z7020 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3762,(R Z7465 u31 31),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z35,(R Z4230 u106 106),(R Z7601 u30 30),Z35⟩,⟨Z1024,(R Z5366 u93 93),Z1024,Z1024⟩,⟨Z1963,(R (R Z6626 u31 31) u64 64),Z1963,Z1963⟩,⟨(R u120 Z2871 120),Z7233,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4552 u93 93) u127 127),(R (R Z7711 u31 31) u64 64),(R u1 Z206 1)⟩,⟨Z1161,(R Z5554 u87 87),Z1161,Z1161⟩,⟨Z2177,Z6835,Z2177,Z2177⟩,⟨(R u124 Z3103 124),(R (R Z7333 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4868,Z7835,(R u65 Z446 65)⟩,⟨Z1408,(R Z5823 u106 106),Z1408,Z1408⟩,⟨Z2329,(R (R Z6951 u31 31) u70 70),Z2329,Z2329⟩,⟨Z3525,Z7411,Z3525,Z3525⟩⟩,⟨⟨(R Z773 u80 80),(R Z5035 u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1731,(R (R Z6280 u16 16) u80 80),Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3818,(R Z7488 u64 64),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4314 u87 87),(R Z7631 u64 64),(R u65 Z71 65)⟩,⟨Z1041,Z5398,Z1041,Z1041⟩,⟨Z2021,(R Z6712 u64 64),Z2021,Z2021⟩,⟨(R u120 Z2887 120),(R (R Z7257 u30 30) u31 31),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z308,(R Z4620 u127 127),(R Z7732 u64 64),Z308⟩,⟨(R u120 Z1240 120),Z5664,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u107 Z2229 107),(R Z6877 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3309 124),(R (R Z7351 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4932,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u124 Z1448 124),Z6010,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6971 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3615,Z7427,Z3615,Z3615⟩⟩,⟨⟨Z922,(R Z5216 u106 106),Z922,Z922⟩,⟨(R u107 Z1818 107),Z6336,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7127 u64 64),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3883,Z7516,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4380 u87 87) u93 93),(R Z7653 u30 30),Z158⟩,⟨Z1096,Z5465,Z1096,Z1096⟩,⟨Z2054,(R (R (R Z6770 u16 16) u30 30) u80 80),Z2054,Z2054⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R Z7293 u16 16) u80 80),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R Z349 u87 87),Z4742,Z7760,(R Z349 u87 87)⟩,⟨(R Z1304 u90 90),(R Z5718 u93 93),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2247 43),(R Z6913 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3375,(R (R (R Z7367 u16 16) u30 30) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z594,(R Z4960 u106 106),Z594,Z594⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z6078 u70 70),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2507 113),(R Z6989 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3682,Z7447,Z3682,Z3682⟩⟩,⟨⟨(R Z984 u87 87),Z5269,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1867,Z6454,Z1867,Z1867⟩,⟨(R u49 Z2688 49),(R (R (R Z7180 u16 16) u31 31) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z4055,(R Z7551 u64 64),Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4104,Z7581,(R u65 Z22 65)⟩,⟨Z1005,(R Z5326 u127 127),Z1005,Z1005⟩,⟨(R u109 Z1924 109),(R Z6540 u31 31),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2801,Z7216,Z2801,Z2801⟩⟩,⟨⟨Z184,Z4496,(R Z7688 u30 30),Z184⟩,⟨(R Z1142 u70 70),(R (R Z5532 u87 87) u93 93),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2093,(R Z6810 u31 31),Z2093,Z2093⟩,⟨(R u124 Z3091 124),(R (R Z7320 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z389,Z4808,(R (R Z7807 u31 31) u64 64),Z389⟩,⟨Z1387,(R Z5773 u127 127),Z1387,Z1387⟩,⟨(R u109 Z2315 109),(R Z6935 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3491,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z5013,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1664,(R (R Z6234 u16 16) u80 80),Z1664,Z1664⟩,⟨(R u49 Z2529 49),(R Z7028 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3767,Z7472,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4254,(R Z7608 u31 31),(R u1 Z39 1)⟩,⟨Z1028,Z5375,Z1028,Z1028⟩,⟨Z1981,Z6646,Z1981,Z1981⟩,⟨(R u120 Z2875 120),Z7238,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u65 Z237 65),Z4564,(R Z7717 u64 64),(R u65 Z237 65)⟩,⟨Z1204,(R (R Z5565 u87 87) u127 127),Z1204,Z1204⟩,⟨(R u43 Z2213 43),Z6843,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3121 45),(R (R Z7337 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u26 Z462 26),Z4878,(R Z7842 u64 64),(R u26 Z462 26)⟩,⟨Z1413,(R Z5846 u127 127),Z1413,Z1413⟩,⟨(R u45 Z2334 45),(R Z6957 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3551,(R Z7415 u31 31),Z3551,Z3551⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5042 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z6296,Z1755,Z1755⟩,⟨(R u49 Z2579 49),(R Z7081 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3854,(R Z7500 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4330,Z7638,(R u1 Z100 1)⟩,⟨Z1046,(R Z5421 u87 87),Z1046,Z1046⟩,⟨Z2035,(R Z6720 u70 70),Z2035,Z2035⟩,⟨(R u120 Z2891 120),(R Z7268 u31 31),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z318,Z4630,(R Z7741 u31 31),Z318⟩,⟨Z1244,(R Z5671 u127 127),Z1244,Z1244⟩,⟨(R u107 Z2234 107),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3321,(R (R Z7355 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u107 Z556 107),Z4940,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u124 Z1458 124),(R Z6034 u70 70),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6975 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3620,Z7431,Z3620,Z3620⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z5229 u87 87) u106 106),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1841,(R Z6346 u64 64),Z1841,Z1841⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7149 u31 31),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨(R Z3918 u87 87),Z7524,(R Z3918 u87 87),(R Z3918 u87 87)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4398 u87 87) u106 106),(R (R Z7659 u30 30) u64 64),Z162⟩,⟨Z1102,(R Z5472 u127 127),Z1102,Z1102⟩,⟨Z2062,(R (R Z6775 u16 16) u80 80),Z2062,Z2062⟩,⟨(R u43 Z3011 43),(R (R Z7297 u16 16) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z353,Z4768,(R Z7765 u64 64),Z353⟩,⟨(R u26 Z1310 26),(R (R Z5726 u93 93) u106 106),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3390,(R (R (R Z7371 u16 16) u31 31) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z613 u80 80),(R Z4969 u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z6098 u64 64) u70 70),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2511 113),(R Z6996 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3708,Z7451,Z3708,Z3708⟩⟩,⟨⟨Z989,(R Z5276 u127 127),Z989,Z989⟩,⟨Z1874,Z6476,Z1874,Z1874⟩,⟨(R u113 Z2718 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z4064,(R Z7556 u64 64),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4206,Z7586,(R u65 Z26 65)⟩,⟨Z1009,(R Z5333 u87 87),Z1009,Z1009⟩,⟨Z1943,Z6554,Z1943,Z1943⟩,⟨(R Z2810 u56 56),Z7222,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z188,(R Z4520 u93 93),Z7693,Z188⟩,⟨(R Z1147 u70 70),(R (R (R Z5541 u87 87) u93 93) u127 127),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6821 u31 31),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z3095 124),(R (R (R Z7324 u16 16) u31 31) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z402 u70 70),(R Z4843 u106 106),(R Z7813 u31 31),(R Z402 u70 70)⟩,⟨Z1392,(R Z5790 u106 106),Z1392,Z1392⟩,⟨(R u109 Z2320 109),(R Z6939 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3500,Z7401,Z3500,Z3500⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z5020 u127 127),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R Z1676 u80 80),(R (R Z6250 u16 16) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2549 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3794,Z7477,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4266,Z7614,(R u1 Z43 1)⟩,⟨Z1032,Z5382,Z1032,Z1032⟩,⟨(R Z1993 u70 70),Z6684,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2879 120),Z7246,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z263,Z4572,(R Z7722 u64 64),Z263⟩,⟨Z1212,(R (R (R Z5576 u87 87) u106 106) u127 127),Z1212,Z1212⟩,⟨(R u43 Z2221 43),(R (R Z6855 u30 30) u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R Z7341 u16 16) u80 80),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4893 u106 106) u127 127),(R Z7848 u64 64),(R u78 Z496 78)⟩,⟨Z1419,Z5970,Z1419,Z1419⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6961 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3575,Z7419,Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5194 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1779 u106 106),Z6306,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u113 Z2604 113),(R Z7098 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3873,Z7505,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4348 u106 106),(R Z7642 u64 64),(R u65 Z118 65)⟩,⟨Z1067,Z5444,Z1067,Z1067⟩,⟨Z2044,Z6751,Z2044,Z2044⟩,⟨(R u113 Z2921 113),Z7274,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z328,Z4656,(R Z7746 u31 31),Z328⟩,⟨(R Z1248 u87 87),Z5682,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2238 107),(R Z6902 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3328,(R (R Z7359 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z579,Z4944,Z579,Z579⟩,⟨Z1484,(R Z6052 u70 70),Z1484,Z1484⟩,⟨(R Z2484 u80 80),(R (R Z6981 u64 64) u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3639,(R Z7435 u30 30),Z3639,Z3639⟩⟩,⟨⟨Z957,(R Z5252 u106 106),Z957,Z957⟩,⟨Z1852,(R Z6372 u31 31),Z1852,Z1852⟩,⟨(R u124 Z2663 124),(R Z7171 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3984,(R Z7536 u30 30),Z3984,Z3984⟩⟩⟩,⟨⟨⟨Z167,(R Z4403 u87 87),Z7668,Z167⟩,⟨Z1111,(R Z5488 u106 106),Z1111,Z1111⟩,⟨(R u120 Z2078 120),Z6781,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7302 u16 16) u80 80),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z359,(R Z4778 u106 106),(R (R Z7774 u30 30) u31 31),Z359⟩,⟨(R u26 Z1317 26),(R (R Z5746 u93 93) u127 127),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R (R (R Z6923 u16 16) u30 30) u70 70) u80 80),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3401,(R (R (R Z7375 u16 16) u31 31) u80 80),Z3401,Z3401⟩⟩,⟨⟨(R Z617 u80 80),(R Z4974 u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),(R Z6166 u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7003 u30 30) u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3733,(R Z7456 u30 30),Z3733,Z3733⟩⟩,⟨⟨Z993,(R Z5291 u127 127),Z993,Z993⟩,⟨Z1879,Z6496,Z1879,Z1879⟩,⟨(R u113 Z2726 113),Z7192,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z4074,Z7564,Z4074,Z4074⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4084,(R Z7569 u30 30),(R u1 Z4 1)⟩,⟨Z998,Z5315,Z998,Z998⟩,⟨Z1886,Z6516,Z1886,Z1886⟩,⟨(R Z2757 u56 56),Z7198,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z176,Z4476,Z7678,Z176⟩,⟨Z1126,(R (R Z5521 u87 87) u93 93),Z1126,Z1126⟩,⟨Z2084,Z6794,Z2084,Z2084⟩,⟨(R u124 Z3079 124),(R (R Z7308 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z372,Z4790,(R (R Z7790 u30 30) u64 64),Z372⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5760 u127 127),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u45 Z2306 45),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3460,(R (R Z7383 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4996 u106 106),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1652,Z6194,Z1652,Z1652⟩,⟨Z2522,(R (R (R Z7015 u31 31) u64 64) u70 70),Z2522,Z2522⟩,⟨Z3759,(R Z7462 u31 31),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4216,Z7595,(R u65 Z31 65)⟩,⟨Z1021,(R Z5357 u106 106),Z1021,Z1021⟩,⟨Z1959,(R Z6594 u30 30),Z1959,Z1959⟩,⟨(R u120 Z2868 120),Z7228,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z193,(R Z4535 u93 93),(R (R Z7704 u30 30) u64 64),Z193⟩,⟨Z1155,(R (R Z5550 u87 87) u127 127),Z1155,Z1155⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6828 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3100 124),(R (R Z7330 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z429,(R (R Z4858 u93 93) u127 127),(R Z7826 u64 64),Z429⟩,⟨Z1399,(R Z5810 u127 127),Z1399,Z1399⟩,⟨(R u109 Z2325 109),(R (R Z6945 u64 64) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3519,Z7406,Z3519,Z3519⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z5029,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6266 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3813,(R Z7485 u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4296,(R Z7626 u64 64),(R u65 Z65 65)⟩,⟨Z1038,(R Z5391 u106 106),Z1038,Z1038⟩,⟨Z2017,(R Z6706 u64 64),Z2017,Z2017⟩,⟨(R u120 Z2884 120),Z7253,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4600 u106 106),Z7728,(R Z272 u14 14)⟩,⟨(R Z1224 u56 56),(R Z5658 u93 93),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u107 Z2226 107),Z6869,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3237 u31 31),(R (R Z7346 u16 16) u80 80),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u43 Z531 43),Z4929,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1430,Z5988,Z1430,Z1430⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6967 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3596,Z7424,Z3596,Z3596⟩⟩,⟨⟨(R u26 Z894 26),Z5203,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u43 Z1789 43),Z6330,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),Z7115,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3880,Z7510,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4374 u87 87),Z7649,(R u65 Z130 65)⟩,⟨(R Z1093 u93 93),(R Z5459 u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2050,(R (R Z6766 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2942,Z7288,Z2942,Z2942⟩⟩,⟨⟨Z344,(R (R Z4692 u106 106) u127 127),Z7756,Z344⟩,⟨Z1270,(R (R Z5711 u93 93) u106 106),Z1270,Z1270⟩,⟨(R u43 Z2243 43),(R (R Z6909 u31 31) u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3359,(R (R (R Z7364 u16 16) u30 30) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z590 u16 16),(R Z4952 u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u78 Z1559 78),(R Z6064 u70 70),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u49 Z2495 49),(R Z6986 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3672,(R Z7443 u64 64),Z3672,Z3672⟩⟩,⟨⟨Z972,(R Z5263 u93 93),Z972,Z972⟩,⟨Z1863,(R Z6400 u64 64),Z1863,Z1863⟩,⟨(R u120 Z2673 120),(R (R Z7177 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z4032,(R (R Z7545 u31 31) u64 64),Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4098 u106 106),(R Z7577 u64 64),(R u65 Z19 65)⟩,⟨Z1002,Z5320,Z1002,Z1002⟩,⟨Z1890,(R Z6530 u64 64),Z1890,Z1890⟩,⟨(R u120 Z2776 120),(R Z7207 u31 31),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z181,(R Z4490 u106 106),(R Z7684 u64 64),Z181⟩,⟨Z1134,(R (R Z5526 u87 87) u106 106),Z1134,Z1134⟩,⟨Z2090,Z6803,Z2090,Z2090⟩,⟨(R u124 Z3085 124),(R (R Z7316 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4798 u127 127),(R (R Z7802 u31 31) u64 64),(R Z379 u16 16)⟩,⟨(R Z1382 u31 31),(R Z5767 u127 127),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 Z2312 45),(R Z6932 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3467,(R (R Z7390 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z5006 u93 93) u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1658,Z6216,Z1658,Z1658⟩,⟨(R u49 Z2526 49),(R (R Z7021 u64 64) u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3763,(R Z7466 u31 31),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4232 u106 106),(R Z7602 u30 30),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z5367 u93 93) u106 106),Z1025,Z1025⟩,⟨Z1967,(R (R Z6628 u31 31) u64 64),Z1967,Z1967⟩,⟨(R u120 Z2872 120),Z7234,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u65 Z231 65),Z4556,Z7712,(R u65 Z231 65)⟩,⟨Z1164,(R Z5559 u87 87),Z1164,Z1164⟩,⟨Z2178,Z6836,Z2178,Z2178⟩,⟨(R u124 Z3104 124),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4870 u106 106),(R Z7836 u64 64),(R u65 Z449 65)⟩,⟨Z1409,(R (R Z5827 u106 106) u127 127),Z1409,Z1409⟩,⟨(R u45 Z2330 45),(R Z6952 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3545,Z7412,Z3545,Z3545⟩⟩,⟨⟨(R Z774 u80 80),(R Z5036 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1742,(R (R Z6288 u16 16) u80 80),Z1742,Z1742⟩,⟨(R u113 Z2558 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3820,Z7490,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4316 u87 87),(R Z7632 u64 64),(R Z87 u70 70)⟩,⟨Z1042,(R Z5403 u106 106),Z1042,Z1042⟩,⟨Z2022,(R Z6714 u70 70),Z2022,Z2022⟩,⟨(R u120 Z2888 120),(R Z7263 u30 30),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z309,Z4624,(R (R Z7733 u30 30) u31 31),Z309⟩,⟨Z1241,Z5665,Z1241,Z1241⟩,⟨(R u107 Z2230 107),(R Z6880 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u120 Z3310 120),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4936 u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u124 Z1449 124),Z6012,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2435,(R Z6972 u70 70),Z2435,Z2435⟩,⟨Z3616,Z7428,Z3616,Z3616⟩⟩,⟨⟨(R Z930 u90 90),Z5217,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1819 107),Z6338,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2651 u56 56),Z7134,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3884,Z7517,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z159,(R Z4384 u87 87),(R Z7654 u30 30),Z159⟩,⟨Z1098,Z5466,Z1098,Z1098⟩,⟨Z2056,(R (R (R Z6771 u16 16) u31 31) u80 80),Z2056,Z2056⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R Z7294 u16 16) u80 80),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4745 u106 106),Z7761,(R Z350 u87 87)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5719 u93 93) u106 106),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2249 43),(R Z6915 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3378,(R (R (R Z7368 u16 16) u30 30) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z605,Z4961,Z605,Z605⟩,⟨(R (R (R Z1620 u87 87) u93 93) u127 127),(R Z6086 u70 70),(R (R (R Z1620 u87 87) u93 93) u127 127),(R (R (R Z1620 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2508 113),(R Z6990 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3684,Z7448,Z3684,Z3684⟩⟩,⟨⟨(R Z985 u87 87),Z5270,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1869,Z6456,Z1869,Z1869⟩,⟨(R u49 Z2694 49),(R (R Z7183 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z4056,Z7552,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4120 u127 127),Z7583,(R u65 Z23 65)⟩,⟨Z1006,(R (R Z5329 u87 87) u93 93),Z1006,Z1006⟩,⟨(R u109 Z1925 109),Z6542,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2802,Z7217,Z2802,Z2802⟩⟩,⟨⟨Z185,(R Z4512 u127 127),(R Z7689 u31 31),Z185⟩,⟨(R Z1144 u70 70),(R (R Z5534 u87 87) u93 93),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u120 Z2094 120),(R Z6817 u64 64),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u124 Z3092 124),(R (R Z7321 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z398,(R (R Z4820 u87 87) u106 106),(R Z7809 u31 31),Z398⟩,⟨Z1388,(R Z5774 u106 106),Z1388,Z1388⟩,⟨(R u109 Z2316 109),(R Z6936 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3495,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z5014,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1666,(R (R Z6242 u16 16) u80 80),Z1666,Z1666⟩,⟨(R u49 Z2530 49),(R Z7029 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3773,(R Z7473 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4256,(R Z7610 u31 31),(R u1 Z40 1)⟩,⟨Z1029,(R Z5376 u106 106),Z1029,Z1029⟩,⟨Z1990,(R Z6650 u64 64),Z1990,Z1990⟩,⟨(R u120 Z2876 120),(R Z7240 u31 31),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4566 u106 106),Z7718,(R u65 Z239 65)⟩,⟨Z1206,(R Z5567 u87 87),Z1206,Z1206⟩,⟨(R u43 Z2214 43),(R Z6847 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R (R Z3153 u93 93) u126 126) u127 127),(R (R Z7338 u16 16) u80 80),(R (R (R Z3153 u93 93) u126 126) u127 127),(R (R (R Z3153 u93 93) u126 126) u127 127)⟩⟩,⟨⟨Z463,(R Z4882 u127 127),(R Z7845 u64 64),Z463⟩,⟨(R u26 Z1414 26),(R (R Z5856 u106 106) u127 127),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6958 u64 64) u70 70),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3569,Z7416,Z3569,Z3569⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5046 u106 106) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,Z6300,Z1756,Z1756⟩,⟨(R u49 Z2588 49),(R Z7087 u31 31),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3861,Z7501,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4331,Z7639,(R u65 Z115 65)⟩,⟨Z1063,(R (R Z5425 u87 87) u106 106),Z1063,Z1063⟩,⟨Z2038,(R Z6729 u70 70),Z2038,Z2038⟩,⟨(R u120 Z2892 120),(R Z7269 u31 31),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z320,Z4632,(R Z7742 u31 31),Z320⟩,⟨(R u120 Z1245 120),Z5672,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u107 Z2235 107),(R Z6890 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3322,(R (R Z7356 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u107 Z557 107),(R Z4941 u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 Z1459 124),(R (R (R Z6038 u16 16) u70 70) u80 80),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6977 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3632,Z7432,Z3632,Z3632⟩⟩,⟨⟨(R Z934 u90 90),(R Z5230 u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1844,(R Z6348 u64 64),Z1844,Z1844⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z7162 u64 64),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,⟨Z3926,Z7526,Z3926,Z3926⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4400 u87 87) u106 106),(R Z7662 u31 31),Z164⟩,⟨Z1105,(R Z5475 u106 106),Z1105,Z1105⟩,⟨Z2064,(R (R Z6776 u16 16) u80 80),Z2064,Z2064⟩,⟨(R u43 Z3015 43),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z354,Z4772,(R Z7767 u64 64),Z354⟩,⟨(R u26 Z1311 26),(R Z5733 u93 93),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2275 107),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3392,(R (R (R Z7372 u16 16) u31 31) u80 80),Z3392,Z3392⟩⟩,⟨⟨(R Z614 u80 80),(R Z4971 u87 87),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R Z1624 u87 87) u93 93) u127 127),(R (R Z6100 u64 64) u70 70),(R (R (R Z1624 u87 87) u93 93) u127 127),(R (R (R Z1624 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2512 113),(R Z6997 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3713,(R Z7452 u64 64),Z3713,Z3713⟩⟩,⟨⟨Z990,Z5280,Z990,Z990⟩,⟨Z1875,Z6484,Z1875,Z1875⟩,⟨(R u113 Z2719 113),Z7189,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨(R Z4065 u87 87),Z7559,(R Z4065 u87 87),(R Z4065 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4208,(R Z7587 u64 64),(R u65 Z27 65)⟩,⟨Z1016,(R Z5335 u87 87),Z1016,Z1016⟩,⟨Z1949,Z6556,Z1949,Z1949⟩,⟨(R Z2811 u56 56),Z7223,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z189,(R Z4524 u93 93),Z7695,Z189⟩,⟨Z1149,(R Z5543 u87 87),Z1149,Z1149⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6823,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 Z3096 124),(R (R Z7325 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4844,(R Z7815 u31 31),(R (R Z403 u70 70) u80 80)⟩,⟨Z1394,(R Z5796 u106 106),Z1394,Z1394⟩,⟨(R u109 Z2321 109),(R Z6941 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3501,(R Z7402 u30 30),Z3501,Z3501⟩⟩,⟨⟨Z724,Z5021,Z724,Z724⟩,⟨(R Z1677 u80 80),(R (R (R Z6258 u16 16) u30 30) u80 80),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2550 113),(R (R Z7035 u64 64) u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3795,(R Z7478 u64 64),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4269 u93 93),Z7615,(R u1 Z44 1)⟩,⟨Z1034,(R Z5384 u106 106),Z1034,Z1034⟩,⟨(R Z1994 u70 70),(R Z6686 u64 64),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2880 120),(R Z7247 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4586 u127 127),Z7723,(R Z268 u14 14)⟩,⟨Z1215,(R (R Z5580 u87 87) u127 127),Z1215,Z1215⟩,⟨(R u43 Z2222 43),(R Z6856 u31 31),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4897 u127 127),(R Z7850 u64 64),(R (R Z509 u90 90) u106 106)⟩,⟨Z1421,Z5972,Z1421,Z1421⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6962 u30 30) u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3578,Z7420,Z3578,Z3578⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5197 u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1780,Z6308,Z1780,Z1780⟩,⟨(R u113 Z2605 113),(R Z7099 u31 31),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3874,Z7506,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4350,(R Z7643 u30 30),(R u65 Z125 65)⟩,⟨Z1078,(R Z5448 u106 106),Z1078,Z1078⟩,⟨Z2046,Z6752,Z2046,Z2046⟩,⟨(R u113 Z2924 113),(R Z7277 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z330,(R Z4672 u127 127),(R (R Z7747 u31 31) u64 64),Z330⟩,⟨Z1254,(R Z5693 u106 106),Z1254,Z1254⟩,⟨(R u107 Z2239 107),(R Z6904 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3351,(R (R Z7360 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z586 u16 16),Z4945,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1487 u30 30) u31 31),(R Z6054 u70 70),(R (R Z1487 u30 30) u31 31),(R (R Z1487 u30 30) u31 31)⟩,⟨(R Z2485 u80 80),(R Z6982 u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3641,(R Z7436 u31 31),Z3641,Z3641⟩⟩,⟨⟨Z958,Z5253,Z958,Z958⟩,⟨Z1853,Z6382,Z1853,Z1853⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z7172 u64 64),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,⟨(R Z3996 u87 87),(R Z7537 u30 30),(R Z3996 u87 87),(R Z3996 u87 87)⟩⟩⟩,⟨⟨⟨Z172,(R Z4404 u87 87),Z7669,Z172⟩,⟨Z1114,Z5489,Z1114,Z1114⟩,⟨Z2079,Z6783,Z2079,Z2079⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7303 u16 16) u80 80),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z363,(R Z4783 u127 127),(R (R (R Z7775 u30 30) u31 31) u64 64),Z363⟩,⟨(R u26 Z1321 26),Z5753,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 Z2299 45),(R (R (R (R Z6924 u16 16) u31 31) u70 70) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3432,(R (R (R (R Z7376 u16 16) u31 31) u64 64) u80 80),Z3432,Z3432⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4978 u87 87) u127 127),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R Z6168 u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z7005 u30 30) u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3735,(R Z7457 u30 30),Z3735,Z3735⟩⟩,⟨⟨Z994,(R Z5298 u106 106),Z994,Z994⟩,⟨Z1880,(R Z6498 u30 30),Z1880,Z1880⟩,⟨Z2731,(R Z7193 u30 30),Z2731,Z2731⟩,⟨Z4076,(R Z7565 u64 64),Z4076,Z4076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4088,Z7571,(R u1 Z8 1)⟩,⟨Z999,(R Z5316 u93 93),Z999,Z999⟩,⟨Z1887,Z6518,Z1887,Z1887⟩,⟨(R u120 Z2764 120),Z7200,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z177,Z4480,Z7680,Z177⟩,⟨Z1128,(R Z5522 u87 87),Z1128,Z1128⟩,⟨(R u120 Z2085 120),Z6796,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u124 Z3080 124),(R (R Z7310 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z375 u16 16),Z4791,(R Z7797 u31 31),(R Z375 u16 16)⟩,⟨Z1360,Z5761,Z1360,Z1360⟩,⟨(R u45 Z2309 45),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3462,(R (R Z7386 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4997,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1653,Z6206,Z1653,Z1653⟩,⟨(R u49 Z2523 49),(R Z7017 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3760,(R Z7463 u31 31),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4220,(R Z7596 u64 64),(R u65 Z32 65)⟩,⟨Z1022,Z5358,Z1022,Z1022⟩,⟨Z1960,(R Z6612 u31 31),Z1960,Z1960⟩,⟨(R u120 Z2869 120),(R Z7230 u31 31),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4536 u93 93),(R Z7706 u31 31),(R u1 Z195 1)⟩,⟨Z1158,(R Z5551 u87 87),Z1158,Z1158⟩,⟨Z2175,Z6832,Z2175,Z2175⟩,⟨(R u124 Z3101 124),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4862 u106 106),(R Z7829 u64 64),(R u65 Z434 65)⟩,⟨Z1401,(R Z5817 u106 106),Z1401,Z1401⟩,⟨(R u109 Z2326 109),(R Z6947 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3521,Z7408,Z3521,Z3521⟩⟩,⟨⟨Z764,(R Z5030 u106 106),Z764,Z764⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6274 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3816,Z7486,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4310 u127 127),Z7628,(R u65 Z69 65)⟩,⟨Z1039,Z5392,Z1039,Z1039⟩,⟨Z2018,(R Z6708 u64 64),Z2018,Z2018⟩,⟨(R u120 Z2885 120),Z7255,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z273 u14 14),Z4602,(R Z7729 u64 64),(R Z273 u14 14)⟩,⟨Z1238,(R (R Z5662 u93 93) u127 127),Z1238,Z1238⟩,⟨(R u107 Z2227 107),(R Z6873 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7347 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4930,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u124 Z1446 124),Z5990,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6969 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3613,(R Z7425 u30 30),Z3613,Z3613⟩⟩,⟨⟨Z906,(R Z5207 u127 127),Z906,Z906⟩,⟨Z1807,Z6332,Z1807,Z1807⟩,⟨Z2628,Z7123,Z2628,Z2628⟩,⟨Z3881,(R Z7511 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z141,(R Z4376 u87 87),Z7650,Z141⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5463 u93 93) u127 127),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2051,(R (R Z6767 u16 16) u80 80),Z2051,Z2051⟩,⟨Z2946,(R Z7289 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z347 u87 87),(R Z4706 u127 127),Z7757,(R Z347 u87 87)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5712 u93 93),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2244 43),(R Z6910 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3372,(R (R (R Z7365 u16 16) u30 30) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z591 u16 16),(R Z4955 u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R Z6072 u31 31) u70 70),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u49 Z2505 49),(R Z6987 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3677,(R Z7444 u30 30),Z3677,Z3677⟩⟩,⟨⟨Z982,(R (R Z5267 u93 93) u127 127),Z982,Z982⟩,⟨Z1864,Z6404,Z1864,Z1864⟩,⟨(R u124 Z2674 124),(R (R Z7178 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨(R Z4048 u127 127),Z7547,(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4100 u106 106),Z7578,(R u65 Z20 65)⟩,⟨Z1003,(R Z5321 u106 106),Z1003,Z1003⟩,⟨(R u45 Z1892 45),(R Z6532 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2785 u126 126),(R Z7214 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z182,(R Z4492 u106 106),Z7685,Z182⟩,⟨Z1136,(R Z5527 u87 87),Z1136,Z1136⟩,⟨(R u120 Z2091 120),(R Z6805 u64 64),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u124 Z3089 124),(R (R Z7317 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z385,Z4803,(R Z7803 u31 31),Z385⟩,⟨(R Z1383 u31 31),(R Z5768 u106 106),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2313 109),(R Z6933 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3488,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z716 78),(R Z5007 u93 93),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1660,Z6218,Z1660,Z1660⟩,⟨(R u49 Z2527 49),(R Z7025 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3764,(R (R Z7467 u31 31) u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4236,(R (R Z7604 u30 30) u64 64),(R u1 Z37 1)⟩,⟨Z1026,(R (R Z5372 u93 93) u127 127),Z1026,Z1026⟩,⟨Z1972,Z6630,Z1972,Z1972⟩,⟨(R u120 Z2873 120),Z7236,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4558,Z7713,(R u65 Z232 65)⟩,⟨Z1167,(R (R Z5560 u87 87) u106 106),Z1167,Z1167⟩,⟨(R u43 Z2210 43),(R Z6838 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R (R Z7335 u16 16) u31 31) u80 80),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z455,Z4871,(R Z7839 u64 64),Z455⟩,⟨Z1410,(R Z5831 u127 127),Z1410,Z1410⟩,⟨(R u45 Z2331 45),(R Z6954 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3546,Z7413,Z3546,Z3546⟩⟩,⟨⟨(R Z775 u80 80),Z5037,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1743,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1743,Z1743⟩,⟨Z2575,(R (R Z7065 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3825,Z7496,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4326 u93 93),Z7633,(R u1 Z89 1)⟩,⟨Z1044,(R Z5411 u127 127),Z1044,Z1044⟩,⟨Z2029,(R (R (R Z6715 u16 16) u70 70) u80 80),Z2029,Z2029⟩,⟨(R u120 Z2889 120),(R Z7265 u31 31),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z310,(R Z4626 u106 106),(R Z7739 u30 30),Z310⟩,⟨(R u120 Z1242 120),(R Z5666 u106 106),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u107 Z2232 107),(R Z6882 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3317,(R (R (R Z7353 u16 16) u30 30) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u107 Z551 107),Z4937,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1456,(R Z6026 u64 64),Z1456,Z1456⟩,⟨(R Z2456 u64 64),(R (R Z6973 u30 30) u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3618,Z7429,Z3618,Z3618⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z5224 u87 87) u93 93),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1833,Z6342,Z1833,Z1833⟩,⟨(R Z2652 u60 60),(R Z7142 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3885,Z7519,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z160,(R Z4388 u87 87),(R Z7656 u30 30),Z160⟩,⟨Z1099,(R Z5467 u106 106),Z1099,Z1099⟩,⟨Z2058,(R (R Z6772 u16 16) u80 80),Z2058,Z2058⟩,⟨(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R Z7295 u16 16) u80 80),(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R (R Z2997 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R Z351 u87 87),Z4746,(R Z7762 u64 64),(R Z351 u87 87)⟩,⟨(R Z1306 u93 93),(R Z5720 u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2251 43),(R (R Z6916 u64 64) u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3380,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z3380,Z3380⟩⟩,⟨⟨Z607,(R Z4967 u87 87),Z607,Z607⟩,⟨(R (R Z1621 u93 93) u127 127),(R Z6088 u70 70),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u113 Z2509 113),(R (R Z6991 u64 64) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3688,Z7449,Z3688,Z3688⟩⟩,⟨⟨Z986,(R Z5271 u106 106),Z986,Z986⟩,⟨Z1870,(R Z6464 u31 31),Z1870,Z1870⟩,⟨(R u113 Z2713 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4060,Z7554,Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4196,Z7584,(R u65 Z24 65)⟩,⟨Z1007,(R Z5330 u87 87),Z1007,Z1007⟩,⟨(R u109 Z1931 109),Z6550,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2807,(R Z7219 u31 31),Z2807,Z2807⟩⟩,⟨⟨Z186,(R Z4514 u93 93),Z7691,Z186⟩,⟨(R Z1145 u70 70),(R (R (R Z5536 u87 87) u93 93) u106 106),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u120 Z2095 120),Z6818,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u124 Z3093 124),(R (R Z7322 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z4821 u87 87),(R Z7810 u31 31),(R (R Z400 u70 70) u80 80)⟩,⟨Z1389,(R (R Z5778 u106 106) u127 127),Z1389,Z1389⟩,⟨(R u109 Z2317 109),(R (R Z6937 u30 30) u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3496,Z7398,Z3496,Z3496⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z5015 u106 106),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1669,(R (R Z6246 u16 16) u80 80),Z1669,Z1669⟩,⟨(R u49 Z2531 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3774,Z7474,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4258 u87 87),(R (R Z7611 u31 31) u64 64),(R u1 Z41 1)⟩,⟨Z1030,Z5377,Z1030,Z1030⟩,⟨(R Z1991 u70 70),Z6658,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u120 Z2877 120),Z7242,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4568 u106 106),Z7720,(R Z244 u70 70)⟩,⟨Z1207,(R (R Z5571 u87 87) u127 127),Z1207,Z1207⟩,⟨(R u43 Z2216 43),(R (R Z6848 u30 30) u31 31),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7339 u16 16) u80 80),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u26 Z475 26),Z4884,Z7846,(R u26 Z475 26)⟩,⟨(R u26 Z1415 26),Z5962,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6959 u70 70),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3572,Z7417,Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5050 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1773,Z6302,Z1773,Z1773⟩,⟨(R u113 Z2602 113),Z7092,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3866,Z7502,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4332,Z7640,(R u65 Z116 65)⟩,⟨Z1064,(R Z5426 u87 87),Z1064,Z1064⟩,⟨Z2041,(R (R Z6730 u64 64) u70 70),Z2041,Z2041⟩,⟨Z2893,(R Z7270 u31 31),Z2893,Z2893⟩⟩,⟨⟨Z321,(R Z4648 u127 127),(R Z7743 u31 31),Z321⟩,⟨(R u120 Z1246 120),Z5675,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u107 Z2236 107),(R (R Z6900 u64 64) u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3325,(R (R Z7357 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u107 Z558 107),Z4942,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1460 u90 90),(R Z6042 u70 70),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6978 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3633,(R Z7433 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z936,(R Z5247 u93 93),Z936,Z936⟩,⟨Z1849,Z6356,Z1849,Z1849⟩,⟨(R u120 Z2660 120),(R Z7166 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3954,(R Z7530 u64 64),Z3954,Z3954⟩⟩⟩,⟨⟨⟨Z165,(R Z4401 u87 87),(R Z7665 u31 31),Z165⟩,⟨Z1107,Z5476,Z1107,Z1107⟩,⟨Z2067,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2067,Z2067⟩,⟨(R u43 Z3016 43),(R (R (R Z7299 u16 16) u31 31) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z356,(R Z4773 u93 93),(R Z7768 u64 64),Z356⟩,⟨(R u26 Z1315 26),(R (R Z5738 u93 93) u106 106),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3395,(R (R (R Z7373 u16 16) u31 31) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z615,(R Z4972 u87 87),Z615,Z615⟩,⟨Z1625,(R (R Z6108 u16 16) u80 80),Z1625,Z1625⟩,⟨(R u113 Z2513 113),(R Z6999 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3721,(R (R Z7453 u30 30) u31 31),Z3721,Z3721⟩⟩,⟨⟨Z991,(R Z5286 u106 106),Z991,Z991⟩,⟨Z1876,Z6486,Z1876,Z1876⟩,⟨(R u113 Z2720 113),Z7190,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨(R Z4067 u87 87),(R Z7560 u64 64),(R Z4067 u87 87),(R Z4067 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4210 u93 93),(R Z7589 u31 31),(R u65 Z28 65)⟩,⟨Z1017,(R (R Z5339 u87 87) u127 127),Z1017,Z1017⟩,⟨Z1953,Z6562,Z1953,Z1953⟩,⟨(R Z2812 u56 56),Z7225,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z190,(R (R Z4530 u93 93) u106 106),(R Z7696 u64 64),Z190⟩,⟨Z1151,(R Z5544 u87 87),Z1151,Z1151⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6824,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u124 Z3097 124),(R (R Z7327 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4848 u127 127),(R (R Z7816 u31 31) u64 64),(R Z404 u80 80)⟩,⟨Z1395,Z5797,Z1395,Z1395⟩,⟨(R u109 Z2322 109),(R Z6942 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3505,(R Z7403 u31 31),Z3505,Z3505⟩⟩,⟨⟨(R Z746 u16 16),(R Z5023 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1678,(R (R (R Z6260 u16 16) u30 30) u80 80),Z1678,Z1678⟩,⟨(R u113 Z2551 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3799,Z7480,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4271 u93 93),(R Z7617 u64 64),(R u1 Z45 1)⟩,⟨Z1035,Z5385,Z1035,Z1035⟩,⟨(R Z1995 u70 70),(R Z6688 u64 64),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2881 120),(R Z7248 u30 30),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4588 u127 127),Z7724,(R Z269 u14 14)⟩,⟨Z1218,(R Z5653 u93 93),Z1218,Z1218⟩,⟨(R u43 Z2223 43),(R Z6860 u31 31),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z7343 u16 16) u80 80),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z512,Z4921,(R Z7851 u64 64),Z512⟩,⟨(R u26 Z1424 26),Z5982,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6963 u31 31) u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3589,Z7421,Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5198,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1781 u106 106),Z6310,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u113 Z2612 113),Z7104,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3875,Z7507,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4352,(R Z7644 u31 31),(R u65 Z126 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5449,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2047,Z6754,Z2047,Z2047⟩,⟨(R u113 Z2928 113),Z7281,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z331,(R Z4674 u106 106),Z7749,Z331⟩,⟨(R u26 Z1255 26),(R Z5701 u127 127),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2240 107),(R Z6905 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3352,(R (R (R Z7361 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z587 u16 16),(R Z4946 u106 106),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1488 u30 30) u31 31),(R Z6056 u70 70),(R (R Z1488 u30 30) u31 31),(R (R Z1488 u30 30) u31 31)⟩,⟨(R Z2486 u80 80),(R (R Z6983 u30 30) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3649,Z7440,Z3649,Z3649⟩⟩,⟨⟨Z959,(R Z5258 u93 93),Z959,Z959⟩,⟨Z1856,Z6384,Z1856,Z1856⟩,⟨(R u124 Z2669 124),(R (R Z7173 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z4004,(R (R Z7538 u30 30) u64 64),Z4004,Z4004⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4420 u87 87) u127 127),(R Z7672 u64 64),Z173⟩,⟨Z1122,(R Z5494 u106 106),Z1122,Z1122⟩,⟨(R u120 Z2081 120),(R Z6784 u30 30),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7305 u16 16) u80 80),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z365,Z4784,(R (R Z7781 u30 30) u64 64),Z365⟩,⟨(R u26 Z1322 26),Z5754,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 Z2300 45),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3433,(R (R Z7377 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u45 Z633 45),Z4992,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R Z6170 u16 16) u80 80),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7011 u31 31) u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3739,(R Z7459 u30 30),Z3739,Z3739⟩⟩,⟨⟨Z995,(R (R Z5302 u106 106) u127 127),Z995,Z995⟩,⟨Z1882,(R Z6504 u31 31),Z1882,Z1882⟩,⟨Z2734,(R Z7194 u31 31),Z2734,Z2734⟩,⟨(R Z4078 u93 93),(R Z7566 u64 64),(R Z4078 u93 93),(R Z4078 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4092,Z7574,(R u1 Z11 1)⟩,⟨Z1000,Z5317,Z1000,Z1000⟩,⟨Z1888,Z6526,Z1888,Z1888⟩,⟨(R u120 Z2772 120),(R Z7201 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z178,Z4484,(R Z7681 u64 64),Z178⟩,⟨Z1130,(R Z5523 u87 87),Z1130,Z1130⟩,⟨(R u120 Z2087 120),(R Z6797 u30 30),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u124 Z3082 124),(R (R (R Z7312 u16 16) u31 31) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4793 u106 106),(R Z7800 u31 31),(R Z377 u16 16)⟩,⟨Z1362,(R Z5762 u106 106),Z1362,Z1362⟩,⟨(R u45 Z2310 45),(R (R (R Z6930 u16 16) u70 70) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3464,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R u109 Z657 109),(R Z5001 u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1655,Z6208,Z1655,Z1655⟩,⟨(R u49 Z2524 49),(R Z7019 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3761,(R Z7464 u31 31),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4224,(R Z7599 u30 30),(R u65 Z34 65)⟩,⟨Z1023,(R Z5363 u93 93),Z1023,Z1023⟩,⟨Z1962,(R Z6624 u31 31),Z1962,Z1962⟩,⟨(R u120 Z2870 120),Z7231,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4550 u93 93) u127 127),(R Z7710 u31 31),(R u1 Z200 1)⟩,⟨Z1160,(R Z5552 u87 87),Z1160,Z1160⟩,⟨Z2176,Z6834,Z2176,Z2176⟩,⟨(R u124 Z3102 124),(R (R Z7332 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4867 u127 127),(R Z7831 u64 64),(R u65 Z440 65)⟩,⟨Z1407,(R Z5822 u127 127),Z1407,Z1407⟩,⟨(R u109 Z2328 109),(R Z6948 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3524,(R Z7410 u64 64),Z3524,Z3524⟩⟩,⟨⟨(R Z772 u80 80),Z5031,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6278 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7058 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3817,(R Z7487 u64 64),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4312 u127 127),(R Z7629 u64 64),(R u65 Z70 65)⟩,⟨Z1040,(R Z5397 u106 106),Z1040,Z1040⟩,⟨Z2020,(R Z6710 u64 64),Z2020,Z2020⟩,⟨(R u120 Z2886 120),(R Z7256 u64 64),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z300,Z4604,(R Z7731 u64 64),Z300⟩,⟨Z1239,Z5663,Z1239,Z1239⟩,⟨(R u107 Z2228 107),Z6876,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7349 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4931 u106 106),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1447,Z5992,Z1447,Z1447⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6970 u64 64) u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3614,(R Z7426 u31 31),Z3614,Z3614⟩⟩,⟨⟨Z921,Z5212,Z921,Z921⟩,⟨(R u107 Z1815 107),Z6334,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7125,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3882,(R Z7513 u30 30),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4378 u87 87) u93 93),(R Z7651 u64 64),Z146⟩,⟨Z1095,Z5464,Z1095,Z1095⟩,⟨Z2053,(R (R Z6769 u16 16) u80 80),Z2053,Z2053⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7292 u64 64),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z348,(R Z4708 u127 127),(R Z7758 u64 64),Z348⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z5716 u93 93) u127 127),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2246 43),(R Z6912 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3373,(R (R (R Z7366 u16 16) u30 30) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z593,Z4956,Z593,Z593⟩,⟨Z1604,(R Z6074 u70 70),Z1604,Z1604⟩,⟨(R u113 Z2506 113),(R Z6988 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3680,(R Z7445 u31 31),Z3680,Z3680⟩⟩,⟨⟨(R Z983 u87 87),Z5268,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1866,Z6436,Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z4053,Z7549,Z4053,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4102,(R Z7579 u30 30),(R u65 Z21 65)⟩,⟨Z1004,Z5322,Z1004,Z1004⟩,⟨(R u109 Z1918 109),(R Z6534 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2787,Z7215,Z2787,Z2787⟩⟩,⟨⟨Z183,Z4494,(R Z7687 u64 64),Z183⟩,⟨Z1139,(R (R Z5531 u87 87) u127 127),Z1139,Z1139⟩,⟨(R u120 Z2092 120),Z6807,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u124 Z3090 124),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z386,(R Z4807 u106 106),(R Z7806 u31 31),Z386⟩,⟨(R Z1385 u31 31),Z5769,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 Z2314 109),(R Z6934 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3489,(R (R Z7393 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z5011 u93 93) u127 127),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1662,(R Z6230 u64 64),Z1662,Z1662⟩,⟨(R u49 Z2528 49),(R (R Z7026 u64 64) u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3765,Z7471,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4252 u127 127),(R Z7607 u31 31),(R u1 Z38 1)⟩,⟨Z1027,Z5374,Z1027,Z1027⟩,⟨Z1980,Z6638,Z1980,Z1980⟩,⟨(R u120 Z2874 120),(R Z7237 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4560,Z7714,(R u65 Z233 65)⟩,⟨Z1201,(R Z5561 u87 87),Z1201,Z1201⟩,⟨(R u43 Z2212 43),(R Z6840 u31 31),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7336 u16 16) u80 80),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z459,(R Z4875 u127 127),(R Z7841 u64 64),Z459⟩,⟨Z1411,(R Z5838 u106 106),Z1411,Z1411⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6956 u70 70),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3547,(R Z7414 u30 30),Z3547,Z3547⟩⟩,⟨⟨Z776,(R Z5041 u127 127),Z776,Z776⟩,⟨Z1754,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3830,Z7499,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4329,Z7636,(R u1 Z91 1)⟩,⟨Z1045,(R (R Z5420 u87 87) u93 93),Z1045,Z1045⟩,⟨Z2032,(R Z6719 u70 70),Z2032,Z2032⟩,⟨(R u120 Z2890 120),(R Z7266 u31 31),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z315,(R Z4628 u106 106),(R (R Z7740 u30 30) u64 64),Z315⟩,⟨(R u120 Z1243 120),Z5667,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u107 Z2233 107),(R Z6883 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3319,(R (R (R Z7354 u16 16) u31 31) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u107 Z554 107),(R Z4938 u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u124 Z1457 124),(R Z6028 u64 64),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2457 u16 16),(R (R Z6974 u31 31) u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3619,Z7430,Z3619,Z3619⟩⟩,⟨⟨Z932,(R Z5225 u87 87),Z932,Z932⟩,⟨Z1837,Z6344,Z1837,Z1837⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7147 u31 31),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3886,(R Z7521 u64 64),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z161,(R Z4392 u87 87),(R Z7657 u30 30),Z161⟩,⟨Z1101,Z5468,Z1101,Z1101⟩,⟨Z2060,(R (R Z6773 u16 16) u80 80),Z2060,Z2060⟩,⟨Z2999,(R (R Z7296 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z352 u87 87),(R Z4750 u127 127),Z7764,(R Z352 u87 87)⟩,⟨(R u26 Z1309 26),(R (R Z5724 u93 93) u127 127),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2273 107),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3388,(R (R (R Z7370 u16 16) u31 31) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4968 u87 87) u93 93),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u127 127),(R Z6094 u70 70),(R (R (R Z1622 u87 87) u93 93) u127 127),(R (R (R Z1622 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2510 113),(R (R Z6993 u31 31) u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3690,Z7450,Z3690,Z3690⟩⟩,⟨⟨(R Z988 u87 87),Z5272,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1873,Z6474,Z1873,Z1873⟩,⟨(R u113 Z2714 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z4062,Z7555,Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4200 u87 87),Z7585,(R u65 Z25 65)⟩,⟨Z1008,(R Z5332 u87 87),Z1008,Z1008⟩,⟨Z1939,Z6552,Z1939,Z1939⟩,⟨(R Z2809 u56 56),Z7220,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z187,(R Z4516 u93 93),Z7692,Z187⟩,⟨(R Z1146 u70 70),(R (R Z5537 u87 87) u93 93),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2097,Z6819,Z2097,Z2097⟩,⟨(R u124 Z3094 124),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4838 u93 93),(R (R Z7811 u31 31) u64 64),(R (R Z401 u70 70) u80 80)⟩,⟨Z1391,(R Z5782 u127 127),Z1391,Z1391⟩,⟨(R u109 Z2319 109),(R (R Z6938 u31 31) u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3498,Z7399,Z3498,Z3498⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z5016,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R Z1672 u80 80),(R (R Z6248 u16 16) u80 80),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2532 49),(R Z7032 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3793,Z7476,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4260 u87 87),Z7613,(R u1 Z42 1)⟩,⟨Z1031,(R Z5381 u127 127),Z1031,Z1031⟩,⟨(R Z1992 u70 70),Z6682,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u120 Z2878 120),Z7244,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z251,Z4570,Z7721,Z251⟩,⟨Z1209,(R (R Z5572 u87 87) u106 106),Z1209,Z1209⟩,⟨(R u43 Z2218 43),(R Z6851 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R Z7340 u16 16) u80 80),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4889 u106 106),(R Z7847 u64 64),(R u78 Z486 78)⟩,⟨(R u26 Z1416 26),Z5964,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 Z2357 109),(R Z6960 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3574,Z7418,Z3574,Z3574⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5193,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1778 u106 106),Z6304,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2603 113),(R Z7094 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3868,(R Z7504 u31 31),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4346 u106 106),Z7641,(R u65 Z117 65)⟩,⟨Z1065,(R (R Z5430 u87 87) u127 127),Z1065,Z1065⟩,⟨Z2043,(R (R Z6732 u16 16) u80 80),Z2043,Z2043⟩,⟨(R u49 Z2902 49),(R (R Z7271 u31 31) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z323,(R Z4652 u106 106),(R Z7744 u31 31),Z323⟩,⟨(R u120 Z1247 120),(R Z5681 u106 106),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u107 Z2237 107),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3327,(R (R Z7358 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z565,Z4943,Z565,Z565⟩,⟨Z1483,(R Z6044 u70 70),Z1483,Z1483⟩,⟨(R Z2483 u80 80),(R Z6980 u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3635,Z7434,Z3635,Z3635⟩⟩,⟨⟨Z941,Z5248,Z941,Z941⟩,⟨Z1850,Z6364,Z1850,Z1850⟩,⟨(R u124 Z2662 124),(R Z7169 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3976,(R Z7534 u30 30),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z166,(R Z4402 u87 87),(R (R Z7666 u31 31) u64 64),Z166⟩,⟨Z1108,Z5483,Z1108,Z1108⟩,⟨(R Z2072 u56 56),Z6779,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u43 Z3018 43),(R (R Z7301 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z357,Z4774,(R (R Z7770 u30 30) u31 31),Z357⟩,⟨(R u26 Z1316 26),(R (R (R Z5742 u93 93) u106 106) u127 127),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2277 107),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3399,(R (R (R Z7374 u16 16) u31 31) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4973 u87 87) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R Z6140 u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u113 Z2515 113),(R (R Z7000 u64 64) u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3722,(R Z7455 u30 30),Z3722,Z3722⟩⟩,⟨⟨Z992,Z5287,Z992,Z992⟩,⟨Z1878,Z6494,Z1878,Z1878⟩,⟨(R u113 Z2725 113),Z7191,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨(R Z4068 u87 87),(R Z7563 u64 64),(R Z4068 u87 87),(R Z4068 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4212 u93 93),Z7592,(R u65 Z29 65)⟩,⟨Z1018,(R Z5352 u93 93),Z1018,Z1018⟩,⟨Z1955,Z6564,Z1955,Z1955⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7226 u64 64),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z191,(R Z4533 u93 93),(R (R Z7697 u30 30) u31 31),Z191⟩,⟨Z1152,(R (R Z5545 u87 87) u106 106),Z1152,Z1152⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6825,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3098 124),(R (R Z7328 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (R Z4853 u93 93) u106 106),(R (R Z7817 u31 31) u64 64),(R (R Z405 u70 70) u80 80)⟩,⟨Z1397,(R Z5802 u106 106),Z1397,Z1397⟩,⟨(R u109 Z2323 109),(R Z6943 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3506,Z7404,Z3506,Z3506⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z5024,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z6262 u16 16) u31 31) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),Z7049,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3800,(R Z7482 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4274,(R Z7622 u64 64),(R u65 Z63 65)⟩,⟨Z1036,(R Z5389 u127 127),Z1036,Z1036⟩,⟨Z1996,Z6694,Z1996,Z1996⟩,⟨(R u120 Z2882 120),(R Z7249 u31 31),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z270,Z4592,Z7725,Z270⟩,⟨Z1222,(R Z5655 u93 93),Z1222,Z1222⟩,⟨(R u43 Z2224 43),(R (R Z6862 u31 31) u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R (R Z7344 u16 16) u30 30) u80 80),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4923 u87 87),(R Z7852 u64 64),(R u43 Z519 43)⟩,⟨(R u26 Z1425 26),Z5984,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6964 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3591,(R Z7422 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5201,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1782 u106 106),Z6312,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2613 113),(R Z7106 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3878,Z7508,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4366 u127 127),Z7647,(R u65 Z127 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5454 u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2048,Z6760,Z2048,Z2048⟩,⟨(R u113 Z2934 113),Z7283,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z335,(R Z4676 u106 106),(R Z7753 u64 64),Z335⟩,⟨(R u26 Z1258 26),(R Z5709 u93 93),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u107 Z2241 107),(R Z6906 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3353,(R (R (R (R Z7362 u16 16) u30 30) u31 31) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z588 u16 16),Z4947,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1489 u30 30) u31 31),(R Z6058 u70 70),(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R u49 Z2490 49),(R (R Z6984 u31 31) u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3652,Z7441,Z3652,Z3652⟩⟩,⟨⟨Z960,(R Z5260 u93 93),Z960,Z960⟩,⟨Z1859,(R Z6397 u64 64),Z1859,Z1859⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R Z7175 u16 16) u80 80),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,⟨(R Z4008 u93 93),(R Z7539 u31 31),(R Z4008 u93 93),(R Z4008 u93 93)⟩⟩⟩,⟨⟨⟨Z174,(R Z4470 u93 93),Z7673,Z174⟩,⟨Z1123,(R (R Z5498 u106 106) u127 127),Z1123,Z1123⟩,⟨Z2082,Z6788,Z2082,Z2082⟩,⟨(R u107 Z3041 107),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z366,(R Z4785 u87 87),(R Z7783 u30 30),Z366⟩,⟨(R u26 Z1323 26),(R Z5755 u106 106),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u45 Z2301 45),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3434,(R (R Z7379 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u45 Z634 45),Z4993,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z6178,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7012 u31 31) u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3756,(R (R Z7460 u30 30) u64 64),Z3756,Z3756⟩⟩,⟨⟨Z996,(R Z5306 u127 127),Z996,Z996⟩,⟨Z1884,Z6506,Z1884,Z1884⟩,⟨(R u62 Z2751 62),Z7195,(R u62 Z2751 62),(R u62 Z2751 62)⟩,⟨(R Z4080 u93 93),Z7567,(R Z4080 u93 93),(R Z4080 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25789 ok25789)
