import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s37005 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 1062977062656868400) (lf 90117)) (node (lf 11476983951) (lf 109960827240520) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465414) (lf 7379562422871689527354) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735787) (lf 12616859660) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13624270987) (lf 139648916504600) (lf 1153055657777070142) (lf 13624270987)) (node (lf 4362543129) (lf 1080966172666970136) (lf 4362543129) (lf 4362543129)) (node (lf 680007) (lf 927853679867445324) (lf 680007) (lf 680007)) (node (lf 8523800679) (lf 130852622024740) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573028832560988168) (lf 1080971125167358006) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819292319) (lf 9371783745845017919518) (lf 12819292319) (lf 12819292319)) (node (lf 1810645) (lf 17181696036) (lf 1810645) (lf 1810645)) (node (lf 9445881521099734106334) (lf 1099008062188847212) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15503515783) (lf 112159850332184) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 1144006672785342504) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 8560036922513145774088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 103365233475622) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3473791) (lf 140750106279986) (lf 1597587)) (node (lf 62126769446957) (lf 139647641436256) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125265038) (lf 9371864826031473524794) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 107764756545548) (lf 1974385) (lf 1974385))) (node (node (lf 113809185431691) (lf 89620801650718) (lf 113809185431691) (lf 113809185431691)) (node (lf 138001528627387) (lf 112156629106712) (lf 138001528627387) (lf 138001528627387)) (node (lf 1827015) (lf 122604673597448) (lf 1827015) (lf 1827015)) (node (lf 17249001657) (lf 107762877497392) (lf 17249001657) (lf 17249001657))) (node (node (lf 12684894363) (lf 900827140743299136) (lf 12684894363) (lf 12684894363)) (node (lf 141300197744825) (lf 918821191845249054) (lf 141300197744825) (lf 141300197744825)) (node (lf 876647) (lf 140751649783858) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 936842186350477348) (lf 3211529) (lf 3211529))) (node (node (lf 57727649128485) (lf 1080950781652107294) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 7600923344060025405484) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241449) (lf 882808890184990728) (lf 15638241449) (lf 15638241449)) (node (lf 3424585) (lf 801734195516145706) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208302727) (lf 107214867136570) (lf 1153029269094957112) (lf 11208302727)) (node (lf 7852204083) (lf 837761893560287256) (lf 7852204083) (lf 7852204083)) (node (lf 132505178595529) (lf 9371846814931498893376) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363565) (lf 87970459975694) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 114908697059465) (lf 107213658783784) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115557187757) (lf 7084306415907579953182) (lf 106115557187757) (lf 106115557187757)) (node (lf 1777865) (lf 14161281060) (lf 1777865) (lf 1777865)) (node (lf 1153056760108089528) (lf 855785095008075832) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 105014166282383) (lf 109962102308936) (lf 105014166282383) (lf 105014166282383)) (node (lf 1663171) (lf 7379472340983537303592) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 140752455336016) (lf 1597603) (lf 1597603)) (node (lf 3440927) (lf 1062947375842476068) (lf 3440927) (lf 3440927))) (node (node (lf 1044936279962468488) (lf 927836090902626348) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99740291179273090748661770) (lf 9371873825534146887724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 10737811468) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 1153035865225297962) (lf 3424599) (lf 3424599)))) (node (node (node (lf 92918464454789) (lf 94568939094040) (lf 1071971073140834384) (lf 92918464454789)) (node (lf 135802102669479) (lf 1080958476085461016) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728707) (lf 7600977402648716738632) (lf 1728707) (lf 1728707)) (node (lf 16443662515) (lf 140750105985038) (lf 16443662515) (lf 16443662515))) (node (node (lf 14228275332) (lf 107213927219244) (lf 14228275332) (lf 14228275332)) (node (lf 106115691405495) (lf 9371720695450234617886) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826971) (lf 14160363556) (lf 1826971) (lf 1826971)) (node (lf 1711434936395595868) (lf 1062953976402378814) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1368227) (lf 116561319559252) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 9371783751342576058408) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 103364831543304) (lf 15906676933) (lf 15906676933)) (node (lf 3326251) (lf 1062953972912341028) (lf 3326251) (lf 3326251))) (node (node (lf 59926672416811) (lf 918836588229263418) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724082885) (lf 864791190456238134) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994218402152652) (lf 107756703219724) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3178857) (lf 127555966140464) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1099008059235991600) (lf 1138821)) (node (lf 16040419471) (lf 954875280852942924) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644899552838074382) (lf 864793389479493690) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058063) (lf 129749620228108) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1206988890263601156) (lf 774708756708950046) (lf 8781695128555888640080) (lf 1206988890263601156)) (node (lf 12953526455) (lf 927847081589604376) (lf 12953526455) (lf 12953526455)) (node (lf 974919) (lf 8855392030659290234956) (lf 974919) (lf 974919)) (node (lf 2089207) (lf 801732003874881574) (lf 2089207) (lf 2089207))) (node (node (lf 2080595979) (lf 878307492936286266) (lf 2080595979) (lf 2080595979)) (node (lf 9371810785588751548574) (lf 7822284265248361283614) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1040479) (lf 140752455024682) (lf 1040479) (lf 1040479)) (node (lf 9408965512754617893054) (lf 91262686642212) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 26940786663461) (lf 131951059927064) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 7600878308063751618604) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 103363220209672) (lf 62129453998121) (lf 62129453998121)) (node (lf 3350935) (lf 6789203551122010554406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 107213658325027) (lf 8781587025672157134898) (lf 4630585349)) (node (lf 1369155863667154988) (lf 819741997224149016) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 53331750412365) (lf 9371873833230728282170) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 130854501072908) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671497359) (lf 1144003926154002462) (lf 10671497359) (lf 10671497359)) (node (lf 138001394393259) (lf 113256140750872) (lf 138001394393259) (lf 138001394393259)) (node (lf 1630359) (lf 1044957718224109576) (lf 1630359) (lf 1630359)) (node (lf 17248985273) (lf 134151156957232) (lf 17248985273) (lf 17248985273))) (node (node (lf 14832607393) (lf 954870336271843392) (lf 14832607393) (lf 14832607393)) (node (lf 141300197728417) (lf 927828391100006430) (lf 141300197728417) (lf 141300197728417)) (node (lf 1990885) (lf 140752455139384) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 97859890708516) (lf 3244301) (lf 3244301))) (node (node (lf 31339370061833) (lf 837761899331797032) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107668971721) (lf 9371810775139363586092) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638012073) (lf 140750105935880) (lf 15638012073) (lf 15638012073)) (node (lf 3375437) (lf 1062942977795948586) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355835527) (lf 112163273441356) (lf 1153049060304551992) (lf 13355835527)) (node (lf 169332575764530) (lf 954855485616750616) (lf 169332575764530) (lf 169332575764530)) (node (lf 114912724066449) (lf 8855355995265201438784) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419347177) (lf 882783596853886990) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 936836693155233928) (lf 837764099630121004) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 105565801365676) (lf 756691605259616286) (lf 105565801365676) (lf 105565801365676)) (node (lf 679963) (lf 14161281072) (lf 679963) (lf 679963)) (node (lf 1007675) (lf 1062950677867495480) (lf 1007675) (lf 1007675))) (node (node (lf 8191210140627843104918) (lf 927853686511222860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 774711501327269928) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258181) (lf 140753864745076) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 936849882931986468) (lf 3178789) (lf 3178789))) (node (node (lf 10994736873683535806474) (lf 1144008873016803372) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15772278987) (lf 1080958476085887020) (lf 15772278987) (lf 15772278987)) (node (lf 7584194637) (lf 127554087092236) (lf 7584194637) (lf 7584194637)) (node (lf 3375457) (lf 1098976173398310960) (lf 3375457) (lf 3375457)))) (node (node (node (lf 756683911430455428) (lf 102265520603160) (lf 1099005865044639848) (lf 756683911430455428)) (node (lf 9076653869361651925142) (lf 900819985864507416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 9371864833728054919240) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 8781695092272004923406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691241495) (lf 1144021519279570988) (lf 3691241495) (lf 3691241495)) (node (lf 12953575607) (lf 7600878300367170224158) (lf 12953575607) (lf 12953575607)) (node (lf 2056395) (lf 116010825220132) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902398014) (lf 936856485370658884) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3020201989) (lf 131954482479200) (lf 3020201989) (lf 3020201989)) (node (lf 8412670172895966150788) (lf 8855301938875533361192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 747672307484622856) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 140750642249764) (lf 3244337) (lf 3244337))) (node (node (lf 26941055082509) (lf 1080966174814896186) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960662733) (lf 7600959378354602573878) (lf 130306960662733) (lf 130306960662733)) (node (lf 1067481769849749676) (lf 130849265975308) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3342697) (lf 17181409328) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 846777896961245234) (lf 1138823)) (node (lf 16040583311) (lf 954876380364570702) (lf 16040583311) (lf 16040583311)) (node (lf 131405666967751) (lf 7600959380553625829434) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 828760191729549324) (lf 16175194319) (lf 16175194319))) (node (node (lf 1207006484530044932) (lf 837759151492251678) (lf 1153052360450097232) (lf 1207006484530044932)) (node (lf 1531963) (lf 1144019866924613656) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 954876377143345230) (lf 1777875) (lf 1777875)) (node (lf 16577880247) (lf 93469226172458) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269899) (lf 954870335869190202) (lf 1269899) (lf 1269899)) (node (lf 1441187619047669808) (lf 7527172388865490616350) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826975) (lf 14966816816) (lf 1826975) (lf 1826975)) (node (lf 17248952513) (lf 936839987327189028) (lf 17248952513) (lf 17248952513))) (node (node (lf 31339370061863) (lf 819742003264143390) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135164195684672269221896) (lf 9371765739143089799212) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282128667113555558440) (lf 1044909887320358920) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473729) (lf 1153022670817132582) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122437) (lf 13087408152) (lf 1153055656971763762) (lf 1122437)) (node (lf 102816619585683) (lf 918821190502694936) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192783) (lf 1080966172667281466) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695729) (lf 140750239547404) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113810124955787) (lf 837761900606865448) (lf 113810124955787) (lf 113810124955787)) (node (lf 102816351084699) (lf 1080980466318344216) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288981) (lf 14160265228) (lf 6510288981) (lf 6510288981)) (node (lf 17248887001) (lf 855781796473192498) (lf 17248887001) (lf 17248887001))) (node (node (lf 34636696870927) (lf 1080971125838446656) (lf 34636696870927) (lf 34636696870927)) (node (lf 1153027620231151776) (lf 8855392005370522796062) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990887) (lf 127557510332520) (lf 1990887) (lf 1990887)) (node (lf 3293455) (lf 114354578391076) (lf 3293455) (lf 3293455))) (node (node (lf 101716168335497) (lf 954855489643642920) (lf 101716168335497) (lf 101716168335497)) (node (lf 7969930299079227113608) (lf 9371846803936382615596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 1153052355618258952) (lf 7449960491) (lf 7449960491)) (node (lf 3457359) (lf 9002812842170206535722) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122313) (lf 13087408224) (lf 1044939579771912254) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 819749693805658136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 941365585509941392) (lf 8855365002464456196160) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445818464107210014928) (lf 7231871352502177021966) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114359947894920) (lf 864785690951942188) (lf 114359947894920) (lf 114359947894920)) (node (lf 69823350956091) (lf 6862963501421172195358) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608356753915930) (lf 14966816928) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816699) (lf 114361827065936) (lf 17114816699) (lf 17114816699))) (node (node (lf 10805829777) (lf 112163273048140) (lf 10805829777) (lf 10805829777)) (node (lf 97926681115943859833552900) (lf 7527091329569755938856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 882780298318807048) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 104466221613092) (lf 3326245) (lf 3326245))) (node (node (lf 129204227498123) (lf 918834389206007862) (lf 129204227498123) (lf 129204227498123)) (node (lf 1679437) (lf 7379535399074901999670) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 17181179916) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3490145) (lf 936849882931986480) (lf 3490145) (lf 3490145)))) (node (node (node (lf 900812294115631236) (lf 109964249595928) (lf 140753461805166) (lf 900812294115631236)) (node (lf 1515577) (lf 1080963973643681816) (lf 1515577) (lf 1515577)) (node (lf 16443449557) (lf 9371873840927309676616) (lf 16443449557) (lf 16443449557)) (node (lf 7852564565) (lf 97867272699940) (lf 7852564565) (lf 7852564565))) (node (node (lf 12282224791) (lf 878307492667850806) (lf 12282224791) (lf 12282224791)) (node (lf 17114341567) (lf 9371765731446508404766) (lf 17114341567) (lf 17114341567)) (node (lf 1810525) (lf 116012436029476) (lf 1810525) (lf 1810525)) (node (lf 141304358985975) (lf 1071971071261786192) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 12282306727) (lf 1144046259834699888) (lf 12282306727) (lf 12282306727)) (node (lf 6912860231) (lf 9371846801737359360040) (lf 6912860231) (lf 6912860231)) (node (lf 16577798375) (lf 855758700152127496) (lf 16577798375) (lf 16577798375)) (node (lf 3391797) (lf 140751447654436) (lf 3391797) (lf 3391797))) (node (node (lf 11068532859376786292772) (lf 927847086018904128) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062963875027697860) (lf 918834385984782390) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856929871) (lf 140748628738060) (lf 62129856929871) (lf 62129856929871)) (node (lf 3162479) (lf 140750239547440) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 855787295239290930) (lf 1204363)) (node (lf 130854635782286) (lf 116557897007188) (lf 130854635782286) (lf 130854635782286)) (node (lf 131405532684431) (lf 9371846811632964010042) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718439) (lf 103366441500684) (lf 17114718439) (lf 17114718439))) (node (node (lf 1216014781350232070) (lf 900827138461597726) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 11585104751532957843482) (lf 109957605818392) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777815) (lf 1080980466318442580) (lf 1777815) (lf 1777815)) (node (lf 17249001717) (lf 140748898172970) (lf 17249001717) (lf 17249001717))) (node (node (lf 12550660251) (lf 1080971125435793466) (lf 12550660251) (lf 12550660251)) (node (lf 175926222979120) (lf 8855337962174994251806) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457348688) (lf 122608164421682) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293443) (lf 801734195516096548) (lf 3293443) (lf 3293443))) (node (node (lf 57728185999399) (lf 918821195066474526) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 8855274919476792344620) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 7010591485112017682440) (lf 15638257865) (lf 15638257865)) (node (lf 3195205) (lf 140750106181670) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 107213927612460) (lf 1062952878501363768) (lf 2617319431)) (node (lf 1089971177395601554) (lf 1080950779503951896) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192777) (lf 7600959383852160712768) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992432) (lf 140753058463756) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13892706439) (lf 900827139132686376) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150620029082) (lf 1144046255204073496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288921) (lf 14161510412) (lf 6510288921) (lf 6510288921)) (node (lf 1153056760913527000) (lf 1062947379332612146) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10551960982613777367054) (lf 918844288233209928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 9372026940224896368670) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 17181409375) (lf 1925315) (lf 1925315)) (node (lf 3473689) (lf 17180262436) (lf 3473689) (lf 3473689))) (node (node (lf 101166412513416) (lf 819749699845537836) (lf 101166412513416) (lf 101166412513416)) (node (lf 8560262142083443753096) (lf 8855355984270085161004) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 103363622584332) (lf 15906726059) (lf 15906726059)) (node (lf 3424597) (lf 1153022671085568042) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740061028098481635332) (lf 89620801110040) (lf 1044942878306795588) (lf 9740061028098481635332)) (node (lf 105015777091751) (lf 918828887084204056) (lf 105015777091751) (lf 105015777091751)) (node (lf 696403) (lf 9371900858127027437632) (lf 696403) (lf 696403)) (node (lf 1153054011731804368) (lf 846777894545326094) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013723795) (lf 927848737165393964) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148511) (lf 7600833264370896437278) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056413) (lf 134155385176180) (lf 2056413) (lf 2056413)) (node (lf 1711434936395595868) (lf 134153036365940) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 105563922088080) (lf 113262784675918) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377215173) (lf 7379535391378320605224) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 846754804398145544) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 129754989428772) (lf 3309863) (lf 3309863))) (node (node (lf 8633913990596238000266) (lf 1080963975791640630) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162573) (lf 9371783759039157452854) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 97859890610188) (lf 132507057823949) (lf 132507057823949)) (node (lf 3228003) (lf 140749836845104) (lf 3228003) (lf 3228003)))) (node (node (node (lf 5033271307) (lf 10939531288) (lf 1153049060707205182) (lf 5033271307)) (node (lf 35737953558569) (lf 918836583665713176) (lf 35737953558569) (lf 35737953558569)) (node (lf 729171) (lf 1080973869248675912) (lf 729171) (lf 729171)) (node (lf 16443547861) (lf 107762877497380) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261038683667218440) (lf 954870335600754742) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 140200551866551) (lf 7600896314765679738910) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241820749) (lf 129757338239012) (lf 6241820749) (lf 6241820749)) (node (lf 141304358953151) (lf 1071984265401319528) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 127005875314855) (lf 100065222246424) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503843527) (lf 954855486422417448) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 140746615455752) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 140753461166116) (lf 3359031) (lf 3359031))) (node (node (lf 129754989961386) (lf 1144019868133081152) (lf 129754989961386) (lf 129754989961386)) (node (lf 1695823) (lf 9371900852629469298742) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 855777391849848844) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408241) (lf 1062963868517138480) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 90119) (lf 3277175) (lf 1071984262045827120) (lf 90119)) (node (lf 16040419495) (lf 1080973871396290632) (lf 16040419495) (lf 16040419495)) (node (lf 100948774286038799349235726) (lf 7527136375461634375738) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192090831) (lf 104457765781516) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11476885643) (lf 139651063988248) (lf 8707800059272789360708) (lf 11476885643)) (node (lf 3825541145) (lf 1144016568389681176) (lf 3825541145) (lf 3825541145)) (node (lf 974931) (lf 8855365009061525962828) (lf 974931) (lf 974931)) (node (lf 8523800631) (lf 134151156957220) (lf 8523800631) (lf 8523800631))) (node (node (lf 1261056277933662216) (lf 1144014371850010678) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 17114325175) (lf 7379562407478526738462) (lf 17114325175) (lf 17114325175)) (node (lf 1810637) (lf 122606686961702) (lf 1810637) (lf 1810637)) (node (lf 9445881521099733975230) (lf 140753327358060) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 127005875298439) (lf 113259361976344) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259987013) (lf 9372026945722454507560) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1153012773199069192) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 936839987327270950) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7674701316454277955634) (lf 7158066364012550996100)) (node (lf 62126769446953) (lf 1144046256412147824) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092016033906830) (lf 7822347331036307374138) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 114361826410508) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87420906365063) (lf 107212987695134) (lf 87420906365063) (lf 87420906365063)) (node (lf 103916399648939) (lf 1080976068271767576) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023647) (lf 122604673695752) (lf 2023647) (lf 2023647)) (node (lf 16577798329) (lf 127554087092272) (lf 16577798329) (lf 16577798329))) (node (node (lf 1548443) (lf 918841539252813888) (lf 1548443) (lf 1548443)) (node (lf 141300197744801) (lf 8855355976573503766558) (lf 141300197744801) (lf 141300197744801)) (node (lf 106994141370981130044981282) (lf 140752455090226) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 1062942977795899428) (lf 3293449) (lf 3293449))) (node (node (lf 31338833158153) (lf 1144001176435408926) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906181) (lf 7822284272944942678060) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145161) (lf 936852085713534984) (lf 16175145161) (lf 16175145161)) (node (lf 3457353) (lf 828755793683021866) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355786375) (lf 105564056191040) (lf 8781587028970692018232) (lf 13355786375)) (node (lf 7852154917) (lf 864783491727163416) (lf 7852154917) (lf 7852154917)) (node (lf 114912858284177) (lf 7600977398250670227520) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107217) (lf 1071944681774759950) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114909770817679) (lf 1080971124227833896) (lf 114909770817679) (lf 114909770817679)) (node (lf 12953559227) (lf 7379454321087469649950) (lf 12953559227) (lf 12953559227)) (node (lf 761931) (lf 14966587428) (lf 761931) (lf 761931)) (node (lf 1153055660596461752) (lf 882806692772347960) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 87421577519247) (lf 109964249792584) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 7527046293573482151976) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 140753059438696) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 140749434142756) (lf 3473695) (lf 3473695))) (node (node (lf 127555698237576) (lf 954857688666898476) (lf 127555698237576) (lf 127555698237576)) (node (lf 13893214411) (lf 954857685445673004) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 97867272699916) (lf 15772246187) (lf 15772246187)) (node (lf 3359067) (lf 1153052357899960362) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110510650499205) (lf 107213926793240) (lf 1098992670905106512) (lf 110510650499205)) (node (lf 105015642841255) (lf 1144008871808172056) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990867) (lf 7822338331533634011208) (lf 1990867) (lf 1990867)) (node (lf 16846348531) (lf 8781505941087655018510) (lf 16846348531) (lf 16846348531))) (node (node (lf 1237015) (lf 1080971124496269356) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 6863008537417445982238) (lf 12953575611) (lf 12953575611)) (node (lf 1728715) (lf 14965669924) (lf 1728715) (lf 1728715)) (node (lf 208914994790492) (lf 1071961175657136190) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1400995) (lf 1080980471888609364) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 7527136365566029725736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 936836692550746120) (lf 16443547845) (lf 16443547845)) (node (lf 3391789) (lf 140750239547428) (lf 3391789) (lf 3391789))) (node (node (lf 24741897609229) (lf 927843787484020794) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 8855301946572114755638) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994218402152620) (lf 114354578292748) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3211625) (lf 129754989428784) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 140753326932016) (lf 1204357)) (node (lf 12819161231) (lf 112159850496076) (lf 12819161231) (lf 12819161231)) (node (lf 114912858300615) (lf 8855301948771138011194) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194343) (lf 130849266073612) (lf 16175194343) (lf 16175194343))) (node (node (lf 1207006482449645572) (lf 878296495940796446) (lf 1153049061915164752) (lf 1207006482449645572)) (node (lf 12416639145) (lf 954868679756480536) (lf 12416639145) (lf 12416639145)) (node (lf 581655) (lf 9371900864724097204300) (lf 581655) (lf 581655)) (node (lf 2023655) (lf 828753601639153702) (lf 2023655) (lf 2023655))) (node (node (lf 3959676955) (lf 900827140340645946) (lf 3959676955) (lf 3959676955)) (node (lf 1581121) (lf 864777996316704798) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 122607492284464) (lf 778271) (lf 778271)) (node (lf 17249067249) (lf 828753594659684388) (lf 17249067249) (lf 17249067249))) (node (node (lf 31338833174565) (lf 139647641436184) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 7822239236948668891180) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 855758700152225800) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375425) (lf 1153019372282200102) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 107214597963811) (lf 1153035865762168882) (lf 2483134469)) (node (lf 1369155863667154984) (lf 837756396002066456) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62127843434573) (lf 954865382027067450) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 134153036005388) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113810124972175) (lf 1144021518340046878) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015911276715) (lf 1080977167783411736) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023575) (lf 140752454746120) (lf 2023575) (lf 2023575)) (node (lf 16443580633) (lf 17181179952) (lf 16443580633) (lf 16443580633))) (node (node (lf 1810621) (lf 105564055797824) (lf 1810621) (lf 1810621)) (node (lf 141300197695649) (lf 8855364983772758523934) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876163) (lf 122608298721342) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 101158828245028) (lf 3293453) (lf 3293453))) (node (node (lf 57728186064937) (lf 864783497096069160) (lf 57728186064937) (lf 57728186064937)) (node (lf 119311039013001) (lf 7527172396562072010796) (lf 119311039013001) (lf 119311039013001)) (node (lf 8855486620552901755048) (lf 8560145008904202862600) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391821) (lf 140748897255466) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208417415) (lf 116559172468820) (lf 1153055657374416952) (lf 11208417415)) (node (lf 1499191) (lf 92365419511832) (lf 1499191) (lf 1499191)) (node (lf 132505178579089) (lf 9371864829330008408128) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 936826793187639310) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114358941237384) (lf 878304193461829676) (lf 114358941237384) (lf 114358941237384)) (node (lf 1564735) (lf 8855193846986918133790) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 14966587440) (lf 1007691) (lf 1007691)) (node (lf 8523833403) (lf 1098979474886524984) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104910) (lf 954875282128011340) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 55531042086981) (lf 8855211866882985787432) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 639585914816921608) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 1044936275599491108) (lf 3195173) (lf 3195173))) (node (node (lf 12550774955) (lf 837769595913191478) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 1144008871808598060) (lf 13893197963) (lf 13893197963)) (node (lf 7584194605) (lf 129753110380556) (lf 7584194605) (lf 7584194605)) (node (lf 3408225) (lf 140749434142768) (lf 3408225) (lf 3408225)))) (node (node (node (lf 900799099506311300) (lf 107214866432024) (lf 140753059151976) (lf 900799099506311300)) (node (lf 9076626847213796245654) (lf 927841584031383576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544200349672429731908) (lf 7822347338732888768584) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2007157) (lf 91270202834980) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 837769597188259894) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 7822239229252087496734) (lf 106115691372703) (lf 106115691372703)) (node (lf 1663131) (lf 122607894986788) (lf 1663131) (lf 1663131)) (node (lf 14093884496544365527102) (lf 140750643003460) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274378863047984037892) (lf 139648916504672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 9371810772940340330536) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 74770012209160) (lf 7047274535) (lf 7047274535)) (node (lf 3309873) (lf 1044949469739221028) (lf 3309873) (lf 3309873))) (node (node (lf 59926672416805) (lf 1144016569598197818) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629957) (lf 900819987475267638) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994217999302828) (lf 134148203511820) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3244397) (lf 936853181466918960) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 7010591508201761865778) (lf 1204359)) (node (lf 104465014505614) (lf 113259362123854) (lf 104465014505614) (lf 104465014505614)) (node (lf 114912858267791) (lf 7822320309438543102010) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485263) (lf 103366038798348) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1171471) (lf 878304192522305566) (lf 1153055658985029712) (lf 1171471)) (node (lf 11584834533905444192282) (lf 918844280247222296) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827033) (lf 8855392031758801862734) (lf 1827033) (lf 1827033)) (node (lf 17114783975) (lf 103365502828586) (lf 17114783975) (lf 17114783975))) (node (node (lf 1532059) (lf 102265520914490) (lf 1532059) (lf 1532059)) (node (lf 175926223028280) (lf 7600959365160463040542) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 127558314950704) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304291786944) (lf 1044926379994693668) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 26940786663433) (lf 837756401773658142) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877768) (lf 7084387488397454164012) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960348811304) (lf 140746615554056) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3506497) (lf 855787294433984550) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 89620802043934) (lf 855787295641944120) (lf 13221568645)) (node (lf 133603213631667) (lf 927828389891653656) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750395977) (lf 1144016568389992506) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 140750642249740) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13892706443) (lf 878304193193394216) (lf 13892706443) (lf 13892706443)) (node (lf 138001260109995) (lf 1144030862041055256) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385289) (lf 14965571596) (lf 5973385289) (lf 5973385289)) (node (lf 17248886969) (lf 882803394237464626) (lf 17248886969) (lf 17248886969))) (node (node (lf 10551960965571011592206) (lf 1144019869408149568) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620231119008) (lf 9371900839435329765406) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892547) (lf 134155385405556) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 127550328537124) (lf 3375385) (lf 3375385))) (node (node (lf 128105521160359) (lf 92368641196072) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560226109437932765320) (lf 7600977387255553949740) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 78067741605900) (lf 16040960235) (lf 16040960235)) (node (lf 3539279) (lf 1153019372550635562) (lf 3539279) (lf 3539279)))) (node (node (node (lf 40133852209159) (lf 131954482741360) (lf 1098982775300456510) (lf 40133852209159)) (node (lf 105015777091763) (lf 837764092583575576) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080978823360118928) (lf 9371873836529263165504) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1153054011731837160) (lf 103363622862862) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1237139) (lf 878307491996762156) (lf 1237139) (lf 1237139)) (node (lf 35738356211743) (lf 7084324430306089467934) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827037) (lf 127557510103144) (lf 1827037) (lf 1827037)) (node (lf 16846315707) (lf 127555966599272) (lf 16846315707) (lf 16846315707))) (node (node (lf 12953329823) (lf 1080976073842098252) (lf 12953329823) (lf 12953329823)) (node (lf 117111747322053) (lf 7600878305864728363048) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 140746615259144) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 107764756545572) (lf 3162407) (lf 3162407))) (node (node (lf 12550758539) (lf 927841588460765238) (lf 12550758539) (lf 12550758539)) (node (lf 44535388921925) (lf 7822257256844736544822) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057873101) (lf 91262015537164) (lf 132507057873101) (lf 132507057873101)) (node (lf 3514795) (lf 1044936275599491120) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 112163272884248) (lf 140753864458356) (lf 1138699)) (node (lf 4362543159) (lf 1144014369366392856) (lf 4362543159) (lf 4362543159)) (node (lf 16443482325) (lf 954873078608461896) (lf 16443482325) (lf 16443482325)) (node (lf 958565) (lf 101165807632420) (lf 958565) (lf 958565))) (node (node (lf 12282159239) (lf 900827140072210486) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117023) (lf 7084387480700872769566) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321749) (lf 127557509644324) (lf 6510321749) (lf 6510321749)) (node (lf 141304358985967) (lf 1098992669026058320) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11342766215) (lf 86871082516504) (lf 11342766215) (lf 11342766215)) (node (lf 13893181639) (lf 7822338313941447966760) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 882780298319003656) (lf 15638257863) (lf 15638257863)) (node (lf 3424565) (lf 140753058463780) (lf 3424565) (lf 3424565))) (node (node (lf 130304812884139) (lf 954868683783176256) (lf 130304812884139) (lf 130304812884139)) (node (lf 1062970472298815690) (lf 8855355989767643299894) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129856897103) (lf 93461709930508) (lf 62129856897103) (lf 62129856897103)) (node (lf 3285391) (lf 936856480001851440) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 936852088532107314) (lf 1335435)) (node (lf 130854635749518) (lf 1080980468466057300) (lf 130854635749518) (lf 130854635749518)) (node (lf 8781650092566125297862) (lf 7600977394952135344186) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 1098979471933243404) (lf 16040911055) (lf 16040911055))) (node (node (lf 1216014782356905994) (lf 918841536971112478) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 11585104749883086422042) (lf 1080973869248479256) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728711) (lf 1144030862041153620) (lf 1728711) (lf 1728711)) (node (lf 16577896681) (lf 97867272699952) (lf 16577896681) (lf 16577896681))) (node (node (lf 12550627475) (lf 1144016570873266234) (lf 12550627475) (lf 12550627475)) (node (lf 106115691421881) (lf 9371846796239801221150) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457315920) (lf 1062972119552196658) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 828755793682972708) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 927828394321231902) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 9371783753541599313964) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257833) (lf 8560117987306438590472) (lf 15638257833) (lf 15638257833)) (node (lf 3227973) (lf 1153025969352065062) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617368583) (lf 100066498052150) (lf 1098981675520393272) (lf 2617368583)) (node (lf 1089973376418857106) (lf 1144001175226662936) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912858317001) (lf 7822320312737077985344) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510795824) (lf 1099008059235991564) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13892837519) (lf 918841537642201128) (lf 13892837519) (lf 13892837519)) (node (lf 9224227824150619963546) (lf 6346436652957855711262) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973286937) (lf 14966816780) (lf 5973286937) (lf 5973286937)) (node (lf 1153056760913526968) (lf 1098976176351641650) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 86441664369572064459407374) (lf 927851485340483656) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 614467) (lf 6715389554328785485864) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 17181696188) (lf 1925283) (lf 1925283)) (node (lf 3522841) (lf 828760191729549348) (lf 3522841) (lf 3522841))) (node (node (lf 127555698237606) (lf 837764098355052588) (lf 127555698237606) (lf 127555698237606)) (node (lf 1663051) (lf 9371864818334892130348) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 1071934784021839884) (lf 16846282987) (lf 16846282987)) (node (lf 3490133) (lf 1062952877561839658) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205152082650513412) (lf 107212987154456) (lf 140750643232836) (lf 9740205152082650513412)) (node (lf 105015777091735) (lf 927836086473162776) (lf 105015777091735) (lf 105015777091735)) (node (lf 942163) (lf 1080969471202164800) (lf 942163) (lf 942163)) (node (lf 1153054011597586640) (lf 1153022669206519822) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12013756563) (lf 954857689941966892) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705591) (lf 7822194193255813709854) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810587) (lf 17181597856) (lf 1810587) (lf 1810587)) (node (lf 208915397509228) (lf 17181409440) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 303139) (lf 1080977173353726030) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 7600896320263237877800) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 8781289765007005958152) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 134153036005412) (lf 3326247) (lf 3326247))) (node (node (lf 1417261) (lf 1144014370574942262) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 7379562420672666271798) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 101158828146700) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260771) (lf 104466221613104) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2885804043) (lf 13087014936) (lf 8781713133058793504830) (lf 2885804043)) (node (lf 35737953558553) (lf 927843783054671896) (lf 35737953558553) (lf 35737953558553)) (node (lf 729159) (lf 1144024264971386952) (lf 729159) (lf 729159)) (node (lf 134706416615636) (lf 114359947362340) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1261056275853262856) (lf 100066497658934) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12819325087) (lf 7822257243650597011486) (lf 12819325087) (lf 12819325087)) (node (lf 761941) (lf 134154579509284) (lf 761941) (lf 761941)) (node (lf 141304358887615) (lf 1099005863165591656) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 127004935774343) (lf 102264245534744) (lf 127004935774343) (lf 127004935774343)) (node (lf 13893165191) (lf 8855392010868080934952) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 747672308155727880) (lf 16040911015) (lf 16040911015)) (node (lf 3408183) (lf 140753863868452) (lf 3408183) (lf 3408183))) (node (node (lf 129754989961386) (lf 918844284810657864) (lf 129754989961386) (lf 129754989961386)) (node (lf 61028331806735) (lf 1080963973644025910) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503584177088541573222) (lf 1062942977795899404) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3457393) (lf 1071971067906097200) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 140753058463792) (lf 77978150488493595035746308)) (node (lf 12819193999) (lf 1144024266179592264) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929465358) (lf 7600923351756606799930) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 107756703318028) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 756694358199435294) (lf 8781587035567761784900) (lf 13624500363)) (node (lf 35737953443865) (lf 900825483422728216) (lf 35737953443865) (lf 35737953443865)) (node (lf 679959) (lf 9371873843126332932172) (lf 679959) (lf 679959)) (node (lf 13798732086116386390070) (lf 17181179940) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1269787) (lf 1144021519950659638) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 7527136360068471586846) (lf 140200551833759) (lf 140200551833759)) (node (lf 794719) (lf 1004403883113906214) (lf 794719) (lf 794719)) (node (lf 9445881521099197104318) (lf 140753461575790) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8486322021408760414342) (lf 116557896908824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 6863008545114027376684) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243913) (lf 1153014972222357512) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506491) (lf 1044926379994775590) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3539327) (lf 1153025970157371442) (lf 872488965)) (node (lf 1369129474381414440) (lf 756691601501437976) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1712209) (lf 927843784262795322) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 127555966140428) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731956871) (lf 1080953531370700830) (lf 9731956871) (lf 9731956871)) (node (lf 103916399648923) (lf 1144026463994478616) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826967) (lf 1004403881100640264) (lf 1826967) (lf 1826967)) (node (lf 17248985321) (lf 129753110380592) (lf 17248985321) (lf 17248985321))) (node (node (lf 1548449) (lf 927848738507571264) (lf 1548449) (lf 1548449)) (node (lf 106115557171361) (lf 9371864810638310735902) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892581) (lf 1062972119954849848) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 1098971775351734308) (lf 3178765) (lf 3178765))) (node (node (lf 57728185999397) (lf 774711504548495400) (lf 57728185999397) (lf 57728185999397)) (node (lf 119310502109321) (lf 864785692898099244) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145129) (lf 1044938476770623496) (lf 16175145129) (lf 16175145129)) (node (lf 3539273) (lf 103365501911082) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10134610055) (lf 107215269789760) (lf 1153035866164822072) (lf 10134610055)) (node (lf 7852204069) (lf 900812289282998296) (lf 7852204069) (lf 7852204069)) (node (lf 132505178595473) (lf 7822338327135587500096) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 140748226936846) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114909770817673) (lf 1144021519011135528) (lf 114909770817673) (lf 114909770817673)) (node (lf 12685107373) (lf 7600815249972386922526) (lf 12685107373) (lf 12685107373)) (node (lf 1007709) (lf 116009618112550) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 936849888300892216) (lf 2056315) (lf 2056315))) (node (node (lf 105014031999119) (lf 1144024267454660680) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412161093) (lf 7600833269868454576168) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 140753462091886) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 103366441500708) (lf 3490079) (lf 3490079))) (node (node (lf 1400875) (lf 94567664451628) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 8855392013067104190508) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 12617777164) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 828760191729549360) (lf 3391835) (lf 3391835)))) (node (node (node (lf 110512261111941) (lf 100066497314840) (lf 140751448539216) (lf 110512261111941)) (node (lf 7010591510958326464662) (lf 837769590141796376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 918844281589432392) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 1153025967741452302) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080579607) (lf 1144008871808172067) (lf 2080579607) (lf 2080579607)) (node (lf 106115691405471) (lf 7084369466302363254814) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056403) (lf 116010422517796) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 1098982773421408318) (lf 2089087) (lf 2089087))) (node (node (lf 1466531) (lf 1144030866671910996) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 7822284270745919422504) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008067021611204) (lf 1044923083607834632) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178801) (lf 936856480001851428) (lf 3178801) (lf 3178801))) (node (node (lf 59926403964965) (lf 954865385248292922) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 9371810780636921724982) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 127550328438796) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3228009) (lf 130854501072944) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 140753461166128) (lf 1335429)) (node (lf 16040583335) (lf 1080976070419546188) (lf 16040583335) (lf 16040583335)) (node (lf 131405666967755) (lf 9371810782835944980538) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 134148203610124) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1207006484530044938) (lf 819744752982736926) (lf 8781713142954398154832) (lf 1207006484530044938)) (node (lf 12953526441) (lf 105559559241752) (lf 12953526441) (lf 12953526441)) (node (lf 974871) (lf 1080976068271931468) (lf 974871) (lf 974871)) (node (lf 2023607) (lf 1098969579281874982) (lf 2023607) (lf 2023607))) (node (node (lf 1302683) (lf 918841538850160698) (lf 1302683) (lf 1302683)) (node (lf 35738356228145) (lf 8855301933377975222302) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827023) (lf 122607894986800) (lf 1827023) (lf 1827023)) (node (lf 17249067201) (lf 103365233393700) (lf 17249067201) (lf 17249067201))) (node (node (lf 22542605918217) (lf 756691608480841758) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 819749696624312364) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040680) (lf 882780298319101960) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408193) (lf 846777896155938854) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 107214866432035) (lf 9003074055346641010738) (lf 4630618117)) (node (lf 1466419) (lf 864777994168942616) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 8855392020763685584954) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856716849) (lf 17181409292) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13892722831) (lf 774711505823563816) (lf 13892722831) (lf 13892722831)) (node (lf 105015911211163) (lf 1144027563506122776) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002143725928598) (lf 14161281036) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443580601) (lf 828760198708920370) (lf 16443580601) (lf 16443580601))) (node (node (lf 120958896832666) (lf 107215269396544) (lf 120958896832666) (lf 120958896832666)) (node (lf 869299194305118368) (lf 9371873817837565493278) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876131) (lf 116011631607876) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 12616859684) (lf 3326221) (lf 3326221))) (node (node (lf 57727649128457) (lf 900812294115098664) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035209) (lf 7600959372857044434988) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 8781587002582412951560) (lf 7449976939) (lf 7449976939)) (node (lf 3490125) (lf 6789203553321033809962) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13356032135) (lf 116561319952468) (lf 882809993186279486) (lf 13356032135)) (node (lf 65425170178103) (lf 1080956277062172696) (lf 65425170178103) (lf 65425170178103)) (node (lf 132505178546321) (lf 7822347334334842257472) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347153) (lf 1071934784022020110) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114359947894926) (lf 864785690750451747) (lf 114359947894926) (lf 114359947894926)) (node (lf 35738356244535) (lf 9371702681051725103134) (lf 35738356244535) (lf 35738356244535)) (node (lf 614427) (lf 122607493185586) (lf 614427) (lf 614427)) (node (lf 17114816755) (lf 140749837697080) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140627843072142) (lf 954875284275494988) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412128261) (lf 9371720700947792756776) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852630117) (lf 74769206706184) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 1062950674377408548) (lf 3227941) (lf 3227941))) (node (node (lf 11611234443) (lf 864791193677463606) (lf 11611234443) (lf 11611234443)) (node (lf 15772246155) (lf 9372026947921477763116) (lf 15772246155) (lf 15772246155)) (node (lf 62129722466349) (lf 130852622024716) (lf 62129722466349) (lf 62129722466349)) (node (lf 3440993) (lf 103366441500720) (lf 3440993) (lf 3440993)))) (node (node (node (lf 900812293645844612) (lf 105564055535640) (lf 1099008064067895404) (lf 900812293645844612)) (node (lf 9076653869361651826838) (lf 954863182198259736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262711230546) (lf 927851480844189768) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7852679253) (lf 93469226123300) (lf 7852679253) (lf 7852679253))) (node (node (lf 12282159251) (lf 878304194132918326) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117047) (lf 819742000042917918) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056347) (lf 14161510436) (lf 2056347) (lf 2056347)) (node (lf 14093884494345342271550) (lf 1044949473497514064) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10847144912192706764834) (lf 139651063988320) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5302198343) (lf 7527172394363048755240) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 828737101985251336) (lf 7449927719) (lf 7449927719)) (node (lf 3326257) (lf 1071971067906097188) (lf 3326257) (lf 3326257))) (node (node (lf 59926672416781) (lf 900825488254632000) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132676) (lf 9371846809433940754486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 17180164108) (lf 1957999) (lf 1957999)) (node (lf 3309933) (lf 1044939574134423600) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 8707691962986127622194) (lf 1335431)) (node (lf 130854635782310) (lf 1080977169931173966) (lf 130854635782310) (lf 130854635782310)) (node (lf 131405666967695) (lf 900822186498523194) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718443) (lf 1098976173398310924) (lf 17114718443) (lf 17114718443))) (node (node (lf 43432789794827) (lf 864780749256523806) (lf 8781713156148537688168) (lf 43432789794827)) (node (lf 11585104751532957909034) (lf 927851479636181016) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1777863) (lf 1080977167783559246) (lf 1777863) (lf 1777863)) (node (lf 17114783927) (lf 936842191719497770) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579283) (lf 107214866743354) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028272) (lf 7822320294045380313118) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 17181696048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 140748628738084) (lf 3187075) (lf 3187075))) (node (node (lf 57727649128487) (lf 864777999537930270) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147973) (lf 7822257251347178405932) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960214593576) (lf 846774595607740424) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3522881) (lf 936852087726800934) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1613957) (lf 107212988088350) (lf 936852088934760504) (lf 1613957)) (node (lf 837769598262853778) (lf 954849988058529816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843418185) (lf 9372026955618059157562) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 1071971067906097164) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671480967) (lf 864783498371137576) (lf 10671480967) (lf 10671480967)) (node (lf 7010609527555859234970) (lf 131948912312344) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385241) (lf 122607894986764) (lf 5973385241) (lf 5973385241)) (node (lf 17248755897) (lf 936846589766008882) (lf 17248755897) (lf 17248755897))) (node (node (lf 10551960982613777399830) (lf 1144021520621748288) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1153027620096901280) (lf 1080950779504492574) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1892515) (lf 17181409363) (lf 1892515) (lf 1892515)) (node (lf 3408153) (lf 129749620228132) (lf 3408153) (lf 3408153))) (node (node (lf 128104447402121) (lf 1080956279210246184) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 7822338316140471222316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 747675606019325964) (lf 16846266603) (lf 16846266603)) (node (lf 3375445) (lf 846777896424374314) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40133852209157) (lf 139648916652158) (lf 140750240579646) (lf 40133852209157)) (node (lf 101717107957927) (lf 864785690750451736) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080978823360086160) (lf 954868680561950784) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1085498367919587536) (lf 1062927584633159694) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1269907) (lf 900827139401121836) (lf 1269907) (lf 1269907)) (node (lf 69823350956087) (lf 7379472335485979164702) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810643) (lf 127558315409512) (lf 1810643) (lf 1810643)) (node (lf 16846250171) (lf 129754989854828) (lf 16846250171) (lf 16846250171))) (node (node (lf 106113677910161) (lf 1144026468625399884) (lf 106113677910161) (lf 106113677910161)) (node (lf 125907840344261) (lf 819747497601056808) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 639585916293333000) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 114361826410532) (lf 3211559) (lf 3211559))) (node (node (lf 15772115115) (lf 954863186225037366) (lf 15772115115) (lf 15772115115)) (node (lf 42336231399437) (lf 837769592691966006) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873069) (lf 93461307228172) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539297) (lf 1062950674377408560) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1006739467) (lf 113262784528408) (lf 1153029269497610302) (lf 1006739467)) (node (lf 3825655849) (lf 864793387331960856) (lf 3825655849) (lf 3825655849)) (node (lf 16443416773) (lf 8855392028460266979400) (lf 16443416773) (lf 16443416773)) (node (lf 958549) (lf 12617777188) (lf 958549) (lf 958549))) (node (node (lf 819742003734659206) (lf 918841538581725238) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819325111) (lf 7379535385880762466334) (lf 12819325111) (lf 12819325111)) (node (lf 6510321741) (lf 127558314950692) (lf 6510321741) (lf 6510321741)) (node (lf 141304358985919) (lf 140751448309840) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 15503532199) (lf 92368640737304) (lf 15503532199) (lf 15503532199)) (node (lf 15503794375) (lf 9371864816135868874792) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 1044909887320260616) (lf 15638257831) (lf 15638257831)) (node (lf 3506485) (lf 1099008059235991588) (lf 3506485) (lf 3506485))) (node (node (lf 12617883818) (lf 105562780729408) (lf 12617883818) (lf 12617883818)) (node (lf 1062970472097464516) (lf 954863183003811894) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574799) (lf 828755793682972684) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342703) (lf 1044942872669356080) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 1044938479589195826) (lf 1597579)) (node (lf 35737416605737) (lf 1144030863249358932) (lf 35737416605737) (lf 35737416605737)) (node (lf 8191291231262545068174) (lf 7822338323837052616762) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 140749836845068) (lf 17114718415) (lf 17114718415))) (node (node (lf 87420906365067) (lf 927848736225869854) (lf 87420906365067) (lf 87420906365067)) (node (lf 105016045559987) (lf 1144024264971190296) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023635) (lf 9372026969911710318676) (lf 2023635) (lf 2023635)) (node (lf 16577896633) (lf 101165807632432) (lf 16577896633) (lf 16577896633))) (node (node (lf 12550627467) (lf 1144021520219095098) (lf 12550627467) (lf 12550627467)) (node (lf 141300197744829) (lf 7600977379558972555294) (lf 141300197744829) (lf 141300197744829)) (node (lf 843877) (lf 1098994319501459506) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 103365501861924) (lf 3547567) (lf 3547567))) (node (node (lf 31339370061861) (lf 954849992085504030) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595147913) (lf 7379562415175108132908) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145189) (lf 1153022668803866632) (lf 16175145189) (lf 16175145189)) (node (lf 3293509) (lf 8560226090190170095654) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 107214598701110) (lf 140750106329144) (lf 9597689991)) (node (lf 8929061901273685835922) (lf 774711497837576216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595533) (lf 900825485033406528) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312604388730732592) (lf 140753326931980) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7600770206283894702214) (lf 954870334661230632) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9224218816401005428890) (lf 6715371534432717832222) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368585) (lf 17181696012) (lf 14564368585) (lf 14564368585)) (node (lf 1153056760913395896) (lf 140749435043890) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 88521357582479) (lf 927851487487967304) (lf 88521357582479) (lf 88521357582479)) (node (lf 1614019) (lf 6862963506918730334248) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 140752455188542) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 103366038798372) (lf 3359007) (lf 3359007))) (node (node (lf 127554691580040) (lf 864785696119324716) (lf 127554691580040) (lf 127554691580040)) (node (lf 5302231115) (lf 7822347323339725979692) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 10737713164) (lf 16040943819) (lf 16040943819)) (node (lf 3539285) (lf 140750106214442) (lf 3539285) (lf 3539285)))) (node (node (node (lf 92918464454791) (lf 92369915805720) (lf 1044949475376562256) (lf 92918464454791)) (node (lf 135802505339063) (lf 954857684640038936) (lf 135802505339063) (lf 135802505339063)) (node (lf 679955) (lf 1144019866924875840) (lf 679955) (lf 679955)) (node (lf 7986913395) (lf 936852086116188174) (lf 7986913395) (lf 7986913395))) (node (node (lf 1745043) (lf 954870334929666092) (lf 1745043) (lf 1745043)) (node (lf 69823216705567) (lf 774706003769131038) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827019) (lf 17181696160) (lf 1827019) (lf 1827019)) (node (lf 208915397509212) (lf 936853186835775550) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 319523) (lf 1144027565989544014) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 7822257249148155150376) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 87970057322504) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 17181409316) (lf 3162411) (lf 3162411))) (node (node (lf 26941055131685) (lf 864793392700719162) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 7600923349557583544374) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 12616761356) (lf 132507057627309) (lf 132507057627309)) (node (lf 3309923) (lf 107764756545584) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10403045515) (lf 131952334995480) (lf 1153051259730493502) (lf 10403045515)) (node (lf 31339772715033) (lf 954865381221548056) (lf 31339772715033) (lf 31339772715033)) (node (lf 974937) (lf 9372026963314640552008) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 127554087092260) (lf 2023543) (lf 2023543))) (node (node (lf 1261056277933662230) (lf 107214598307894) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 17114325179) (lf 837756398552432670) (lf 17114325179) (lf 17114325179)) (node (lf 761933) (lf 134155384815652) (lf 761933) (lf 761933)) (node (lf 140204578824383) (lf 140753058922600) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12282290311) (lf 105562780467224) (lf 12282290311) (lf 12282290311)) (node (lf 15503777927) (lf 9371900844932887904296) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 6789149491433807593480) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 1153014974235623462) (lf 3424567) (lf 3424567))) (node (node (lf 15839232173) (lf 927851484065415240) (lf 15839232173) (lf 15839232173)) (node (lf 61028197556239) (lf 1144014369366736950) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503584177088541573198) (lf 140748897206284) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3482023) (lf 1098992666072973360) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 1071986461069115440) (lf 1106053)) (node (lf 16040583339) (lf 927853683088670796) (lf 16040583339) (lf 16040583339)) (node (lf 100949364644900102929432590) (lf 7822284280641524072506) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 114354578391052) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 909820593553129611) (lf 878294296917508126) (lf 8707908152260916215888) (lf 909820593553129611)) (node (lf 106115288719529) (lf 918839882200645656) (lf 106115288719529) (lf 106115288719529)) (node (lf 778263) (lf 954875277631717452) (lf 778263) (lf 778263)) (node (lf 2023667) (lf 91270202916902) (lf 2023667) (lf 2023667))) (node (node (lf 2080595987) (lf 864793393975787578) (lf 2080595987) (lf 2080595987)) (node (lf 17114325151) (lf 7600923336363444011038) (lf 17114325151) (lf 17114325151)) (node (lf 778319) (lf 1044957720237375526) (lf 778319) (lf 778319)) (node (lf 9445881518900173848766) (lf 140753864228980) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1384489) (lf 9664462872) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 7084369473998944649260) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454227529) (lf 828737101985349640) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522875) (lf 140748628820006) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 107212987195422) (lf 8707800049377184710706) (lf 2483101701)) (node (lf 1369155862660481064) (lf 774706000279355416) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 44535523156041) (lf 8855364999165921312826) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946225) (lf 129754989428748) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113809185431687) (lf 1080971123556745246) (lf 113809185431687) (lf 113809185431687)) (node (lf 103916399583387) (lf 954876376337989656) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023623) (lf 116011094310920) (lf 2023623) (lf 2023623)) (node (lf 17248985305) (lf 130852622024752) (lf 17248985305) (lf 17248985305))) (node (node (lf 1810593) (lf 954868685058244672) (lf 1810593) (lf 1810593)) (node (lf 141300197728441) (lf 7822347315643144585246) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925349) (lf 1098994319904112696) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 140748897206308) (lf 3195149) (lf 3195149))) (node (node (lf 57727112224777) (lf 819747500822282280) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 8855301941074556616748) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 1098981672299167752) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244363) (lf 855777391849898026) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208351879) (lf 109964250185800) (lf 8707908139066776682552) (lf 11208351879)) (node (lf 169328549183524) (lf 927833887449874456) (lf 169328549183524) (lf 169328549183524)) (node (lf 132505178579145) (lf 918839883542921280) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363537) (lf 747675606019506190) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 87970662170760) (lf 819749701120606252) (lf 87970662170760) (lf 87970662170760)) (node (lf 12953559213) (lf 7822176178857304195102) (lf 12953559213) (lf 12953559213)) (node (lf 761883) (lf 122606687879206) (lf 761883) (lf 761883)) (node (lf 1040507) (lf 1044936279357980728) (lf 1040507) (lf 1040507))) (node (node (lf 8191075032088930599054) (lf 1144024269602144328) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 55530505183301) (lf 7822194198753371848744) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315726437) (lf 140753864646772) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 855785088431357988) (lf 3522847) (lf 3522847))) (node (node (lf 10994520700901422022666) (lf 1080958478233501740) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13758980235) (lf 9371900847131911159852) (lf 13758980235) (lf 13758980235)) (node (lf 7584194667) (lf 114359947362316) (lf 7584194667) (lf 7584194667)) (node (lf 3318163) (lf 1062947375842476080) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261177481) (lf 107214597963800) (lf 1071984267280367720) (lf 110512261177481)) (node (lf 9076653869361651925158) (lf 864791188308672536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 8855355999663247949896) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 8781532962685419290638) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 1144008874291871788) (lf 3691192343) (lf 3691192343)) (node (lf 140200686117051) (lf 7379517371482252951582) (lf 140200686117051) (lf 140200686117051)) (node (lf 1728667) (lf 122607492284452) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529118) (lf 140750240350270) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3020234789) (lf 131952334995552) (lf 3020234789) (lf 3020234789)) (node (lf 8412670170696942895236) (lf 864783493874843688) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 140748226887688) (lf 7449944167) (lf 7449944167)) (node (lf 3211569) (lf 1071964470836232228) (lf 3211569) (lf 3211569))) (node (node (lf 59926403964941) (lf 102264245846074) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 7527172402059630149686) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218401956012) (lf 129749620129804) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3309929) (lf 134153036005424) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 140753863868464) (lf 1597573)) (node (lf 16040386703) (lf 1144026465202847820) (lf 16040386703) (lf 16040386703)) (node (lf 114912858300559) (lf 7527172404258653405242) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734831) (lf 17180262412) (lf 17114734831) (lf 17114734831))) (node (node (lf 9887797121270128132100) (lf 878301993499017246) (lf 1153051260938453072) (lf 9887797121270128132100)) (node (lf 105565532897448) (lf 1080969471201902616) (lf 105565532897448) (lf 105565532897448)) (node (lf 103367511432038938879508502) (lf 1144026463994642508) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783987) (lf 140748629737510) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269907) (lf 927848738104918074) (lf 1269907) (lf 1269907)) (node (lf 1441187619047669808) (lf 9371810767442782191646) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2089183) (lf 14161510448) (lf 2089183) (lf 2089183)) (node (lf 141304358904001) (lf 882796790993436708) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 57727112241189) (lf 774706006990356510) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 8855256905078282829868) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807456308923179341512744) (lf 936823494652854280) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440961) (lf 8560118003799113007142) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 10939924504) (lf 1153051258925187122) (lf 4630814725)) (node (lf 3959873587) (lf 900806791724777496) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434569) (lf 9371900854828492554298) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 1062953972912341004) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671480971) (lf 878296496611885096) (lf 10671480971) (lf 10671480971)) (node (lf 138001528610987) (lf 116554675683352) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777753) (lf 14966587404) (lf 1777753) (lf 1777753)) (node (lf 16443449529) (lf 103366039699506) (lf 16443449529) (lf 16443449529))) (node (node (lf 1302559) (lf 1080969474624847936) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 954849988864278558) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 122609506680912) (lf 1925351) (lf 1925351)) (node (lf 3162383) (lf 104457765781540) (lf 3162383) (lf 3162383))) (node (node (lf 57728185999369) (lf 918826692624613416) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769540) (lf 900814489917128748) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 1153049057083326472) (lf 7315742763) (lf 7315742763)) (node (lf 3359055) (lf 8707664936990316838954) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7305658333200028598407) (lf 10939924576) (lf 936853188714823742) (lf 7305658333200028598407)) (node (lf 34638307680295) (lf 1144006672784883736) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080978823360118984) (lf 927847082797678656) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419314385) (lf 846767998940528654) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 936836693155233928) (lf 864785697394393132) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35738356244511) (lf 6715389548831227346974) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 122607895838776) (lf 1007643) (lf 1007643)) (node (lf 17114816747) (lf 104466222415934) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140077751713934) (lf 112161125564492) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 7084369471799921393704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 74770012012552) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 140749836845092) (lf 3309861) (lf 3309861))) (node (node (lf 15772000427) (lf 900819990696493110) (lf 15772000427) (lf 15772000427)) (node (lf 8634004080183119200394) (lf 7084387493895012302902) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315497005) (lf 134151156957196) (lf 7315497005) (lf 7315497005)) (node (lf 3473761) (lf 882806686598234160) (lf 3473761) (lf 3473761)))) (node (node (node (lf 900812294115631238) (lf 107215269134360) (lf 140753327587436) (lf 900812294115631238)) (node (lf 9076653868811560468630) (lf 100062001020952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368581) (lf 8855365006862502707272) (lf 14564368581) (lf 14564368581)) (node (lf 958579) (lf 10737811492) (lf 958579) (lf 958579))) (node (node (lf 10671546503) (lf 864791194952532022) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 8855256897381701435422) (lf 12953575583) (lf 12953575583)) (node (lf 9224371956932425629850) (lf 14966816804) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457101795695841518534718) (lf 1062963872007028816) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10847144904496058220550) (lf 1144046257687216240) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6912811079) (lf 900812290893873192) (lf 6912811079) (lf 6912811079)) (node (lf 16040927463) (lf 103363220111368) (lf 16040927463) (lf 16040927463)) (node (lf 3375413) (lf 1098992666072973348) (lf 3375413) (lf 3375413))) (node (node (lf 59926403915789) (lf 918839886764146752) (lf 59926403915789) (lf 59926403915789)) (node (lf 990906280989769924) (lf 7822338321638029361206) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826572574827) (lf 103365233393676) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342701) (lf 1062953972912341040) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1153022671622438962) (lf 1597575)) (node (lf 130853293572238) (lf 1144027564714475598) (lf 130853293572238) (lf 130853293572238)) (node (lf 131405532717199) (lf 8855337977568157040698) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 140749434142732) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 43432789794823) (lf 878307491057238046) (lf 1153052362060709992) (lf 43432789794823)) (node (lf 11585104751532957909018) (lf 954873077803057176) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023641) (lf 1144027563506270286) (lf 2023641) (lf 2023641)) (node (lf 16577781943) (lf 1062942981286101034) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579275) (lf 1080966176089964602) (lf 10671579275) (lf 10671579275)) (node (lf 1441187619047669808) (lf 900806793335734302) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348696) (lf 950360688390766642) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3252619) (lf 93461709930532) (lf 3252619) (lf 3252619))) (node (node (lf 31338833174537) (lf 900806796556959774) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 837764095133827116) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145191) (lf 846777894142672904) (lf 16175145191) (lf 16175145191)) (node (lf 3547567) (lf 1044938478783889446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 107213659177000) (lf 1044938479991849016) (lf 1006706695)) (node (lf 1089973376620322978) (lf 86867861291032) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62128917192781) (lf 7527172407557188288576) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 140751447654412) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113810124955783) (lf 878307491728326696) (lf 113810124955783) (lf 113810124955783)) (node (lf 9224227824150620029098) (lf 139646433230872) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288969) (lf 12617146380) (lf 6510288969) (lf 6510288969)) (node (lf 15638143161) (lf 1044932980823097394) (lf 15638143161) (lf 15638143161))) (node (node (lf 10551960982613777399822) (lf 918844286085726280) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1597507) (lf 1144001175227203614) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 17181597884) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 134148203610148) (lf 3424537) (lf 3424537))) (node (node (lf 128105521160329) (lf 1144006673993547816) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 918828888426643500) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 78068546912268) (lf 15906726091) (lf 15906726091)) (node (lf 3391829) (lf 9002839863767970807850) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40134926082057) (lf 139651064135806) (lf 936856487249707076) (lf 40134926082057)) (node (lf 101717107957911) (lf 900814488306286616) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080978823225868432) (lf 8855392024062220468288) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1153054011731837136) (lf 140747018207246) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1466515) (lf 918841537910636588) (lf 1466515) (lf 1466515)) (node (lf 69823350956063) (lf 7527046288075924013086) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810635) (lf 129757338665068) (lf 1810635) (lf 1810635)) (node (lf 1144052310303654074) (lf 130854501482606) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 12953329809) (lf 954876383787122766) (lf 12953329809) (lf 12953329809)) (node (lf 112713432342661) (lf 7084387486198430908456) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 6124958618387998687240) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 127555966140452) (lf 3227943) (lf 3227943))) (node (node (lf 15771984011) (lf 100065222590518) (lf 15771984011) (lf 15771984011)) (node (lf 44535388872717) (lf 8855274924974350483510) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 3221520396) (lf 130307900154029) (lf 130307900154029)) (node (lf 3195235) (lf 1098979471933243440) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2885787659) (lf 116561319460888) (lf 1153035866567475262) (lf 2885787659)) (node (lf 3825655833) (lf 900822184887795736) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406084) (lf 9371900862525073948744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662549) (lf 104464342564900) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759301641) (lf 927848737836482614) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015911309471) (lf 7527109338470707314718) (lf 105015911309471) (lf 105015911309471)) (node (lf 794717) (lf 129756532932644) (lf 794717) (lf 794717)) (node (lf 141304358953199) (lf 1062977066146562152) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100616656707719) (lf 94567664025624) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512007) (lf 7822347321140702724136) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 1071931485487136776) (lf 16577847527) (lf 16577847527)) (node (lf 3522869) (lf 140753326932004) (lf 3522869) (lf 3522869))) (node (node (lf 15839109290) (lf 1080969473349779520) (lf 15839109290) (lf 15839109290)) (node (lf 1062970472298815684) (lf 8855392018564662329398) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 69826438324303) (lf 103365501861900) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375473) (lf 1044949469739221040) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1098981675117740082) (lf 1335443)) (node (lf 62125695672361) (lf 131951059927136) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092566125297806) (lf 918836585008037946) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762366017742) (lf 104466221613068) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9731956875) (lf 954870333990141982) (lf 9731956875) (lf 9731956875)) (node (lf 105016045559979) (lf 954875276826345496) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728663) (lf 1144046255204073568) (lf 1728663) (lf 1728663)) (node (lf 17249001705) (lf 12617777200) (lf 17249001705) (lf 17249001705))) (node (node (lf 1319067) (lf 900825489529700416) (lf 1319067) (lf 1319067)) (node (lf 106115691389089) (lf 7822338308443889827870) (lf 106115691389089) (lf 106115691389089)) (node (lf 876645) (lf 1099000916571226162) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 855777391849848868) (lf 3178761) (lf 3178761))) (node (node (lf 26940786647049) (lf 86871083057182) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 7527136367765052981292) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 855787292420718600) (lf 15638241481) (lf 15638241481)) (node (lf 3342661) (lf 1153035864956862502) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 102265521307706) (lf 1153025970560024632) (lf 10134560903)) (node (lf 3825623077) (lf 819747494782369816) (lf 3825623077) (lf 3825623077)) (node (lf 114912858316945) (lf 8855337980866691924032) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192107241) (lf 140753461166092) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520417992841) (lf 92369916264488) (lf 88520417992841) (lf 88520417992841)) (node (lf 9224227823600260169882) (lf 6862945487022662680606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777877) (lf 10738098212) (lf 1777877) (lf 1777877)) (node (lf 1108019664322756792) (lf 103366442352696) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 105014166282391) (lf 954873085252239432) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630403) (lf 7084324435803647606824) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 140752455237700) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 936846584397053988) (lf 3408159) (lf 3408159))) (node (node (lf 1044936279962468488) (lf 918828891647868972) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7181295691) (lf 927836087681400876) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 93469226123276) (lf 16040943787) (lf 16040943787)) (node (lf 3359063) (lf 1153029268155433002) (lf 3359063) (lf 3359063)))) (node (node (node (lf 110510650499207) (lf 107213658325016) (lf 1062963873886077008) (lf 110510650499207)) (node (lf 101717107859607) (lf 94564442800152) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745107) (lf 9372026958916594040896) (lf 1745107) (lf 1745107)) (node (lf 16846332147) (lf 1044938477173276686) (lf 16846332147) (lf 16846332147))) (node (node (lf 1745029) (lf 94568939520044) (lf 1745029) (lf 1745029)) (node (lf 69823216672799) (lf 8855211861385427648542) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056415) (lf 122606686879780) (lf 2056415) (lf 2056415)) (node (lf 208915397443676) (lf 1044939577892864062) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 352291) (lf 1144027568137027662) (lf 352291) (lf 352291)) (node (lf 125907840311429) (lf 837761896110571560) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443613413) (lf 87970057420808) (lf 16443613413) (lf 16443613413)) (node (lf 3195179) (lf 1044939574134423588) (lf 3195179) (lf 3195179))) (node (node (lf 26941055131661) (lf 900822189719748666) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947084) (lf 7822284278442500816950) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 104457765683212) (lf 130307497500845) (lf 130307497500845)) (node (lf 3342691) (lf 114361826410544) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11476787339) (lf 131954482479128) (lf 1153052359242137662) (lf 11476787339)) (node (lf 4362543145) (lf 102261024309272) (lf 4362543145) (lf 4362543145)) (node (lf 729111) (lf 7822347340931912024140) (lf 729111) (lf 729111)) (node (lf 8523800691) (lf 129753110380580) (lf 8523800691) (lf 8523800691))) (node (node (lf 10330573028832560988168) (lf 1080963977066709046) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140200551866527) (lf 8855274911780210950174) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832804045) (lf 17181597732) (lf 14832804045) (lf 14832804045)) (node (lf 140204310388927) (lf 1071986464424575084) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15503646887) (lf 109960827043864) (lf 15503646887) (lf 15503646887)) (node (lf 8486430125394151096454) (lf 1080956277062631464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 846767998537875464) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 828753594659766310) (lf 3506487) (lf 3506487))) (node (node (lf 12819194023) (lf 954873081829687368) (lf 12819194023) (lf 12819194023)) (node (lf 61028197523471) (lf 9372026953419035902006) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503584177088541540430) (lf 101158828245004) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 3506545) (lf 140751447654448) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p37005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f448cdc7d30f2546660bf90cea32f13042d186c0a32b1f248c9c81b1031461e5a49187168e19ac8c751918a121a0c16a86e8a31f13cc8b251878a02044c8c3518d86621aa41965187a30e45740965187a2ce461a8c5c5090d060b7c374518983aa150a8c3cb4909ee19e433b84bf08be14248ae866b115a22bc59f913f22f245f44068b3b1576203c346851105ee03c43e584ad0a2e12dc5a08375219e150c27785c30575461617b80f1215545fe0bf826ea2bb45745a4517b898e1b728b1c5a30cb1457651e84b922ba04848b18b470a0213dc28286770cd622b445785170f961f4440787d3101a1e4c36e86c50d8e1b245a68b3d0a1e1a241618b3f05020c4c165917aa2bb19ac8ae8511094a143c2518abb16922d3427b86c722fa1b7459f880b10361e041618b3d02160b748b88297167608b414482e904d145d625c8516a2bb457455d9175167e45fc59d91491691460e37491819032206c3c58312a2ff458c5a391750592044c8ae8abb0a0219dc33588ad115e1a348bf8b4d0da20be48bdd17b0e1145fe59f8b4922fb0b5c285917789ee44fc8af880d08fa203c3e58516a2eb457455d850b22c62d1c280866b115a22bc1618b3d16921b2408584f722e22cec8ba8b4d05ba1b74406880b101e206c39f87cb103a1f0c37586e90bda123423e84830276144c268809307f610941dd841f168945d6144868d0cee12fc38682ed0d821c0c383856f09da452a8b8c10b0d92142c074822f05b20a5c3c1880f0e7e04d28aed163168e140433b866b115a04348ba84ab01d603c451e8239167609dc8bb9171167e0b0c59e8b49045e45748be8b4d05b640941939012a2fb19dc45688af0e1a1c1c8bdc619229545c6086830b22e20b240a59179169a1b443848209057d45e634182d522bd45de27b8b48a2eb19ac850915d169145ce17d82c8a2bb0b2c28284f722e22cfc16182eb05e62cf459d8b4d0d921a0c8ae517185960c2c16482ff05ee2d3459d868322bd45be86186dca2db203c406516b850203f28b0c4b508b213cc8b051698a160b3c0858134a2cf055c4d2516389f6116433591631691454e8a98b48a29f11648a747b9900a1ee28b2c45922c712c48b0c46d218e428a8afc5090d8e457689f86e922b72034407881c8f6f11b407e87b7101e1cd28acc135091a1ba28abc2fd0e050b9e36886890a1e1c341738702a187430c40651558d12143c2cb85430d9e180438051538d924546258845909ee453e36e88150fa61eec236514d887e2d0a8a5c45f0cf2432c2a1514989ee19ac8a3c2d3228e09cc18951478a161e2c3c6881b101e1cf440690a5099e1b728a2c7d30e89450e18991418e7a206c3c5513f8d8e1b7289ec3cd09dd44ee25f86bc82d700bc0b5475380b61d4c403871e8afb15fc2be84aca2731b4489bc6950e0501360b0857f009944d62af85e88107020c277511fa23e368a899c5370bc51fbe0b287eea2630114256512f80f60722896c68d225713042d486bea2530384893c50102591cae3e3872b011144963ae8748a247059433082388f3b1f1c3ce51218eae1d2288fc1251ac5447603b8088a2370ddc011511980ee023a84dc1652135440e0b29102a22f01d404451158c421782889c4bd0959433631f85aa809b01340c24801806a4332361c661046d1aee35d84970d851f9640087e4a22316cc2f1411b823a046c011510f8c82178a393c8090e4d44362b3862b0b190fae1f583e509dd1cee080871d8e3a1cea885c4e907e5442602484ac86d30cf41b45107809a12b2882c72710121d9a881c0d704691fbe06b90ec8e371c6c3f74757900e1d4a38ac7150ea51c5e38b87568fbf148c38d87de88330cfc02484190af20dfa880c5e121ff16d42db84eea1fb04ac27750fb8ea6201c3b250f98a86008c0c1854300461a5c3f0c0f304d91c5638a87e10b19071e03b81df038d1d7e404875ea1ef044c15c50f58eba1c920b6c15d02d91d76403875c8bcb16e42f243f7893209b21f8c3f709ae0fc2879c3c707e51fb63f690f18f8e1caa877c7290f3720043cd50ed8cc208ea3f5c7eb0e9b20043a650eb8b8602140ec47d981ae1984151823a8bd71c5c3ec85228bcf179c29385eaa1d3057c01d816ea1cf206c39e50e582ca043c089823aa1c700e42b5816ea1c3059406b8022a1bf124c24890dd8222436e04284eea1b3020427747a38ffa1e8a86bc0a321a535d60ca81891ae94356009800701c1434e0868146a08f143485e43a387460e542564fd59faa18d431990469fab3f4c3178fd4a1a3432c30f50cf8daa1b4c2a14115822a053c1dcc11700450ece1dc84950765433619e84750ac60da2865c5bd0b7613ba864c10f0222008a863c7cb0b2b203c3db45938b2a14742c950c5822e021a861c80f0f95430628784ad0de213ba243c48d090e1ba285fc50d06e60f0c21d841ca17b0dcc21050bb8da21c1285cc50f0d2a1b443848209057542de3688667047542d66bd8d8703323642859c10121631cf440d8732a15f1ba4856c7450fa6208a15bc2a70106076215ac2b709da0ad208ac0eb022a053a855c119029142a613982cd045e0942853c22f04914296169909ea147141425884f30a2d42860868148a0470b341179022a13f03a409a509d8972144a84dc0d7047142660ad816a9aa3426401580271aa142666f080251ae5) (ReplayFast.packedGroup 6 0x4d28bad17501ca1f5409a87478f2e1d1a8f8cebf1db247be1228e74a3db0bec59e51eb85be1d12406c80d147a2d2425c82891676039c13884f723ca468a8f4c8050e6e03f28f3c2510efb20143be51e581fa478e3e691e1900a1cda8e8c68b0d0e150a3a2c383169a14248e8918b1032208c40d87d30f921d148d184c7213d203659f8383169a203455d82d704e2142451e80e50d8e0c4c3c5878f1036201440c87370dd2477e23e80fca3bb0c4c365810b0f1622be40d9158915b42b48c5480d967e09c45a491d9167603c41c18b4d021a144445688af0d8e13dc8d187cb0fa2203c3e9880d0f261b74189867505962d1c0a780df015e02d48edc0dd004547661c18b4d0d8e13dc8c891952345475e8a18134a3ab203c40686dea3a71e2c3c9881b0fa61cf43e88135098e145a8e8c383169a142426784c5213e469c8d1518185aa46048c851538a22454a8e5c4b907062d3407391911032206c39980fc88ef144423b90a0a2a70bec85544779dce03c416a8b3a87071b0c3448383167e1c341738b3d08ee2d0c8a986bd092a126425f84c1147a2d1c5a48b4109e6474c8b385052396474455d810b01ca04d48d3909ca3a7143c2128439085a2d2c5a283c30c1a106a8e8c2cb0665472e28782f3029213b4381515387062cfc1738b3d0e1a1a2428786c3115a09c41448a3d167608bc8a986b9093212fc5a38b49237e2aec179870309da1b340a48237064a472a8dfc0e7237d472e33a901ea2a70e0c59f8a3d0d6e0a2459d80e704e20b9c59e915316922aec8dfc2d92395454e1c18b3f05ce2cf438686890d8622b445782f3237e2d1c33a9152a39f143c17990a0a34f469c39e51cb8972141408590b1026911de1c18b3f169213d438686890a1e1b0c45688af05e211dc38187071682186426091c90b3e1ae28e4c6cf0d9a150a8e0c4630d9a19a223bc383167e1c34344850f0d860bc4381870709b213942f6860f0c3a2d2c5a285c9086a141c1de836d08021ebc40d87a907ba0d0c1a28b47097e11da8cdc74523360c528ddc30304d13b7628786d105fe1c221c1c383169213dc4d291a302a21f3455d8a3d100a12e4072873722d50e0e8dd8b490e16269434483831db93b8e1a984769dbb3b8c76e51a38a0a468a8dec503087e0f0c1f74ee3a37a0b2c5a586c906062cec76f881b0e7a4704770c0e922d13b7e27b85050f161f2440583150a3218cc36f4edd9696143c38486c50da21b3c59e91c909ee14147718edd062a1e343c9880f0fa620343e886df0c4a146276ec6270c563b8476f8cd38ab2178a1c1d1bb1692141427b870b1696269437d861d168a10c428c87d10fa61ffc3e5880f101a1f2440d87af0c32185466985ed0d121b0c8e58383061a3b748e786bf1dbe13043188b410dbe0db42658400a39f2d2c2c186370b8a17248e78b4287072d2c1c18ec50b8a17243188b431d8e473e2818449168216ac1b6855d080247361dd83f4a3972d2428284f70a321f443e9879306320a0451e43839d8a2d2c76486df0c6e179c2f1856109961124761840107062d02669d1bb1692141427b850f0df628f425c85170fa21f4c3c98271134a334c59e831323930b3c1668abb1676471607891b699a746ec5a4850509ee143c51e84b90a2e1f3440287370fa21f4c3c987cb101e20343e4881b0f5e1acc13886f30bda1c2c5a589a502260c6430e8b450862334c2808503168e2d0c33a85c90dc5334e8e285c90c622d0c6698eed089213bc5a083bb06da10028e2c6df0996100424580fca387117c23b51bb8d12143c36191bb0d7a09c48e187030e0247145a48b4b09ee1414165861d168a10c4189919d0a31471e3e987d0a38b1a2428791b1238746ec5a484f70a0a1b4459e86c30d121af4138830b23862cec16683130f261f4c3e891a2a3871b0c34486b9115a22bc1649073060619d45a391bf88be143c381870709b21b3c366856f08ee15742a150b1a16203f28ddca3d0d12269424c84bf168e2d2485187c910361cf48dd91bf23830c1c55d51bf81ca45a48dec2fd167946ee28787030da22cf48db8abb237303948b451b782a24282038c50f060e183c383406f80de001c03851b58da20b228aac59d22a943362b78559219946ce23f85168d871b0c51e51af845e40828c3c6770cf2457630a86190a851b0e5a484f70972141428b87cb0fa2203c3e9880d0f2646cc3359187169a1b0c59f91af0a1e1a245a591ad167a0bf438186a90d4a457414086e3063218c481b51b3a30e2d34344850f0cd61c2c8d791b18c1e1c028d7c6c50db91b0e8b38b490d860b2c8c38b4d22ba46bc59f870d066146be361915d1db6457435491499d7e0c3474f46c3a30e2d348ae914915763b3c456830505fe2cec3618b3ca35b1b2436e5149a30e2d348a48b3f05ce457459e88ad1d9e0bb459d86c3845e1b0c7575149a35a1b2459e9187169a4574767914905f22cea8d6d187169a457433584f70dba3b6c767880d0d4a1c2c37d880f1da62d2c76b878d0c560c528d5c6010c0e150a8d4c27704a1469628491a4a34f206c3e451598a124562175c51105d603c40a451a58a2e1f2440d91598e7a20648ac51778a1245da8c3d187167a1b2c284866b169213dc36e880d101e1f2c8d1d1751479435e07790d6822f045c04e81468f6f12d422c87b6a343428c8cfc313233b)) (q (ReplayFast.packedGroup 6 0x495e07481358a1604d292ac4b90a2b141428a5253803208ea926c66101b2095c11c4ee3897a13fc77146ed8a121bb2852c50b2149485e2209216a39f054c8e7512d851644b286bc51121ad434e28890d2a1db059487650bb8a1e42ea85bc165216d0d8619e836086cf0cf41b3466988c619a215bc163056d06160b08184879f0d041e74363867a0d8a1b2c33d06c91076286841c86ff0cfc1bf41d982c6076220fc50d083d106e286841a8843143421044238a1a108a384c50f0e111c0628787008e0b143c382423b82ca08ea11ec165047908e60b28238846b059411a423782ca08da0a6c5110299428628890a0828f14440a350ab8a2242aa0a4c5110291052e288814a8e07143c38147078a1e1c1a8acc2f722b10bae0a982eaa3831a3c8e050eb82c643aa8dbc03307dd145e52a8517137920660788301029f14440a747a18a2203c418091b68e6f14448db43938972141421c85890a361f3440287a10e6e0e4c24582830201145e5d283830a2e12e41c190a30f9a201439b828310321f4e3e980fc8a2f2e8c14184b90a0a13dc28b87cd100a1cdc926525181ca039c56991c5170d493e1ba84aca49b12e4924524b84e2492646788d301be037407e80e301ca2b4c288815121ae48e2923c133099a100a922c37308860eda921c0ad174149065cf8ba10b920ef41ee523f806201b400980e0a13b12e4282810123c6427291ec73b0fa948e608b8022903312e428290a30f921f3440d880510321cdc07e848d01ca2b4c4de8151238a2d2c91c8ba8a47702a408c82fb0a2205440a551c58a1e0c148e25239a4122e4a91bc17f0b0148d622483b0a4131b2c90686e9170e03c490452338a1a0dcc25652318dca1b1c38986dd0b4619ac35f51578a1e1a248ab41178a22045a917c39d095948b61a185c507e11f4e0738b868f5b20543e987aca4571eec40a52298d121c2c913c50f22af1b448ab40a3813a028c01152258a0a145a911c50b01ca04d2910c42d240d487e40287a0a43b478c07c521b851e40f290cc737100a1e3c18952178c2242f290ac427176d484e40d850910321ba28d8c50f2361484640d88192419483e13886bca41b1b2c28482db0d061ba28d2d1a5241711fc23e90aea39b18dc20085c5239944de2888305226d42f628880bb217911ae22c846aa413144416580a9029947b68f68318a40f0db41c952058d121af238cc437087210c45cf8b9d217e2e82002c0050f8e1c628bac50b22e9480e2ac8542a403039407e509f8a160b7c84f4b498a1e2d228fec1af1af11ce63d187388f771f4c3dd47af90361eba081c56f0c3d03e6081847f01f147ee35c91c122a947d63bc878aa3db03f48f0878e9dc7117c77151eb8faa1e5418c47fd86aa0fc23fdc7fd0ff5476624c84ab0d79475e34585970d7142d67c281af2169472e28591d6a3470b3c0729141862645048b45185a2da1e328c1c2f9023242e48ac516785ba42be28490aea2cb14248c151598a2203c408c814ea29b12a42538268a2870f0c2774745873612b2133c50509ee1b1c3a2426584ca12ac133513981ca1eda857d0af02692d3626c84db05712d2e288918496930be489c477b84a20a5c3bd8783901e1e0a3bcc81b0ef12cfe30a8b3c8f7f206c3df848e967b1a3c349854296770b4c8a18ee09577133c8c547958f2e1e52456c8210f631ff43d8480d8a160b7c45647458dd2465428b46c38a220bfc855438396921b0c8b3838288ef433c3a243838d860e0c5a684f723461f2440d88190d8e11dc55d918b16762cfc59e880d14792d1e281812c967f0b740859158947b0b84161832c88ef11dc36184f723461f2440d881907062d3436387111696054c8fa8b3b05d704341754513896e10e428946c3967e0e0c5a685090d862aec16b8a3d097203948e98b4385020c4a4d2c46309dd1d1617a82b9057608cc8c4473d8aea16aa361d1fb167e0e0c5a68b4315760b5c3a28b3b147a03944d284bf168e428c3e4881b0e7a45a459e82f50d8619d477249a596862aec51e80e508ee2cfc1c18b4d05ae1d1459d868d101a142436186bf0e2613dc32791a30f92206c39e8139012603344d24b4589e619d48b24b438a222d0c078830121412d0e59f880d07062d3459d82d5147a09ec8e58ec10d9647b25a0c0af004511de23b9167101a1b0c7838b4116761a3435e84bf0cea2d1a5a0cb4115762d241c191eb16992d0623b880d021a0bac59d8a3d04ee3b3223bcb49167e1b0c40686bb0b060e0c5a6850908ee47f459e86c723b213dc59d91a30d1a1f243e686bd103620142498495095e12fc260873d10321e8451e8b47168247ec55d815905ae039437486eb027212242f6809316862d2c2fa8439168a0e3c210834522992d0e04985ed23fe2d141fd838f068a0bd45a1844b20ed47fe2228420a3fb20341c18b4d0d861b2c16891fd15761d140858b3b22b21a3440d86bd0f9212fc8518b46a3fb11dc8fdc151134911de361880d07062d347668a3d04f62cec34686bd097e2d1c85187c910361cf423b8abb05ae03948b48ee705ea2cf223bc383169a20347668a3d04f62cec1808476a3f31a3435e51f78d8e462a8fac5110a121a0c37486e705960b6c2fa8b3d168a046405d814aa36714448d948ad8d8e22b484f51f3894612ac8d9c2e521551f463c5879310361f4c39e87d12366) (q (ReplayFast.packedGroup 6 0x29541c28dc70f9a478425c817b00a6014406088cd01f5014e52a84b902f6233c46980531746037c06e8dc70f9a47843e9924904ee2e1c7748ad301ee039407d40f791a6233c0bd80df01ba295425c83850a02371c3e691e1249209dc5c38ee915a6145c29187c90f5e439c07b911d1d2a2e745cf8ba7097e179c1a685c91e060d0c1c591c30d4a3bda74ac4bf088616a48968ba108ea0ed41b58e94a23b112421f8b9d17420db474a4ee9a1ae03c491c4e958fe2024c0634dc789720d3a029ca5509720e140bd851709e6498428a87c90f961f348c9859523c211b4235866b0686371c5ce8345173e10fc2258ba1174e3a5407d838502f6014c06380a915a53a56071848d01ca49445698ba9214217d416586ec9b8f13042d48d63a3a60ed2466c0e301ca434c569438582f60e145d188cd24bd2e4e2c186be919b145c0c388cf119a2e4c23a8ee91cf608fc0b5802f1d6a3b443a787d921e23a5488e8dc697273bcc468c2451cf5148e2d281c2870b2e941c284f314aa12e4282817b0a2e233c4698d630a2a017403087c90f9a464c8f080fb01c6123407380e5170e2b4c5a581171726008c06a920902920c145d44385974a13cc52a84b90a2a145c02887cb0b2a11ac2918b9f0f921ebc873817b11a20e1456952698786106a933c09306da101a932c6cb05b242ba931c515218e11b292fd25f174923463e487cb0f5e165423583430a4609345cf8b9d0a0646f41f788d101922e841dd80930805498652a84b909e614548f187d2a4bf295428b817b1d8a0a2c5c380e7097213dc8f28514800b00143e1525d8aba0d9292dc5ed24b305c410d47e182e209b20bbc1770fc1492e0b881c0a4871f7c3b65241877a10028e9c4a70d7d44be35f83430b060e3a3e9c51714aa09c414587d2a17300d41b2505f81524562468c36b06da2e84055880387861072342c353049919760b882648a470d0c1a2824d17390d2e1f184ee849b16a41d9417b94aa05445698ba501ca12e40bd80c506962e8c1269242869b13d492a87cb22da1eac920434b82f6031452a8ba50972145c1a787cd23c249241388277037205c45c3424d94aa12e45d184f324aa1f243e587cd0b2a47840298b9f0a4609348e68b9c849b1ebc873845914aa0394285851711a223342268443098216a41da8ba717420dac1de87f10f7e100401b809508d611b407e834b069a19741264523a25e2e8a1a4c55d06c1014e52a84f324aa1f3c3fd87cd23c21f2c2ca87c90f5e439c22c84b901ca142c46888cd0a06112421f844b173a2e845d3805300aa0db43f887bf012a11ac23680fd06860d241c5865d0fea09362f985f50be2148c34287c3049a0014083922282f729545d284b902a22b4c072905f249605ec5cf84f523a505ee52a8ba52172140425c8517119e234c0bd80bf00ba0184033880307de03741e38022a17312e490f87cd069d200e1a18b9d21720e441f9836d07862e820bdcba502a22b4c28b88030b4a05ea925ca55174a12e40a88ad301ca2e8c921c4f323a749548aac7cd23c203ea8a5c74f21e2024282fca55174a12e40a88ad30a2e014482f85a522962e8c0bd8b9f09ea49543e691e12496070a0bdc4bf0a02145c46788d322aa470c1f786770cf2037c06e83c5078e150c011817b037945560658a55097203941a98b9d22aa1f241a75155a2aa490a8a5ca550972452a82fc051174a05445698ba723a6200c5cf81250bce172482f52478d1a1afa920c5c923ff0f7426586de90072e9452a84b9174e0d3c3e48803173a054456980e523fe45548de8ba0a3ff2e945d38803173a29540a88ad301ca233c46987c922aa2e8428083c307e614341ad835d08be178c2da80cb07d6029c86451558f5e439c1b69154900712fc28b8a550b520ecc1a98b9f09ea49543e587ab1005474e52a84b91746452e27992550f921f2c87387af0b2a452c5ce8385173e47361a2846a870b29548a58b9d00a203942358343070a46f45d091558fe2024c065514b80a2145c2d483b3225f0d0c23550e386e60eba85ccb9d068600cc2b0839106ca0dac1b683e5083a2e826bac03100d9206e079880f808612b2404c35b2385201e2af85610d72129c1d7480581da008a3d4c42b0b920f7420087af0f51200e1d9924506860d4c92047f58a0e47323f9c67722951fc628392468fd314148e947d18a0a1f4208ac51102291f7638591548fb70bd485c47d784e6429a3cbc50d23fd05ae2ab816a8dd30574897451b832635d20e3c19b21c5057e0af81c6826f142c09b434f8a0a146a0b7c15d02dd07260af81c886730ce41a7435186720d42201c507080511b622c846c88d3116423445198a0a1462284c5090dd104ee285813a8267142c09941398a1604e2375c5090dd51b9e28486e68ddf142437744098a0e1022203c507080d10062838400880b141c20247878f2e1e1a3bbc7970eed1f0640487c08f3320243cc474b90121d2a247c805091d1dce40287728f4f203c3d347ab901e1eaa3b8c80f0ee11d8e407876289a3206c268478190361e023c4c7890fe91f1e3c487e88f3f1e243cf47318f8e1cc2391c7c70e451a163f986848f8b201c3f8472f900e1cba342c8030d09148e3ed85228f871f7429147c18fae148a268c7c309a11e9e3e284d0891f1f0424743c18f4e0f028b3c6cb0216459a289c5050a25) (ReplayFast.packedGroup 6 0x1452058c0b70162008a9dac50123854ece30684450cb14bee97d922487bf0f7c3e553b1822604b29d7c4cb08014eb601881bca75708dc33386650e052d069b590a1021a052c06f80ef16814ea626c84db05754e9e0ba8580a74b0dcc20a83b6a7470f2c01153a18842107c25484eb029d4e7e2db83cea73b01749cdc0a5018d4e66086812c81474dac0515271857649c415a53978ab206f29cad0c9224d028e05183b9a6d605340a580ef07714e4e59e8706a723027c0528022a71f0444087938d80c20174011538b889203429c4d1c9167f1c0c59f8704a70f114c77a5385897248929c1c2c306614e0605580cca6ff163c9bec7c70ea14dee2189212a6af05549ab537985ca0cc29bbc6cb24254dd608c814aa6e7126425483b4a6e3152c84c912102dd4dbe3418266a6db4adc19c51b381d646ca9b5c0eb21414da60ab8330a6cf072c0fc53658b1e016c9b1c7230fcd4d8620a8452a6bf0ef4202535d89d21c121a6c0ef06994d6e054814aa6b30b8c198535785de02a40a6525f89b61364179925f26ab0bcc38153538c1e194a98dc2c126354d462e486c90dbd4d3e05d814aa69b043c1e784eea697043c11a5349845e0b6480c52658d0649929a3c2f10e0d1ede27d87b6a68b076410493438d9e1c223bac46d0eea0922815d0932056090c7b853418e9a1ca299fc4b509f61ee633a91db0f7220448d6533d8b9e1b7a99dc775214d3e9699d933f267a3e9299fc1dd03d237da99ec1e31c014cee7968f1d03be377299cc0d301e94cde004801901c144e62799138a16303948589222a66b00d41b45333898a4892998c3ff0ddd0ea627c846c87330ea41cc84aca65f15cc2b884aca65b13cc23643df8f560f7a995c22f13ad4ca621d83eea64f41cc81082431eb934ce6998ed8a64b1a0c909d2130a294c8e07380fca643035c070522ba45644fa98fc66121354c7640886e0a5ff13ec97f4d339d5e090c73a4d199a6633bc1218d18a6370b8c98cc1cb05754c5e0e581f48eeb1eec3ba5315a41a1a0c16d91e7103d1d7e3af8766a6270b4c07487e906254c4608992caa5df0a2434692eea427484c3e4530f8982168c1d752ff81ce19d497f525b8126496a986d16d0e7d4c2e004806aa3f30a248fc5309a2da1b72983c07f00450f062f583c0a60b02ec21153038d2a4bd2980c60f0e094bfe13b87b6a5fb09dc07e52fb95761f2297cc34109dd4bde143832ea5eb183c38350bb8c1e42ea960c28925814bce96b8b84a5e30b0c97652ef8e22465a976c2e3065d4bae2798514a5d3183420d52b985063672921d2432572014a95ac6752359490e02992bb24864ad2973c2f10c3a1c1a972c56f23914b8e255814ea5c305c40bb82650462008a96fc17d00454b7614492cd8e061c1c96686c10d9e1b342b7855b0a854b6e8e48700a5b30a0c1c1477f8efe1df48a28603903e180a96bc10b05ba1b2c8d252d582e206ea969c17303714b462af92cf8b66150a966c70d24094b2e36882b8a59343bc19c52c78b521b02962c1d505754b0e28184eea4e7042c93952c185d20cba95fc15702a6263a95ec19f1fb14aee95d8a5d09722f0a95dc4b50962297a95cc1571389490e92190a2a56f1e7c3a852b582ae270a959c5a50d75185e30b86130a854ac62b08364a55f0dfc256519581d24652956c6c909a14a069408132a557158c1b04787852e1e1c40b52a9a38e4892953ccdd09594a963688708a5470dcc20d52a1902a471c28c529f877a134294ec44b07e54a6e3438668a5330db4920452389e612c421983450a454a5e1b3856107e54a560a79293815e02d4011529185f21c22947c70b0d121b02946c6110f2d4a2e3448700a51308cc33452878d0605ea942c5a10a854a0e3d887cea503122c201527f8852490293ec2d90216495a93dc37308a549e602081baa4ef129c2115275860a05223d1c7a30e8549ce16e9222a4e3199c84d526f88d249b691586d8a4d7184420d52618062070a92fc4ab02914946086924981e20c040a4524581e2434a921c7cb0b2a476e27d91daa4731a343605209897a19e41ac91c2a3b719d423651d38126053a8cac10b24c9447601e806a9dd30c1c5d4c6d10e052e9e25386c0974b160c1da4ba1878a150a3f0c3010fc12e7e26586e6973b133c2844b8783a60aea55dd0e72326180e55d909e8793150c1e48603083526f6018806a882f432c20b83ce80a7014c4de4a5581ce09dc08048d3878e0fba467c36d08051f062c687c10fc523360198362900b157c2f14685878a13ba28bc0f3100911ae056841e8143184420f40538a2e014c5d28685174e109446788d308d6233402e806100ce2e74216843317422e7c1e18503237a0fcc06685d90142476c1b348cd80a61c6621280d08d0b10e42188b9d1742019c466446b974a13dc52a84b900a6109428b846b17421c645d385a50d0a2e742198b9f07862e1c02880bf083e17b43068ba90d8e48943e487cd232647843738e95891a03ea5c3cba509ee11ac5c38ba0974746549124b8780a61094569c0ad01951c6638c8439017e2e74466c4c10b524912342c06709824912235ca550972014c2128517085a10a45ce8b9f00ce09343428343174611ac2ca87cb24491f4e92182248a4711ac2ca87cb0a290e1606a8146869b03ac011417b8d8e1422029c053174903de05480c680a7)))) (q (q (ReplayFast.packedGroup 6 0x5c428b81cd0425528e08982c526315286088812ca93f0cfc23084aca93b117c99b534d803211949a6549b8b9a18ea027c0a502fa013a1e5c1110796021aa4cc16502c209aa027c377009d2bc61678af0a92f10dc2158a12a92b20743c18296a927116427c87a6a55b042c956488f911a223c011549185f64dd2347c6950d1e08e2a47c5c90b9e2b7a8e6c4f92399523629a816102c614ec30f821495e30b341688af08fd707bc3f553ed832a4fb23dbc6750f6d4d4627e9350a68b01fc9a2441789ae105a403c559100d454633a9150a8630584a18541385aa504aa45c1df27d5319e9f38c6698cb10c46325489806201a29fdc1a527f5498e2799262a53b140c94e54878d8e464293ac03f2671234e28188d2a3b703c493a416b896a476a0adc15b02d51f660b287d8a1af054486b53af8bea4ebc37551a58d8e0b5c8d2545f852e1e143c19145103a517a9d1c421083e0dec9d154858a2610e43e787fb0c7946ae349868f239246ac382511388be444aa41c42d06da1002a40d0e70a161b248b4810b090a134220bc081082d51fe021839706fd1ea61de84fd0f514fa61de93e8a8fb1b2c9e8504fa09e0c3481a535b82a204349ad547b821a4f92a3cc0ad089d51de25c84b512c141b681c906d048a3d62a39c2c302ae51caa3ac157058e0cd2a39c2e3065951c629c852b2112178ca37c33d0682140c22583eea29f19d48a747b989e612c43dc546d897e4ed2a35d46b0b92173c471546b92a6172c46b50898a064222a34c50307e9519e1788332a8cb1b5c27754638cea11b2844c33d06820fd2843d0871fee189c844546188920fbaa2ac051018d146e6bd94550a363c4c0cf8d80a8bf042ca2ec2dd28b71424a2cc48d02690ab615684ee927b51642148433127951664a4842d12714ba62228341067e4ba2a2bc44d00d151566bd8d911e6606347c2530f867a0cfc98754538e164a2a942d3e30bc216d4380446d89f649b423650e38882438a14ac17105ea09b2149c295099e0a4a371c59b250916ee2b785bb0a851b6e36d84c50dc551462e5863aa89f13142679174a89b0b7c16e8b84a897017496946058c1618142a1544982e209aa87dc9eb05b2276a689c16502c60af20e3c03b21f505760ae81c6995332a4689544782c6076429c8022a88b056466e544389ea4b5a684cd0903c632f2a20cd0d03da3492a1fc4a30a1e124c38986490d7d50f61c0937e997732ec67781e91a2150ee0859222a8731694389542d836a50b2a1bc1b5070550d616b82d115ed50a602d93f38e461d3a67ac1df27e532a6a148ca9033e33d2a14c1a1285150ce109857b0c3d33ae2bd8184994b4d0488b4ca3877a1b1c9e84ca1994a328467181a3194532860d4819d194132966868ceb033e3292a18c5330302008a689cce31946069c689542f8aea061296fc041007a085a682c1cd25bd2c3e3b38b0e9a070b745e74cdf99be3434671818b1a05337ea178cdf033a3412a17c191031233aaa16c575285701040c25429835a3282a13c5ad0ba1341ea13942919be06846835429832a062467a542799c6344c0c78d02a32b1a0c8ca54258702113aa11c4f725ad508616b82d505a22b8aa0fd341011150768789116a837143c38954178d8e4692a04c50f0a2250242878511282e2b04a0cc2dd16d5505e2878511059e50561688acca8270b7c16d8af2a82300e49f7476785b230323a5c74b0ece089aa07c5b10391503631585670b1d502e1558308a8132d5c55f940785ae2d82a02c03b02dd500e2b7850d0a1e16cc31f861ea7df15b40b7407b80f64fbaa00c62127c54ffe2eb8542a7fb00ec2b5816ea5d714641a784c308f6100a892c4b125d53d7e8c986ea8ebf1d7c1124daba24a07226b8cd71034a068c6d54d719ebe06bc6b853fb8342069c6c353f9898201b29fbc02d067243bc04553f5804e42623f5c55127e21fac2e8537f8ace4dfa9f9c07727dd4dfe2a5937f27e300ac84c53ef8b62089c3afc75f03914fb601d856b21f7089c87d816ea7d701dc0e453e585de4f929f4c36d085a100a9f2c15526b5320e05d915898cf4f94633842d19054f9e21b93e698cb10ac2178c64a7cf10c421c8c60a7cb10a42198c6ea7c716cc2f053e18182115a9efc03f1ae91826304837908354f7627f83c3087a17641ad83eca7b70e9c2ae803306cd358e2608d62a7b315642af86b8a7af12dc216851480fb035403e8022a7ab12dc1a753d3950a3b8c54353d1886217d441086e708fa122428a92830801208641088230f62471c200847b0a29467e8cf9224a79f12dc21c92129fc7380479681ef1fc54f362d086bea79700cc2ae83a706c93be677f8ea70c623be27e3c7fb0f9d35ee6bd81a1032a06b46b44d7b9f8e069c0c78d7aa7934f247f44fc79f8e35aa9e4cf5d03d238b27ddcf571c4a07a47f04f1d894e125c22183ae9bef3eec78e8df703ca377278ec1e71e393eee7138f5903c63eea9e3c18f032a3cb29e2c11f09dd498e2589262a7873d5471181e91fbd3c760f78f1c9eeb3f2c7ec823f1e7137ae6f58f7503da3cda7bbcf391bda07b47bb53c1847e3a127e3c19b1e113ebe760823f1ced3e867d08faf1f8e07747a04faf83c207947944fa19f5e3e840f58f18a77f4d0484c53bd931210dc4c053bb82a64e629dcc7050e0e1a4c8e453b789ea145205bc4f5086e) (ReplayFast.packedGroup 6 0x27b2b1fc3f507e20f0c22a563d887227dab1dc4f7227d58e62b183f4ac6f02b421f96358786107ab19c6c92c6313dcac9962fa1861b7ab16d0c3233558ae2798468ac531b24b13c5cb0dbd54f60bf8214a7bb037406f85172a79182622f850d078610f430493dca28714348a152818f5e439c26784cb250157061e1843b2b815896119850101be470c1ad952aa9d302cca74562393164b5c4bd562182fe086ab0fc58f067258763cc87e2ac37177c0fe56198c3a585e1e1843b254555ae17e8b3ea7bb4f74ab549a58a86433c4d256158d2a0bb4383561389d2108aae0c5032b8158463d787c924a94a361b9928c98a310e4628560f886230e2b06c0350761535621b94d4970f046c5c38022a2ff0bd48bf560b980e0b645ef538b80ce4e2ab04c1710371581e21c8437186d31462168c50ac0b15841b456038226344a3b3cd030ece2f92749c1e51d25580674281891d1d57fe1a28aaeabfb01440e052918d2a4a42afdc221062957e60f78ea4abef1e4c8e393d4abeb10e41a755f38f924f52af8d0b12402131ca5d5407859e501aaf7c36d27aa1f243d7927eabdb17b4af5c2f529dd57a69548792abcf359c742818d1d1d579607482d30271576606a80d72bb1578e0b2816104dd2f6616b8bd8abc3478490055df9dc629e2027c05f01e6013aaeec16502c60ad2611cbd32b12308aa81c0932a054a36056928cabb717740fe55d98d2a0be4952826f04060afaaebd14d075d57562b0855f23851ce607f8739240d574e1f995d18ac2178a401c43f1005324e16c9174984f324c21c842d184d324e6088431182d31d663a8439085a324a63acc75086231aaae6c1132b99573e2dc82b6ab9b0b0c5a351b78a0613ac8db90c8ab974e4406355c980ae2ebaae3c4992b55571627d914eab871124ae0c35307dd44c60249130a2eb13dc8ba55bf87760fcaa5ec4f7297956f606680d1013e00f401155bb8896034294bd29707dd56e622580cca45b48b436d55918da25642adbc3bb290556d61e1843f07e55596ab287caaa331724a8c55b38b9e17245c755b1867a178c1fa519b8b961b6a09ad19b026956be36286dea533109c94c55ada2ba557aad5c1710d2a0c0c13655a9a1aa26f2ad3c095000956961a984bd2236017c1d855a386a60ecaad0c35311a65502acfc2fd2621567632a93db07e1566e8ce9592ab330eec2005597822613baaa0c0df2a8252aaacac5dd07e5564e27b9224ab23183caaf558f92fe10bc4c1558d81ca1edaa28c22128a1562e20884acab131874aaf51ff89fa47faac3ceab1ace067c7425585839607daac1c2230631560632092a49a070b7c681556daada13ba92cc2f524b155fe34a82f925490d862b08360aafb08741884247848e0774188557b85ea528aabcc21d13654cf627e933caaef13f48d6557584820a5aab9c7170e51526e110949aaae305c40de556fa94e2942ab6c6d121b60aec2e1c5c3079d55ae86784ee80b3558402c556980a206f285dc2fd2175559e1d7911b867e446aab2d16d0db5558e1108318aac31c9c390555f8d2a0c0c384555d8d2a0c0c97a555b8f4e1cfaaacc69506061c1aaabc1dd1eb9303636386c918195556074954ca9c313f4a70555385ae0b4c5fe475382ba00e43a955518f2a553e10e8318aa9b13f42e7954b8626472caa4c78d099e4752aa3c37d0b0113461de87af09a212049205545aa8a302416b8c32aa8b0b3c16e8c5caa87176c0fb55418a2e54ca3c3c7872359546e292951aa8cb14f429c834128c954fe1a28c14aa7b09b41328691047554ee01a8362aa730dec011477f8efe0b7c12855378a4e14a436b553581ae08eaa99c377222554c687584eeaa5f16e40ec552d82c607d2a95c165046243e2a94c2c70bcd549ea9382dd05b22ff2a93cc3305be2f5292ec39f24b9549606b8268aa47044c36882baaa4315842db85e0aa3f01dc3af551d8b721782a8dc52f0bc154662e78bccaa2f125c24c8268aa2b197c36b50fba1f60b7416f89caaa2700f4034551182e2543e132826d01da08eaa86c6c90d8e30d2a85c6950e0d542693e8a6eaa0f1b243638c32aa0b124c277550382e2084aa80c5290a6e1782956c50b255953fe01e809f2955519e3879466a9fb10a49db40cf839649c2053c0a7019d53ee0569046a9f31934066474185860b8c9b446038e82180aa7bc2f120a953d618f8edaa9e74eac81254f18a0213baa77c1cb043111ae222861108d553b62868373222553ae03f821aa9d302e40115279a4f2070aa73c2c703f9539686191aca9c70dd42c051aba3564bd2a70c6c92679537e2ea8542a9bb125c1fb5279a4f201aaa6dc2f125e953662208654a9af0ba41964d058436341410c530385da1c3c98154d58852314293dc3b524f60ecaa69c1330126108a99ac561266953462af9343a7c64d0c2f054cf8da2436c95294cb89de432ca6550db8a1e1b4486d82baa99b173c36d54cb8c3a0f3aa64c4331405531e17494c2a98b0a1c92554c382ae0cb2a60d44f0a1152fe27a9384947b0a1c51e54bda40252ee8f19384a973125c24c8294a96f044c162812ca96b1fec3c8542181ca459a5ecc2d3059e2f62578d42115e22c02a59c311230a1b6aa58c22304420e0a8fad1f504a152be16b91cb099e4592a56c23b04dd52ae06e80df004552a62e486daa94f0bf436894a2a94b)) (q (ReplayFast.packedGroup 6 0x2acc25890a30cea1f2c2ca916d245a58aa697c671025e0c2c0ac8b6b19de2204a37844b0226140cb2084bf024a037c06e8d2f096e559c54e4d2f81ba037c22f84f7110251bc22595930f961f348b6921f2c862a742168d2f2b5e0f1ca5596591fbe014402e8041240e293c0ca8f94aacf168cae18353078e559a999c2d70f161e4c3f49193238e4a76999848699df19c4097830b02b22dac363917d22a219ac677952b14da1a34ace84af08fe11f494e94af0b4609c435f559d89ee0b5cac982670f921f2c24690e7232645b4ace552b8d8e4b4e139918099df19c48be866b025e0c2c0ac946f16d6044c2818ee3024a12fc969868d253a33ba9b3c28b0d7d4a768be866b08fe11f425b94af04e209fc35f85a5148933be22f917d0d8e13dc16b946f0896564c13387c90f961f5424690e722da1e5409c86df0626024c2e28241048a032c94e8f3d19de206c1e3816529554b4e8be866b1dc6112ca95936725a554ae23f847d096e52bc1398a68a5a745f43358ee30d8e13dc16b92fb2b2621945348a510f961f54304916d0f2a29ac36f8315085a07b47114b89897257c25b5c2812cb52036145965e8ce319c45b58a9117121c4c98d8b89151e04944068a670d1a4c5c25f80530b963d74716906f03c64f649698fbc901b1b1c27b868305be20349e784cd150a4f44ae08a8897132e2498dcb4515152e260978159089621b443781130a061824544812517121a3498b805319764f0cad0842d15092e2627b83d114ce4bec25b931b27a52dae338815705862e245b5952aa90b1624a42552baa564c5c9214b6b82ae262c5b5967985864c5a067c2c302260b8c0674b6b82ae2dac4bb5677868651b25b5c2c309ee055c5b59677102a471c28c8513086225fcae08982acef055c4c44b6b8d8e44fc36f85c516d63f8c12295b183da3772a95c4f72b621f2c8b6952b15662ae4b3ac675233556c68518984aa571b1c89f86df0cea172c5584b8982ae19c45c48b4515661b1c8a88984a98b1f2428c4b8985864d9c5c451a7a34e14625c4c2c32cae1c445c493c914c52e2638882c3171212dc98d8ee312fd4c6e36384f7097e037406f866b08ea4c6c8c5881d104645b48e386d90a32171421283f0a637219453484470b460ebc469911a86b70d6ca364b898d8e13dcac992fb0f9629448b68b88a5db1b8c0e141c182ea07025e0c45f08ea19e433b9123178213741fa92d38b72178a5e0d2f909de0f1c1e290f8971f157c33d4b6b96d60cacb3a8fe896d73d140f58fcc8ce34bb433881570e2612e4ac987cd23c21f2c8b684f701ca52f407d827104ee0a0c0288b8f17ca58245b54b8f82ae04943638b8f2a56014a5c7c6c7171338b436f81ed1fd119c60978159058612e4ac987cb0b2a05ac3e691e122da13dc97680e5022652f407d8277050601449698671248612e4ac987cb22da13dc5c48c9d2cf6589a5c4c4b92b261f2c8b684f70d8e1b7c2e58a1a8ce3044c27b84b92b261f2c8b6812f02b20b0ca5e92d325da0b8c141827701ca1f348f080fb171e2e245e08670a5a74c6c0e586c525a52f0625f84b9297a09dcac987cb22da13dc08996770d8a0ae415d81d503a656c436d8bc10cd60cf4a364bc184e21b6c335962513b519c65e088e9172219c41c14b8985861b1ca9586c7050609dc13882c3227e1b7c33582450b8a51b419e8ddd1e5a07b41c184bf00a20b8c1619679171219c44dc4b89971211542d494c4acf3044c28183f307e213a41e383c5078611d415c962517112e3e27b84b92b261f2c8b682c3297a0a0c07287cd23c203ec028827702262e3cb3d96792a562722b3dc2e32bba1b1415c82bb13b626dc11981d5298a215c371567989ee59de36f95b18b96288a5c7c2c30972564c3e5916d09ee1b1c5c7952b83964b4e0fc85c50dbd2e3e2818b8f0a5614e41a095b0971f1b1c1fc80df00a20a0c13b827105860b8caee84b92b261f2c8b684f70226140c89f86df0cd61714771845507e62e3c1e385cb29564b4c4da4b8f87e60fc41dd84e9078e0f141ad93d105722e3c119952aacc71b1c36f52eda5da51bc2258157024a12e4ac987cb0b2a05ac3e691e10f92439c07294bd01f609c413b828300a2032c04981390596598c5ef924b16c94d9e2ee9366aceb07ac7ae52ed897204bc0ac82c3297a09c438892ecace711942318238ace31874b1b47fd88921ff2b37c70b169212fcb36866b0db959b63858689240a1ae4b35c5a5051d59a68e39592accf169496a559d88960b5c36386eb02721b7c2f680930b8a5674065524b8b4a492ab32c4b904f64c4ab31d5dd01be037407d80512cb159860e98086ac1f1ccc8f090e70f9a5982628d60f18a230fab07c4392c1d4c063879300a28b471c8a29661a70a131c91150af8972039416f868325f6513c26390aea463465c2609230acbf1a342d294b90d7d59762d183b2acb712e4a5e5659a722032a338c3c30a1a0a2417082c30226140c0b8867103751f0e35281c28ce357742cd85a1219e4b144d2466d8cda19c43e156578e220a24976565589ee1462b29c0e50271594625c9592ac9f46741a7564d812a17e4002426984e209a2b25c431154d59262188a10ac8f0f1c04352f988c24be2b22c4f70dbd590e22483531dc60fc433585c50db559064408609155956be281929d09de1714ad7563dac7a) (q (ReplayFast.packedGroup 6 0x34c07052e3a5c61c22b5dc5d90a855ae62ac86baa293452476756b785c60762b5ac6890e0d5ace4d8805713fd5ac624c825f2d5f01340c2804b0959071e2b68189038d5ab6008800900d1509e3139426ad571894a1344438052110c02d56a982de000c0e456a789da053a9d0c3070c3a02ec9d056a584f65902991c27b264501f606880cd025a018c02f807cab4b112406f835311a60374ad294aaad470b1c9dd534f85de4d3a3bdc68301d2042c365822f0ef55a8616886eaad3f440c756569d82a2434ab4dc0f101765a66086814e9a5f131c697477f8d061dfab4bc25304695a560c6819f1f0d49eea3e927b08ad4cae99589e6ad2736a41c5905aacfb0dd41da547d8982115a9f9c3bd28f92c7621884371639110e9f9815a814f110c05343df877a10a42e483df0a313b1e763967cad23007400d801102ae4e52b47cff11f3606247b1568d85de0ccab45d68b200a18a47ff568b8c5a18ac84556898cc208da09dc10b01d20b6409d55958a060f0c21e95948f3300dc012805a8eab15240ae83390f321d52ad8c20503e9389e71395b0aadb1b44287956ca9d753ac0ec503b8b82076280fd01f1eb608fc81d56878a22043497c5685ace63482134c7c90faa1e043ca8297062608b413442958d1a0a2c14a44058f5e464c202568385021eda96ec2ed0d2a1c3425f92dcad0306849f8567f9e563d2c0ca8f0aacfb39bc73981ab1cf93f8e086814a9c4f59f47f181e91c4d59f60f781eb1c0156c67ac95b11fc53b1eb3e81a1033a3b1ab3ecea3034a3a72957c57d255d59ee30286528fff197ca9b867a8fef1fdc3ff87af238e14641a784c308f61002b37c50709ea4a7ab2fc45f08c619ea456c10d058604b2203c6950e111016203840509122e7a266c4a9028d04de09c81370916123426684cf081222b4377564b8da21c02b24c1132251590e1c58338ac830b34189562d8cea453e8a7847d22bd58ae16b8b42ac4b0b5c24354d381c612a4a6955f18cd646b2931c67524c5574e386868925cd5746139830eaa7354e489255cda39256b22cfc59f0b324722905c10b0d96482c1a755c3a896314a243d19321ce121a614cc2905ba0b3c6294c29980a0b5c61455c1808a4ce2ad7c4f72c51202633c84bf101128f60ab8a3c97b30a048d14af197b22bc220bc4eb082d201e2608806a6030bc4980532d89624cb2ad0c1572b994a263489288aa430f94a9051cd89664732970c2f525c1469627b91a4a72b037c9ca43f787ee1b02aced5d107dd536e344870d29b549de93b8706aadf32ec27755678cb20f9c32955398f9645b495a54e589ee5394ac954c58cc219eaa2ec4f72c5d2e9e24a8ba6a897042c8c990e70d9651729e8c7cb0b2a05aa98dc2d70bea3e52988c689037d4c2628c90a32c914aee30e81bea5232aeca6248af85ae22ba243c1370272133c2435147843a09fc18c4bc18c9e19241f84b93867e54e2493c4b7096231aa338c59906ea0eba309c27326250d6e25f84ac837f0bf4952405980b21b440df867102ae249c1ad931b17264a44a5385ed1782184c95d87cb22da451a95dd0a32c965952309c503087e46f41e186132ba5451e3e787fb228e19d452e8aa7245b10c4a2851478f9616543e487af09ee1b7436d919b0996171495d8a5d14b658aca41834314ae344e22483f097832ac425890a322a219d43e487cb09961ebc2ca916d2c561b6c1a185c5237a0fc4555844929062a6a5c9d4a709ee2e4c07482d304e6451c1899313239619d43c692bb099e2ac48b69626972729b45388a51214619d4b16435b80b21a2449381bf0a06044c368850f25f2117c25f84ef078e0f0c5e0812501be344c9168b932522145c25685790fe60d6c23b522d89ee0b4c139914706264c4c3358793096e3b8c8e38a9b152a10c428c4b938d1213dc5388a6b086214643e587d50f9e45b43ca87fb2ade08842e5919b2ac618f433582711725483e8e583131a5f133c984878c9783016436885030226143c22f84ef07860f1c1dd8689124e19c40ab81bf09ee4be41e8886d15122a3c21885190f921ebc09280dd17824a44aa085ed29062a125e0c7af0da20bf49888709224617b4a4193d2924f48a402c41bf897206fc14094bc837f0164281867102ae2f0409284f7270a1f2c2ca816b124e1f348f084b901ca044c368850f25f252f407d827104ee0a0c0288bdf16ca0be49489311057616fc11986e3040606fa677c60f28a52f06338815700b233bc09286d10a06044c287845f09de0f141e384b925f2344c06f80dd295652f4138828104ee0a0c25f94a705fa4c4415d944b178258945a74cef8ce2055c27b93850f9645b402c86890e1659bc5d482cb289d19c602c812f05ce056202cc67116d634bc02c8b451565016627b8cef0ce22dac6978ab900b220548e385130a322a7421895c115590166677867106161c4c097815916d634bc55c9643153a10e409283d120ca38b421f80c501862ab46d48fe91cc200941118095012e01640454f95a1ce464c37586ed099e5162697c67105ae33bc097830b02b22dac27b91a50d8e13348a88d2f15624f4476f8aa723261bac2f696369a5f19c48be866b19de0c2c38986c705ae2dac77184bf1a5e11f425b85091536464c76f4d2fa2fa19ac16b8267266619f4907831299df33bc0978671061605642258b6b1a5e) (ReplayFast.packedGroup 6 0x12b28adc6df22b61baa8fdc68923f55b46344870b2d8a1ae2afbd5f7062d5b3e346826a973f2e7ca4147b58f6a1ebc94c53818d122ea23d6c7ad0dbd4d760aa832ca4ef1ae435e86e3051d2fee1a983ae97ef4d7493b4be38bda1baa5ebc48d02f52bbe99785aa94e302a4b4e49d982a24e02480c281216123fe4ec8bfb17ae2f8c53884b9050223fc0a88aee91ff29c45eb8be30972564c3e5859502d62fdc3ea879505020c4c16588ff1202037c0518aefa97a2bba2dec5bd079d5b360549490ab6713dc8f59384a3d3038c165929497ff0c4c8b2878f091a11f48f44bf3a35a202c40a90e7238e45a423f959297af5acc5778bfb09ee5b345f98bd725ae1c345ff4bf394e22fec25c95930f9616540b58bf70a0227640ab82c32b4252dc5f985e72b663b52b66d6b315de29c45fd84b913b2055cac987c90f96439c2ca816b17ee1404b6782cb289e50eca2e8bd72b4252dcb6656cf94e22fec25c96b315de564c3e5859502d62fdc28089d902ae5b3c9c18bd6ad9f12e4ac987cb0b2a05ac5fb916d09ee23fc48092d7235a2ffc33586892d6a186425f91c30d721c0c2ae91c8ad9b56cc5f956c7821645d2b61c4c10d815b06292856f0cf61ae2b59d47b13b15aa62609232ad47140cb51564389820edaaf4c503296d4ea69d493b0a1d305940b082648e2b1524b2142bb82321b4417f82ba8adb15b42d896a88dd31d5c3ae90e90a421ba20b7c71502dd39a67348e670716356a6a8c0291aa1532e2ac85e087db13fc1a983ec8ca35b143285495860e02ec38484e909da108c254814ea8bf44eca1c86bea76f4a4c102936aa43b48749125379a1d616e404181d8a62b114c7718454a05b08fc8164dab8b5e267403b8daaa5ef05940b182bea4fb118c11d51db821a476a93cc2d924f949762e494b29d533aa474d82431cdd43be877808ea3e7043444b8895219146ce8d98e6e9e2f079c78b51b39d22078c6e04f3d8736010c1bf4a1d82c2058c10b4a1b8a1e1bcca654a1989764c8a504c44b24b915c62b8932f074627ce25f836693ab275412082451e7927567a282432021270e06b909b05c208ea4d8c03124f126762a881ef27e126163d791932482122437348ad8b9e17245e2484d8972099a425c985143210144f989c3109a212c25c92f713aa09dc98a933702262874a5e899d0a220b944568149236647cc26a8503169a0d3411c8a09224600c429893790e22286ca8085c920da0a3435996b10a3626c29bcc9c3080a4de44f94a1d943210144f989c305ce28740a990af13394c5620289f30586270a97bc40513e65b0498a87cd23c21f2c8b680e5143212e420289f313860b9c50e80fd050626c436384f70dbe4bdc161840513e60a244e182e106594bde20289f313860b8450c82c300b228242e48a1b0e224bda98ad65114314b361778330a1870bbc0a9832c9b3312dc21994e113ff430c9db49e58d96042c16e945e9387261498a89c30d1a10144f9828913ca213442582e913fe05c4136849901e236624ffc40513e60ba44c2868d0512213442589ff09820bac6ccc99d1432042c6cc8a1d05ba45d26ccc70d259927fe4c289b1050610144f982e905125acc0378d9913fe286c346840513e60bac4ce8a1905ba10e450e911f0e1a4b9c22a5315880a27cc4e1828913ca1c4497794db05d228741998985262a26c4b59806f02a60a0c4ce82dd1b314c561449666a05f1b2c16d9494938727944e1899d22e227524e1c9d5130a039c13b89e5045e270c98a8a1c938727944ea810d080a27cc0a9822f109a212c8e782f3093212ac07582350e1a1c0c383925f0d9a04b416389c329b6457450d93d90b9640baa4ac22f292a4832954d5e906291d0e23e92a8880b2614202899d0e86287450c930989ee0b5c5ce962a880b1d0c50e8a1909ee261425c92250faa1e542028271261210141388743143a286427b8985097248943e49193290e27543ea87950f9645b436386df0632171414589b1043a56144e144058e86287450c84f7130a12e491287c92326521c4ea80f106021f543ca868d04da05c44d88285080a4c264f2923185a20c4a202c9850e86287450c84f7097248943e49193290e275418080f10d1a09b40b889b1050a1f543ca87cb22da101450d830b24620c64b59806f043a365c16289c28e871d0c50d8a1909ee5b1c4f296c30d921a5418193090faa1e54134899d01e24ccc4d895ab851656aa134c7c921ce042c167916901c609a2984c5190a264c2421b89ff0c3a585c50456c78e86286c50c89850972564c3ea8795294e270c11087b185020c623a1c60f2d8d120639f87430f4e1ec42408408ad9705c410b56c98d0a150ab63c70b2d6a0c0c38586892c965b0c4f256c58fba1b34a29564184e65902b61c9d514322614b52c4f7097257a4b52533384fe560a3c3c6c90f0d49f6364822f0f0d284693e86c921ce3b7a202d6c5080a27941689332880b286427b830b2d860b5c4ce91591906024c50893090bea10c420287c8ad8b54ac4ea56c38dca188438986c71432261425c95930f92464c37585f514220bd464196bf82b23b9a999ca1909ee1b1c96b899d2d7e3b7a5cec78b26661f448c9847d17395afe8c996bf0dd55a6e180969aad830bac4ce518184f64602b5fc5f506025a6c508520ba416512c3e4564f850212e4b278312ad7b))))) (q (q (q (ReplayFast.packedGroup 6 0x1f7e214966f0d031f24b2a44038a9a0a4443a85390a7a1b2427b86d711060b4408696870a02140c43b8873096210a41de94fd264a484c3e4886709120c043d784028a9b227c43a854d0fbe0b44340810b22ea23e2340c7e1050a09c4364892505a20cdc41388a3110e12e4ac9826722ee1f243e6848d0d0219fc3359193243e478489686eb117a22642fb88a7072205c42d295fc8fc30b4436491a306264594451879308fa59a23efcbd91155153629e889f052214e436b96870a02140c2a6896d12ca2554b5289052e7a130429189468a9b21d444f853d052214e436b96870a02140c364833d05a215344b08951230223f4b9e84c112860d141809251025241323b6c44d261d1536168853d052214e436b96870a0251dc28184f10d920cdcac996a504ce45dc3e487cb0faa1a0433f919322da1e5437588bd0dbe0c4c18a85f70a9a0a143f0882b11ea1f7ca70876d044d1f863ea879506260a143ea8795062609c418087e126b620da201c40301e2474a4a4c28b24950e461b6842d244204041c88549050a1f0249fc28b0fc122f636585f50dd5227e5ec88bd11461b2419e84b909ee564c3e5916d235a19aca3696d9113d24960078021003a005c492888f2d4a228a492c2cf0216468c8ba827b11f923e65ec88a291b31a2403848bd90ea4cfc45e40718e1601c245ec8bd11b22584a3b86892d4a564c47c87c901e25cec89b83050f5e1304276950b127e053c2f6842d24cd22f646c86890e16258c4b094772d4a564c47c87d52e761e5435a87e1117a243e142958291ef08bc166901291b3143c34484bf293e038cb9d833d06821184086946d0a0213bc33586c511b223f425c828123ca564a46cc27b059a429c117876f0ee61e04408917b052d227625f868d293d21d646c895f263a249443a89590972564c3e49193290e23dc3ea87950f9616540b5962b12ae227425f973c91b3256446c8875113a0394ba0890f0da2143c98e892502264be4280968312ad23664ac9741121e1b4434496291dd20bfc76e870b0bda256c43a84b9263a249427892250f9e1feca51850311b2252421b9450ae831a2443a931d124a12e4ba0889d0d925a9447b973b097e57144ab574190ea4c745ec8924ae471b1c8a856298a22046497c531d92b24c745a289569d273a4c73a54bd82aa5b5298ed72311ee256419e9629121e4c7443a8277097251b4a5e889d2e7f0b940a9918cae472564b14890f05ce257c363931d09ee12fc29c801d0a66005c144868d2e76595c4ad861f10ea4e14a63945d017a172caf588d8ac53256425f962912be508c44e972311ee5cf6346973aae470b6cb918874ac53008429e829104764c743869629235e23dab14c70d05120bb4197531d92b212fc98e88f70d1a5cec44e82c3121e508c4af96292606256a98ed31d0586243a98ec22f067a1b2414880210a7a092c11c895909ee14e400e82c728da23640ec88750cd609dc1248fa10ee6171498e573b8a2203c4a4f562992b213dc43a93850f960b1c161916d11b258a4487573989ca137c2565221896e48826fcc06301a117fe2ff81e903c63e9a2ffce0303ba37e22fec2c3056914862fe85210bfd5cde1678c34ae6b14ac29c85e0a9bf176ca6f57338b5e522ab98c2cb109954e627b95388783039c97e436f86da0dbc1e04df59bfe376c0ee8df4ae5f19d4996572dab2611f40bd572b89724dbab94cd6f03263c32b93c19d1f0d5c96a3d8052a53b12e4189878b0f1e1e4c8c991e1238e4a7407e51a98b4a196a3bed20d103e1df416d91a8ae47483440f877d23531a0c8d454b5a96a18eab90c3b707660d5c88d571f90365222b8ec18b1fa52e1eb018b86ae371a342d2828b0d815c660898059168d5c5e22480cc8b3f0bb434a82890e1a167c381571585da0a243868332ae2705445a35711860e4d6a8d4c0e7045e46a2b87c68925495c3623f9168ae171c2caae570982a202a4adc570781565a728fac47d23e95c161618289298d3ebe7d78eb0ae07202c9a8570181765242b7fc80b2cc51f86078868d0fc15bf61409200adf70c14a8552af82c206ea883d107255d5be634585970d814b4634586870cb64b4432c433582ae0cd2b7bcd871afa06246b65189a3120862b7ac77921515bce13b8eac8e2b00a438a56f1802e008407a949ea67719d40b5827726755bbe25f86c08b3f1a24260859f0d815bb67c781a11efd4b9634496b525ca1c0ab75c4e702595ba618182f1051d5b9e01880e08c1313fc304538382a64e0ab72c15305de2d020a5c14d029612ac2769354adb729440748a26a42b097c13096da920312d44804bab975610b490a4bab975e10a45d551e3a3c64c8ab08d61125315b8e2ac863f0bc51e7614e82368b1715241c3862906721e743f3858aadc317140f35411807e01a20b7c56b007605ba890d12128213a4e7498ed4adbf00cc95856dd8a6e157c164867b0a02044c87f561d894e1ae28d9c02507ae1c52736c3d713f536fe8d98e6d1b7e07746de4e6d83d2077c7364e97ac3a164a748c5370bd1079eb6e8e9703da079c7484e979d2e077c75256dd9b82372c0f08dbeab37566c18956db82fa4abab6cc4b52b892406167810b12015b5e16b8f94a10b36b41c59084a58f1304346828b258d4ade95b815a9d0f3a1c737818d1abd1ed63da91ccadab02a492256d3869a) (ReplayFast.packedGroup 6 0x1bbe3e085490a8e0f7231ec4c107691016038884910821014429863d0e221bbc17293828ddf212443a842909ea469c424840510a618f443a842900e221041738857106a13d441b85ed107220f434182df24ae133c37788231062471c92a483988524bbcaf78846906f01c442082e3002e007405e87f584361f3e3888533002e0b0c9789657051a061231ec875085201c4420801d002e211431e8835017a59543e487cb22da1f3c267933d1072529c42b8abb2dae57b441e47cfa34a48a442b463d80e2210443a8ee910ae211421484f50a321f248c9863d2e46212a31ec4bf2e7a521c41e440590ea2124214807110820cf429c852b0c42114c2f085c9210609a442b82e70da22114202884b1dde05642809628880b0cf419f9125068a1f3c42387fb09820ebc2c185a90c7a088c41b426989ea328a112c225080a09a443a87f5108a13dc41a8831270a1f543ca889d245258ac42b489d89ee20c49c287c910a64c6c44e47f5844a101441a826910ea14e429982e710ae1fd441e828919ae187c42985f500b20b0c76b4cd78e224bc23fac2df23ee208c8a28830880b09a4112833d106212e420288452b261f2c2ca816b109612fc27f87f52385101641884b92b261f243e591930b2a101441e9487113b259442b44058a2203c444e816b08092e7e38892cc8feb0b0cb9f458782320b0c0a9812c89870a0407c4269844a01c44204225a8de335c0388225104e242a112c87500e2335c48c84311d2621ac134891d044a1ebcaf94225a1121714281836d124a10c418584b9105a0cf419b9483098614543e487cd0f9e464c90f87fb173e1fd431d94710cfe161c0ed8224924b17b42fa892512393a4e66b80711d2624225cfc5f5173d3a4e7498cd700e221ac25c946f104e242c61393d50f9a47848b580e50f42224a749ccd700e221ac25c88ed28de209c4858c2723c64f5266bce9312ca335a7d0c589240d335e43a833d068214e429995a128de4224413850319ae187c2e283ef00b2030c21288ab112e229c44c85f506da4f543fb87c90c761ebc8c98221275e222c16594ee9dd31a243858ee89d27054466bd5e928e12596368850f0682118408992c292bf0b1c0ec495782a64b32494c4bd27691f4e168929c8bff03c4b4c4585860e02a410c423d8182085a082c2eb2d6501c603885ff052214f401081051062214442b84b90b0a09c4144828d047a20f441b822f0fa620d408582d921611f4e38682f302a6536c4298331058e3f2c10f88388b0b01c42ff810510ae20c443a85851072214425c94db10a617ae218834f0f9645b4ad745858e1a0b1c4a1410580e217fc43a81570b0a220c4b684b90bd613dc3e982c728ea0cb438882cb12e210c428a87cb22da04149a88954820b0b1c0ab96a3168e22ac08291748fa714f414885390dae055c29588e928e217a44aa85cf11d20a4429c801d03b2335c47c8e928bd70a4429c853d004200742958271051208f4482822f0bd6076447494710bd23e822f5c88302ae003c01082c7225246fc08688aa8b0b1a24386850f02ae003c01082f128f60ccc14496f1097e0382134c70d02ae0bc4a3882c7066101c62ff826910ea24b4422893512ae24842168071211217141dfc6c909ee58bc9ea4225877e17c42f9862b0bd648843b4805704490efe216836d29061fd41df85890b0a1f4a038c269125a248c27a8875077a255c490842d10de141c19e86c900e2225c08592550f9645b4a4989292be251b2038c9570d124714038826911e20a44010853d047a248c43a892d124210b429c852b1262178422785c9045e409a4abc26910de24b425c88750eda24c421884f70a2a1f2c8b6882726a2248a413c33d0682140ca3045ff84d20a4436585ff125a21bc42284b912ae225c3d088f10d060b6c44b892d0dca21d4007801723e6209c49184f526f624c43b6893d12bd209e2888461104d256e3e494fc92af09a42ff886f12b224b22ffc875001e008400e80170bfe256c4ab8f1f12ca055ca3d888f0512531c19982c70e2251c427b88a727e6226a78fc83d05d620d24b2c00f0042007400b82ef05d2223a4abc77d12ad257e27a921292b717fc428947b114517fe4ab810b01ca17fc932895911f917fe14482dd12ae0a4429c801d12b22144a6382e9058e07642ff88e092b30b74b6349578dca14e4299883112ae187c388947b10b64654433828905d225624abc95710ce4654a3d885a92af21d414482e912ae17d443f871112b3055c1994957a97a216c16e887b05d20a2436586eb20fe207438894c722da21fc16395af10c5250e178832e924b1a2438693468bff17fc7978f1f03be377a47cc34108c2227e09190fc90ef10c4501454d8e1a5ad2134c2690a9a21ea413c50328c91f8633a91788eef09e4111831088071f443bb831308fe564c3e487cb0f02100a3bbc4f70d920b3c08591cb22d21cfc3c18403a2da0a5c12091ac84d3100c2a6887510b6042c36484f7234a220c34487770f9209a487390a510cd1dde9eb87e10a3109a618182688807153443a84030a221b2427b877710ce03c444e8877104e1f2c8b686df0b8a236444f887e8eef13dc36486890eee21dc41387cb22da1b7c2e2889f00e221fa44fc33d06824d44a348872904f4f5c89287e190e21094218930f10fd1dde19e946d0cd646b43eb8777102d)) (q (ReplayFast.packedGroup 6 0x25e2e4907a80ab054403880052d9a2452002c405000a015491d8096820f0bfc9ad409780e25c4448e405590ea0894202800500aa13d403881070212025c2fa89190eda242c9eb87c923260544b6a948711d9025e21484f5077a208404b86ed05aa23b4b9e84c12bde242a084c87500e210a448481090d8e20e2084c1550a22118429985ed0bea2464177871101524d5cb46821b09560a34b584107880a48ec0024097885213d423e84890a2a4a0c920405580e248ec4864005880a08940388875000a015404b8953121a10c408389550212248c09887c915765c1447a4131869e12e4439410988624c6c340410790ea254c2188071121a1a2417381bf124617b43fb9451294e235a04bc225080a001402a807110ea041c18b83710a7214ac2f085c9105a10a427a83bd067a0cdc28c83df0f921f2c3d5916d07ba00b40988909068e17b42f885f3012e133c084933d0db2022433590f128da19b4488409788520ef427a85190f961eac1ee916d0f92439c4168337214a23b4aaf886b0d8a03943ef86d90266116c22e8553012e569a098c7af0d12141c178870d124a1c0c83e935f0d8a04c42684371844a10140028317020e1a2443a805505ce06fc2f685c9085213d419e833f0a3257bc3fb87c90f9a18ec31b87af23c2160c93f848b08f60d1c437892109820ed40288067020206ac45b43478b9210a43fb8637077a13d428c87cb0f560f742a483df005a1f243d7927f06e24d7c04a863b2bde48b411185910fc61c9c0444317820e21d40388919085213d428c87cb0b2a1a240df922710fe118400e8113143614040b58962820f21d402a80710a7214cc30f8107123225c443f8317126210a427a85070972039492a87c921ce464cb8288ff05be427c34181390992133c99887be862f10a427a82d70a322e743e496251576024c47f887f062e49644614317850a0c5c10e95eb11c5041e29c85330c3e21d402a8071020e0e44b9a842909ea0cf419f85192bde1f241a3931b071d0d1e21484f50a321f243d7935f012657bc19e833f121224d44908abb098223c41a385cd2bd6014a1c8c52b0a72178443a85f5126a10a419e833f0e2617248478f03089e0314260900b076a088c2d488c4820f041cb9a85c900e2247416181571da90e3e4a385c909820d1e84687f71dfe18dc0628ba4820f09a443a405580e2224c44d887500aa041c98888aa820f09a4453405580aa14e42998875113617b430f850f0d1210a4af7889909825bc202ac5390a66229c43a889b085213d4038889300aa225c08383470bda187c37d883710b649543fb87c9293618ec3d7888b04464d7c0e59503110d0d1eabf87c0820f229c038889310ea2d243e04055914e21d4038889305ce1f02002c405044a01c443a800f0042007400b876d1946001444d88931132261425b88ab29fa1f243e587af232645b49f4809300aa223caf5888b0d8e4cf202ac98511560154a43889680ab0b8c3fa400590ea01c411284050eda24f4651889d0a0e1d044598985000a01544908923126a23c41b684b701d20b7c34194fd0f92439c3df84c924ad015611284050eda24f402a8955128e241427a84b70a2a1f348f093231105015611284050eda24f4310887500aa041c49c88f309ea4a42083c76d127a4f543e48abb10cd015616b85f70bf20cdc25c80e5215e513c8a2960f069e23d441588f310461f243e587cd077a13d41b694c12c4a22bc3d5921f0cfe025c083839100ae0152002c9850eda188424384b901ca256c00283ff069e1f241fe962480ab1bbc02a838f068e59321ffc955128e53f41b687c921ce1ebc3f883fd81264962002c0e5000a25544a388c509ea015c142909c800b039425c83370bf217dc16b944f069e1fa48a2960f0f921f2c3e688232c4a22bc3d5921f2982024c04b809507fe0ff426381070cfe235445d88b910521bbc1c88055000a0d1c1c748d5850a040418b8057043a57ac46a495b81ca12e400780171242248c1b684f529fa1f243e690e70f5e487c3f8809324b222dc0368057240e4274438c1ab034a35aa243c86f130a1db4007801710e2220c9ea82d70f92121c17a809324b257ac42f806d10c60874afb8ff11fd6193c6b848b38eda2434485890909ea12dca7e87c90f9a464c90f91e112b624742fc85f725f623b443582d7096e20b4310833701ca530433f839100a2015c4a488b292b71db448584b72e1623b4991886a8e83536c388876d12b61d04485495b8e22141c1b684b719ae243448e94fd0f92439c3d793e9012621ac072895b05960ba491188ed09921a0c3df495b8a72007410c895f26d122763b6895b130a404c44e8ee906da12dcaf788732b26039417187c921ce1ebc74987f09dd31db449c84f505c621c492a87c90f5e4d7c749c0930fe9227644e8939128e248427a8e930a312276af7889d1dd2248a809c76d2025328e3b6893d00e221d42f6895b1946404e44d95ef1131328e3b68ca3127217b449e8071113a3ba466b89229dd34f54749d6d70f91328e3b6893d10ea328c66bc7110e81328e2f6876d09ea328c490961110dd328eb2a87c90f9a1ebc8f0929924fe21c423d96fc92b7243448584b725321ebc4ad4405844a10124c2c6890e16592a44ec90d2452255241cc4f5077a20844c286e70f9211f428a48378b92226a3e0c2691155) (q (ReplayFast.packedGroup 6 0x375e7e28f3b03d640526e5d29307712e965d2848b1cfe07a46e54ba59cde57e46e0487b90f62e92692c68d23b209b268dc415127934360ee81e91bf9342e7318f38974b2e9468581ef1e2d342e6eb81e51be533e667c8cb31a1607ac68d823f1a49342e686823f1a1533e6a208e6d19c733e40f68ce29cdb08fc0f78d1a9cc73eac0f18e0e9c7b402c717c1ef1c1d37566ea8e0299cb09046724dfb9bda3ce40ef8f269beb07b47a64de78a4e14a492981d89bbf3dd47dc81df1c39375671781eb1bbd361e7bb81eb03d238f26c0d00b06523a926bec25505691a4e30c8693037d35c634496c297072e0c3f791f097073afc757823f1ce92dd65ba85c9170526d64da8437135d35ae73d8ec5047e3ad26a8d0331ea2354412287ef20a535468198f51047e4062682c6890e05340e27f84bf238533de67b81a303523cca67bcfd3033e3d2a679c4f726a210dc9504cd785b64dba651c4f72c4d324e25f924697ef1b4415f4ba590f63cd47d481e31c112e7618a878b0f2628768c991c72e5923de13988f6942b5a7c73982431d9527fe11f82411ef50ade15b953092e30494850496992d225c47e4823f1e6d25c612282411e5125a67eb8f2b04863f124b2c10b059e1f44189496381e20c0494a4961893a432c8e8495f8e224acc96886c092b70c9c1928eaa90430bfc41049558a9e00b419c408b81161c824a9c54b034e42623a9c19b004a1d4a4a8d65f0d71251e27f9142876313041d8493d800a4e2430f49358d9a1b3c8ae939292633d8c11f9024924b54d441b492382c2058c10a43379d3a0cdc74d4921886e24764ff9350923345c447f49118b92316a485c4bf1215243625d95c49217156c33c86b8921358bc28a48af84ee22ba143c2872a2124160858c9291eb0a2447691f891e75754329855b8aba156c8e148f1a02e0c9481048ed8ab61b02471c54302fe543a46ac4b50ee923360b8828b2a1d2316ace85e6918703c4054814e91833e4c7ed81891ea122ee232927c917309fc7e648b789f645e2459d10704d905eea2c817a915f08bc80847438d960b4418991650e861e4a455c3a11199229e8828226913b189c2d683db0ba111860b1846308c216e4901489b8312226a3c4c19527f91d860ca957327f917ee24e849f0406081c13645b18b62503c31585670ec21e242fd489b832a33ca3cfc79f0e5a024244cc0332c09163e2a5818f0ad6163a44bc62d044d220e2b78882910f117c23296e68eab0e2c3aa488388c611842ac92ce90ff00dc02d475989225412045c72701151cc63ac8731013121ee43d81e903da077c791487b83c2379c0ee8dfa83c307840f58dd490eb07a40f68cf690e70914816446d896a11b2437c55f2cbd219e22f94f090b758943e446ff894e1bfc20d4839871239b241bc9d5203d0abe1c092b0855b0abc156482da8ba0d3a415cdf510563cac0ef8f1a905707a40f18fa2905339dc737830d1ce5208608c92ca9013059c5bf47f985ae2e723fac4ab2d611fc6368956a8eab00a43aa477b85b21dea3f1c2cf2415134601784d08fc311246fc414b85e6052a053c05f014d1f7e0f496808f9f209cad243518aae0d423e0c5b32dc51e76129879c8f7f01446a8441789c6105a3bfc1f32b9d170e04285c28edb13fc4044741a5d2001239cca1d1a091bc687490f88ddf034caec46ed89761ce236cc15101991a06ac789888cff03a43bf466d823a436a31bc4fb256917e625b95f48bef12e490045f58d2e45fa2f9c2d71a050d4601783508be31494298868b0b361736b77867a8b2305fc13645538da64a22299c5030a020da2268c55726da056a264c5512131036e15280db21d9122e0f581ed1b790666743848b033239aa245c19303225bda244c48909163cc40ca8f6a8917063c0c48ff689133e747c181a11e2106660ce8e8a832f065c0cc90b5035606a46c04199832e35f47bf81ad1f1d065e0cb8199032606546cd4199832e361c0cd8fd2832f06440cc81971b21121e24484872cfe06440cc8f3289131224b76819d034a3e12244cf0b1e1206ac78944878312063cb8e445d8a2213bc24f814888b716e489a4405885228521ffc5370a4e19ea1fed3bd130d0f7e0b18009003a01fc1dc43918aa24fd21c7cef906e30dc4313862b1ded0dc675286231d450d1e84c851d28090cde11f8e6e862f1b0c2558edc844b1874a4a421f860e187405d8bf7292a1bc4971415588621fdc9164097a6d608d4758407188c2519202ac4fb0fc100160028071122a01544b682fd000a01c448a805512da0b9c496868910ea4e04952870b0bda25a4368850f068211840898965294613bc4a888e10a0210ac4b0949b0ff245b433a94cc80ab001402a88a300e2245429c801d0a6614ac00b86e502aa24b41618225062e25a430f8337012e0d1c05e95a1298625442f082890b9223f416f907a812f25a429c852b043e214447e95a105be25442f08096868f398c16f88fd051251cc4284337800a0554496807105c6245218bc00502aa24b4038891505c600140aa892d0e2201c448a82c326d22142112c00502aa24b403889150586015443a801d002e17b42fa89690e220b8c3e79369017a086a10fc9690a7214ac04995eb24b223842f188c10b96087c8034155800a0154451887b02630394084c2812c5652bc3c7847d2bc10156002805510a1) (ReplayFast.packedGroup 6 0x1b447e94953804e254a4aac3db12a9230e18088c288b707cc22d47df8a961f7a20bc4dd082d180630386010c1a00142a1436fa1d24f7219dc33b06dd15c62928570a027404c97646519dd219428fdc70b23f51bbe36886eea4cb058c9db5255859608621e4c6970791494e88d83b6a1f31814b1090f88d232a0c1678a3a8793129c34883c8a49757549a15241860e24d28b5c34d22d548b625d80fca15b05c49708031037122f685688bca44f2d2450d957ea4431a5411244838906429a879c44b21e5121687390a7090a45a2209c4130959423e295853d211d16163078584a43b47243844b3f867e0d0454f4935926a2cfa90cc35307e1120e24185089dcb0a2c32e4eb19dca39dc1218eb09f1f32447c78c72a4270a042fb520b853a440a903c4bf0cf2167435c5189896e489287cc60523113dfe0728f7e84f343e413c5203aa5623fa900c30915e241528f9c6770cf247528f2c5190bf210dcaef8a76a3ab2bbc0df51d388be5c7a8d3c689044945fe8c089d6a2d7046417d916aa2f7440c8bcd1c115dd45be3069452a2d74bdc94a515d88be1db427f90cf2d91438e22390e28d0b1a2c8e890cf0d0944de34684bf0516517a459c68d097e117c145912d11654496142954ea21f117caea9100a20b064c7cc50fd895647640d986b8a1f309ec1428b548c77172431d50e38b46568a86dc16102c6084a338c4490ce142d687f85e2a16300149c850a78a0e4a7a852c27f2af9427ea6f967aa13b1a2c34394dea11f18141a093050009420e24c84ab0d7141ee2d184c121c5412e14592b2a0632f2c816c21d1701409e2bc90d0974309fc1894355a0160fc41f983551741407e05d9634a02b046417d9318a02705840dc417ba1ce464c0bd417982f206ea805c5df27fd0c3e10e830e9fd74154186903c9fcf1e041494dcb80ca06f2383c28123d50536183814d26d600146e5414d860e089405d84ab02991c16383870509565a9a7edc30704313f4e17f8119057d162e2b3858a9f9309cc537427984f229ba7e2d16f2b2509e613c8a4a95df1874002915c861f09e41874775a3924a2a127d0111f1a093c819476f845e1f5c3ba876f08fe11f4b7a43a38aba0e8c5774c27984e30c46138c15184e10bc6124fab885a2a6a7d4c4c10d713e860ba91c8900702ac4014f37885e3cda31dc4370c753e7613d921926453e4e2ee86549f1f4a640a547a59f1e1e3239dcf3700ae1cec3d24f8f8b8a47527c2c68927b24a127c1c4e909d60ae24a1c70d12853dee35d86870cf5322e2b786c099135b344254c878c523f8263fcfe906463f6a484c4f70d92242263ac1572e29318e1688b42988b1bec76b4c1d860635425f7c4d909d20fba5dac20901952dce1958ece8317062c243411d878e047404f9660963f174cb5d4a9f884600124a6c5d7039e07e2426c5dd0ca51fde34487088b3f0d5c9b9414b9f0a2a7c0a58c8b0b3e30743fb8b1f05d62fbc16d8683109a321a3fbc59f183a052c6459423190d167e3fb8c45153e321c2cf8c89163e2d2c5f7814b1916252e16a972a8fef1fdc42548f58e224d623fbc1130fee4f9458f47f78296322c6438a9f215e5c145f7459f8b3e31140ab884a8b3f167c0a58f7a8b3f2fbc0a58c8b190e1fdc62281530b3e2c7a3fbc14b18fd167e8578a9e8297052c58f87f7188a167c1738c1c8b3f2a7c0a58b1f0fee311438686890522321c4a6894b22e22fbc176859f051258543818c630d9a543c2bd91c911ea545c85b801300164c0c14392e716e64fe463a844f00ae447a0a5cf83188a0bcc344870d0e061b3427684d90a9a25344a591cf02a612640a5812d2d82082416391c9176a4f640f34f859f0631124afc5a512bd3e0e6448b1f1f0a322cb88884a991332245f787f71ef73dec6454c898fee31fea958c8a8fef3e0c6448c8718fe2fbc16987f7142230723fbc689190e3e0c64487f7037d31fe6438f8319123e3c60e957f0fef17b430e8c7f08621fdc91694a717693e3e64382cf021645d454f4f83953e321c25c8f8321ce1f24ac94f83a3723e0a7c2cf7b2a562fba7c1d22918393dee7bd8c869eff0a048e54f7b9ef62c7c16b8b43153d3dee7bd8c1d20be212a7bdc2d1153e321c5a1c4b92b261f543ca8b428e6f03c439b4f4d83fa07d4aea951c9e97170c1564f418d8e462c8ea881c917b0b7445e4f378976015c7d04f3585520a9c799c5c309dd0d4695b83509e5314ec296910e883f054420f47978f2e0a041398a3e8f2f2d3c13b8a42899b12e490e441f8c2202ac222841f0f2e13ac2664f23800a143497c4f1789b60af26eccf5b1fce07a471548739e2e37640f588729e2f08fc1208dea93ff27fc80b8f43048a40c26eccdd91e5207b47a04f13a2063af24ffc9ff1e9e090c8254f0b807215ac9b24ef9892a125c2c0475387161d4a0c8c6050429062e0c88ef9285a062c7ec8f0983123e420c5c18b2e4d06467a78f39035206446bc942d1e293bfe77c8f4f1e7206a46bc4ef99df236740ce8d929df3068c95e4ef79f7a555c7f44ee9867e0d0420d80049d5f3f3470c81ed20713a4e19f8341000a11149354e8b845e5bca5dfc4952c392ece3028658975b181432941dd9e8a3ed40ee8fcc97572eac5df8bb308662eb2302c611000a1812743c19f200939b629886972959398e1c18dfdac023aaa6f9d0e91205)))) (q (q (ReplayFast.packedGroup 6 0x38b46d485690eb6419422b864b0c4241ac0d68f5d27921d2e3a587de8ecb06b467a8fbd004a0e2c2a4940d1e161f9c7cc87230f320804730475b9c5a20e482d86038ac242e223bc477086e53222b4ce2d1b523fa40b6906f03da15a43108f5d033e1d2c1c84593870e164a2d3c0910fda5aaa2c9c3d70a924fda2c7c1db0bcd15a622b906507b211de506843913f509f61ec83d720de5b7c82d415f82be1c92115c3d907b641941d0905a844f1a8cb5741f9841239820e0c5c503f105b611392850f4a089c0e0822b05d627d40b6827d1fd255e44e2427d85ee577480a81cb0da63fa415a8feb04aa550c0c8416d9906092c310818702e23e6413e83810b4e41ac2b5816d0eb61f1c2c78f5c84fb114492d906484571e9411381c112ae27d417d90552176288416a89d6844f07043d28b7321763fa4115822705ea4154aee8feb051609f416b896d170240c499281cb294607e42ed91991f3109f617a8feb159208749928add1f32072c6be4227845609f4113903d04f30a047e442278c423fa413c8187044e42ec382827106261e2c23b856915762fc453780e52a9915a6647955517f9123e25a96fc88ef2e3455d8bca844f0a440ed81cb044e38b47de876502bf1d740af427da1762cdca958aec84572c2c115827d16ce5c6c24c829484fb1a3417a8113151a24b44958fe925e24c947cc817f04aa11dc15c8b4d12161b14b6c8c5484572a3485d8c5d1fd2188469a8d3917c203a4341827d030e1694115906b0ed21f942c984bb0c06123c7ae85690a96163213ecbe1151a2d9c13e921aa5e340f41418a8c96e707043d2931b25e242ec1719055133e595c4eb82df14411e960e0931725f11c16aa98c5d05be2f821eac3070c1e1c120e0c1c1250a07041ea89570f4a0c0482a89f513ce0b4451047a587aa07045b98edb02a61e9213cc27924350f560e088d907a9496e5058a13084e2802640d69320d5319682d925b1c59228e6328c6d086a32021eac8a307aa4a140e048a38382228c942c1511db545fe21a8a0a9147469c4ab969b11462dce4c389e714421b2c8bf48a3ad361e966048be1151a1df462e43d5943e114c8329497141507061ea8b7303811d9e4ef8057135107063d281c10ece551482a8fe9114634dc960928516bd4b062d292af85164b52942cbd9149534de69b903d033a3d72451ca8d11460a2c94292b29147551482a8b671a6e0a0c81e41c19db64bc4451955d03811d0655095ff153107063a086890f4a46c430792f50d8a0b2c0e0831325821e344898c1f22da5b1427e86df0b8a4d4a0e0c60f0e8209c413c85a525664abc9a986590abe03140e091c8a583042c8e591a301d229ba451d55d24021e965858afd146e1e943b38b3705a23fa482a930d050a34dc81e47a5964255743448afd1142228c5858aed2362183c166827b0d8a5b1418984fd0f4a4d4a942c66b188e302462e944b101613f489f5201981245c45f04767a4021d9c5854d3784b24c947cc4b73a6622dcc76d81572582549c95b9305250a46544eb4b7395fa2cdc51b8b73065e0ba469b4b7385122dcc16d8aeca663536c1ea532583123d723b3c3090ece41521d4c4b507514c36564828b050240f2982ca7f04ee2f52942cab704ee2ff269bc77d15d9244633a907287ab3b6c48883d51a6e4a1476d52f98bce4b84837528582ae287c0ab89e702ae34d450584fd0b924d44837880b255a1a2494293d90ac251f482d83d320c90f5676d83d512232bf451b93050d9241bc97c96d9165d0f561ea8d37261a244453f8ab5059e4d4482a880b21ce0c0ca84491192222f6461849118b9241bc4888689250a157c2b093d920b651b4260953f18554c3660f8aa1059e468c82a827b06062fc2488d351261a46e21eacb0b1a6e34d46238c5b1812244427e935120de202c34492ad250a158471683d520b54c7627e9662a56b4ad44be5311a63a4c44b9b8c5ea5d34ba462582cf18414c765868b3905a22bfa988c2d705ba302a974c2d705ba300a69bcd3726224ba498dc1571db54ba62e2931b13ce28844cf92e914154c6e64f8c8d18622cd427e944b2dfd4c469888d36a633042caad5311a0de539c9705305966a17245904d379a6e4bc60ac8eda9a6f4bc49828e2d266a416c0168edb0bce3fa471681db1a6e34ec08f8127220243fca9b855909de41ac0fa8f5d010a0f3c3ef930f815a1d3ca0e8e60a1eb43d4a0753059db64be6a808d3b0a02047c887953508e24c9a488c911188d4bc683781fd25c34b845e485c9176d44ce2949132a5db170436b52e9a6a2512c40552e7878a43acb5b8f82a5c707a473a52e18b96173c64652d188e643fa967d5d521694b3636396d89d23064c78a4df583d237d22f2c1db0bc91a5e2948e908b231a5c2c84aa38b96173c55152cb9b7a373c0f382430546370a2f2ce271f4a57542f252c3a2e230ca95bd2b716e72dcc95ec32129e94ade75f903d064640ca95ac9ab00ae27b21f6c3c307d92dce5b99054a5631c44b8d52a185de4d7294fc711065d4a767e681e91e894a6628b94eca51302b457c52838cd6154a93fd2b103f949f674282431d79496e1ed906e919f05d40c84401885e0db4467925b080119463858650a1fb3ba49d14dab893243f20f2c1e51b5507860f681e0a4d71354b7547f5893e1fd2933c2052689423e19f908e9fa7) (ReplayFast.packedGroup 6 0x33b468781e919711bfe20d86ff06f24b6a3cfcc3d084e313a1eccb3d07b11d162608744845308a42c043fb8abe5ae20f1c03107f506360c681e31f0106a60d48fe11f9a06bc6c441f983f23cb46c481a71fc11e6e17889348f3301b43b5c03f101d06360f1818d1e591da626c910a8ecb140cada475b8a06450a0e3c53d06822bbc0e3474b8e9641641c68da0867301dc19c474b870e0e246d2458d8ad6152c2c6937d27e10d6e22f835a8e7b081c49a418d831a3622397c011001201b2396c67722751c6e33a884a8e2f14c4b6045f18be21aea2e8cbe125fe31522e6c0e52d0516be4e692ff12f916b66148b068b4f1444b69456d869a434a2abc34d029d02461459238811b145c1354001811a000404845518d1a0a3a2a7c07f017a0cfc884452198ae4bfc54744c9a1aa4fe21fdd0d500d10f662c092da821f043c07043478d764a2c34486cd0b990cfe02280bc8453125435c4141828205620d5c75d0ad906a60d58da5035240da0d5c1ad0356365a113c5750d6e089a0fcc1f91ade06b47ab41f98342067c6d241e3ae52067c0c48d7e838f0cfc54f419d87020d92014c38b0051026e0b190cf207502660f1802b223101ee9e48f5d1fd201ec835809907a2132203dcf5d03f201ec04d819583b61f0204dcfe901320f640fc807b032a3e640c483d101363ef4716802b01221ca4392874d0eba426428f948a832b18fc2b785590b6605840da90cd041e155a04dc07b1fd202641e88e2d00560244394874d0e2e082473082031f3206241a3407ba7923fa404c83d11eba15447ae819520ca3fa4838862d0a9e398403d81c71f3101ee0ca90651fd23d742a78e6120e218b41ec942d013601ec10c819d04b240f204dd0711fd239840ca906507f618b404c83d103fe41547168075011a1c94878872f0f8a1dac04d852105ae08a22a7c19520ca3fa4838862d01320f442a78f99031238b401588a70121153e838809907a208047de8e2d0056023e03b90f5011d06560fc80991c5a0f9c82d83d91fd24f240ca87290e9a153a0cac5a720e207e404c93c91c5a0f9c82d802d07a2445c0478e6100ee06522d3c1f901324f247ae8e2d07ce416c01683d91fd20f442a787490e9e1d5c8789117011e398400180771f7a08047cc818927dd06561048fbc82df06540b74551a0d61326716802b22961f7a0fcd06f1fd207e483286331eba07ac2a8809907a238b401580910b4e1ca439690710e9a1c6c4ce85d1031216bc2648f9883f341bc7f48f5d01320f4471681f91f321cf4835863103421fac2d685af20e213261018fbc83f300ac7f481eb0aa202641e8818909921d243a787510eba43c438d973303f11cf61ec83ad008206d46ba41f9a22e509c0fc408b804a01d404587988aaf42fc28ec20d12790f666d48fe901320f447ae8027033e1cf471693c907b2416c04883e70e521c9487890650e9a1c5c3ae876b27ea147428f889720e2155c10482031cc250147cc473d9b523fa47ae819f004e02641e8906f03d613243a790f1012238b2398c027283e254a03dcfe91f7a3bdc03d47159f8e02da014c0290a9221fc9b1940c880b1814a71426184c212b2115c405141902667ae93c90456416c38a93cb20d638b404c83a120ca3fa40d086350e951c567168da9004a08ac82d809907023d747f493c9033e1c547ae90990aaa2004839472ba22e558443f47158e9e43c439180890c07000c02d4557a7d63ef213ec0750b2507e683881f91f7908ae13e8e2d005a02641c08f5d0aae08ac8378fe927920e4483283ad20d61f7c0d0874f0ea243c43e39117281a398483880c10ad3190c9b04391805a0f5c9648090867300b4877833884573d740168381045625540f7879e84fb02641c08da91c5a3fa40168f5d2792067c0ad84430e9e000c395416d87ae4fda04cce2d1fd202640b6905b00664f2c7ae93c920d600ac3ef874f21e2445c13e8e6120ca030488e403b80ea1e2401d873082db0e44310816d1c5a00b404c8fe91eba4f242ab854f0e9e1d4487887c704fa4194325864320d641c40d085670b19153e7ae815b0fbe06740c4906b207a3e64a1682550d5a4c9a1c8c16d013238b40168fe91eba4f241c8874f21e2445c730827d27c2419213ec27d01210e460ad87df030e06248358f990ab21cf20b6c16d20ca38b404c81fd0722031476d4391a0de0f6c7f481ed137d05b6716906f07b6153c7f481ed005a18cc2d3907102da38b47f4906f03da07f43088baa82db07f45dc40998132416c3018da91fd2026482d8f5d033e4f2419e85691c5a009483783910e9e43c488b80891cc201dc7de953b02c600d406e9390813305b48328da91fd238b404c906f0e2a1884325864320d61d94838471582da41942b4844f1c5a36a40128fe91eba4f240cf8557261e42621ecce2d004a3fa47ae93c9033e155c9df80908133419401281ed0a9e0f6c04887290e4a1cb43cd872f0e361c5444e906b20e2191422783f9082a398401b8075013105b62b48e2d1b523fa40b68425019603440ab81510eb61da482d8f5d033e180c7ae8621084a38b4837865707b21fac10485af1f791da631084251fd20e241eb8c3716222a4cb328be70ed21e9483581ad1d2e46ca3d2c939126e18fc2d296c516da31a469b82d720a91da67f486572352083c8828b6c8eb702b463345699fd2)) (q (ReplayFast.packedGroup 6 0xb1c138832105de2ae4341920d05b608bc9bb881f08fe479a177c2ef2d46054c7f18fab131509a6b5187bd04d212e4810883f10821f2c2ca816b2dca212a134c10d2d46054c3de8a8114f21bb45418269269e29ea376c2c702a60c86086870d24be04b2053c0a706560b1c03d40a7a31a0cc414487bd22060b1c13880a711fe1bb41904331858e49ac14682890a1e1a24386833121f256c493a87c50e8a0332376d2232cb62bfc3be8b38864328e454091af06424d22053c2c7257a21ac8c682c724d60a3414487bd04e20cc438686a10d6a1acc05386ed2cb6549c5ea933f17ea230469592f08ddb2b8c99f8aeb258a1f140fc40a7a206029c973952d15fa245461991f7103a16540b58c2b01be03749c892c51139029e881952d014e09c4b2d822f0efa1c6480e8589258a2c6a053c2712cb6039c935889316021bb403e8af704d22be4053933924651bb613887c515ea031c02b858908721bb4944486ba31a0b1c3de952d257a0a24881926b051a0cc438686a10d6a21ac5398a6f1452299436382dd22a234ac4608a6d25e35abc06f969101ba50c2435c86b146e4d2453f486b90d64d2451d822f05b64062435c4f7145621ac54182df0d8e1a0c7a093cf0b9229dc03e8a78a5b7440c8d75223966a30c48ca8c9ea31b0a243de918d25e24c1496d89d709ee12e491287c921ce264491189caa5b71ef4163828906424c14138910325b646bc4f3530592f225cc97cc97b232a262a978c2f1231b0b1c3de8289231a440c69952e78efa4d2459b52dbacb6268c3be8992a447042c87d9222a59f4bfc61552c996be596c55f52c58a0254b43e784bd1e9901f6281844900f940864f480b713c12306b478327118135968b88a249abf440c8104d5d9abe35946ae81ad1cf93a4601a927e9b07360c96296951d21360e9628d790312360a962cd932d2a3ce252ac3e703f91ef614480ce8e3b52ec2fb4719897213dc599816b0f7a165438e87cb14aa14540288718a527018c02f8517004608c41374d659abe06840cf8d64a50b0164af4525b847220da91ec4b901ca48f49c25155897203948aa9384838f001405681c6a49f083c13245918b22573291cc5b30c3d0d561a98ee30ce2112433b835485830b8c160522fae721c220e3c52b038d48aea748738a43b0bdcaee521b8d66146a8ffc69f245d47ae863932ca3674f0475e51a983761a9441b4ffb8c463fea87cd5b1018d436e345924e865f0cac0e142c185820cba4a3c45f128d3eae4c080bb04d2260a69bc5a9051d2aae55584311f552aae555843915290c5e0ba820324390aee18b8d3705751476307851c8b1b063c2c64951878e4b9a113c1b3044d17c62cd85f0811f077c04748a7893a25423f6c7ed114d00a60d680288ce3130433847e78d0e1f9a396c6870e591fd625287f4a11f1504847473ba1b643e2342c49d0d0912160858484897712ec39d4739967e1ce24afc28d12bd2546248895092c3128c4b0428785d20a1a818c86f2db93dde37186be9c7b02ec00292928dab1b549624e2f9f4a54bc7134df9886627b23fcc2d70ff12e8e5d1920c9b0f11346fc95bc97c7464c5f14d819eee361c7178d8083db07b48184dfb9b0e38f47bb4d0d943a598a685cd0b1a1a37ea8ccc44b0cae19642cb8b1ea32f12c44254a1d9016287440a5185945e4a345194df9889a37e23fcc78b0ff2439c8c984c7098a516a8a5c4b904f647acac9512fa34230b288cc29708fe0904a724fc589ee3f12882c4bf0d712bc657891050009200eb8384a91005442e25f912f1a050cee18285fe80f301e419d48f3adc23c0a387c60f05e2248c387860f26020bc497a893509b223ca884c5b3080d441630e9558a1eb28e457f933f166143c6a5a831886930d241b0865a88d313f41a284b30cea48ac2344af1860624d22f9caf10be527ee27d89faa1df1e54b2050bb808201b282cc6cb0531415e0e683caa06307bc7974fc98d1643427e3c6672a693ef6a1982189f533ea400b89bc9f5326f43f28007002a00f42b6439da65e0e741bf4f3380624c82785ca911d2f09dc5f248d589f619d446a4da583fe08047f14da38246443a6afcd5f1d46069c7374da1958250645ab4d7f89fa3d026bec77d17bd2c3e4ca884b2b1a25f22f9c5f3161e2f9269cc45f259d2b9660696d88be717cc5724d3784124dd245ec8bd24e52b96a098ae49a6b0b4c074954a826b172c11095fb026a131caa447ab8f5645b48ff4ced85523cca65cd563230a466a64ac16b1095320e335967698cf090c75c82a303cd2f9e2e4931c977314bc29886d6953f13ec54f4bab85fa2fda5b9c1db05912db608686d105fe0c5c22e84171fc52aee0499652953f1b1cb164a0da67e27aa4fdc4fd0295255e01381a7071a50a44a9495580ee1cc2407c43713dd1d2e3a5880e926f149449b426184be0982479c49711e524e61fd91d1232d08ae1158a1e926f14bc2f4479f8f3e10cc2148c388a3b15ec0b0861d0a3924b624a84a727b11cf630e800502c61cf2453cc6718f232342138c9491474cec47f489d8f8a031a44bc6891f51036606c82349073565c9bc480fa0ba368c1c590568fdb4f9c45147eb80de544c2608033075d1f9e25f86770d710e1607583848fcb004498547c5806235d49ef90d50026010c1ad84e12251103e20785c28f832d1c018810e8f4b) (q (ReplayFast.packedGroup 6 0x3a143548e72915b22b446e8053051251cc42548dd94ba12e4ac987d50f2a1974b158bc691b71afca1c8382915b19745e394231729197632e8053115a2e2c63a884a915b197402982e7172a1c34125822f24863c4a32ec65d171613dc16980e911ba236c13993130626472caa584af08fa1e2c3c68793099e17143bc916d238e094436e9655045a19ac8fd8bc5115a10c40a5884b0eca2ef232ec65d172a0b3cb638a5c8cbb13dcac88bc52afe0be446e88db0c3a18545de84312caa1f543ca933307060a2c32e817114ba08cc140923d0dc655a248ac915123926d61cb83a5095925b63898f268307060caa3495bad16403484b8635212118964a18ff7200218948014943928618bc314900692873fec7fc491da10e18b43199094922b18ac31a908c91fb342468043c5878a0fca471c05122a923061218e728f830c943e048bd848a3c1a451c289253d1f06193895b1ace06b477e43558a1e34e4aea84ed2212178a163ce851e0607bc6e840bdacea23fa053c44b1f2501c603882c7017a029c388833485e713dc8aa40bd858e02f2134c4ff06a902f603880a7254201c4053833502ae1c3405e96790f82535c45188af05e617bc1348c2b0efa2fd2134c6c7267e09a2179c2f3146d22be55b8c3317fa4cec64d426984d2307a196c16b029502f6b3c8071014e055c19682cb066a1c343e094d7017a228e28084bf1e9902f627b88af117a02f436388c111462bac3be8afa9147238c4518afe91c71b1c13448af915e1b1c46088e30b9223f45368a7d232a28d247ec6c70962518a471d151156123068a8814a8f8301c4a96815700fa2d1c1f684e101aa586c4a691d10f82037c9ca8477273a031c9ef804306b51f060388157014e0cb43e090f8917b12e4b07938501ca03ec3e4805121ce2aec06348af95662a9455c882789625cbc86380b68f7b19dc2a9467186a619c23a3c00b0042035c0464477815a42c221dc10b09ee505a03ec82700f90fb619e91bd00090d7623b8a0122fe287a198c68b1915070621d83ec819f12fc9584071819e01c405382c705d24a7a038c1c1019e0bac4cf80cf03820bac4d080cf00e20d7425c84f7244a1f2c8b687bd03820bac4cc8be7134501c60e0835d0f7a01c205ec331160101c606782eb04963c7c163894d097213dc05394d7244a1f2c2ca82e90d1a59e40b58993109653943b6866b08da3b8c2988071017a187a1aec1c1019e0bac4b940eda9da03b406f835d29d2415a1aec0df253102f63b684bf0d1a19dc35f811f0b56251c333865c80e3140c05e850d06ba047c038435d8eda43a4346846d0cee51b41ae80dd245502f63b684bf0d1a001423685310cee51b435f835d01ba16ac39c817102ee02f40e682148bdf326499f8c3088db43a447142698b920b020e0c1c1019e0b1c05387bd144259e44f382e9253e287ca25880b04d24d445054269838209a43de8a21014e0b1c06782e9253e287cb3c89e705ba1b1ca6b92730e8e209437585ef0bda1cfc3c180e522ce11f445e8a1328961ccc08581db2c2e280418580fb053231fc70f80572a3d09a64c381c18f7a0b1c13481c109ee4e1445786c708d922be27b938513d61b24236d45d0b8a07f20e0c269019e0b1c17081cb29461b1427b938503825172134c4f72cf2588a067c8c1019e09a44eb42c18cea11b2134c0cf09ee09a445787110582264496b89ca915f25e447f84b92b261b1c27b899125ae272c94282ef91fa2742134c0cf0f7a276a067c2ef019e245445788c104d2264a457c915019e0bbc3de82c7014e23045809103115d245646080cf0f7a4c12478d15110950bbe47887bd019e43ec13b82ee91fb1724a2e48f1819e4be43dec2c70f79230616380a72185142e2859319287522767bd86c09127034c256486b8e5a19e484f485f97c6202a223c44724310b0605382c090bb130486d47bd814e250a0d1cf732092068c6d74719818e572c05680048ddb13d4279814a84d31df44c840a7858e029c1348153173d0c7e99f8bf484d309a40538187063e055c16387112bb64da4ad890f9019a00c422687c524fe35d434e946d21a90cc699f8b32863f463418f80a70e220a243de82710662264c4b98991045e23c43be93ab13450cc614480a70f7a09c4a6d930521f60bba179ca7f156e465453742ef85de28844f3877b13ad0bbeb63897b13d65cac4e540a7858e1ef4144828d014e0bbcb51947b13520bcc19888ff16aa2d4425c89b512390cc60a9871909ee12e44da851506421f248c9920d16ea2422179ca4b10be21741fe95392dca2922177c0a704d30a3414482c70f7a09c4134815706620bbc17986ed2cb62d543be8b808ddb2af43be8acc85e728fc5129195149d0bbe9648a4084d30a34144826916aa2b248b88b5e84d30a2414682691352269c25c84f717462414566870d00f509a651f8d651481029e053947b014e5a8c16387bd04d21bb414482ef020a0bcc55a87458efa327a177c28905de1c6447d88fd267e5b945fa471985e61df499d896d12d65b9464d42ef82a60bbc55093510642202c9088ab68ddb09a43de89e684d3029cb5182890f7a09a447f89cb05de12e449089d085df0a244bc4269814e5a8c14482c70f7a09a417784b90dda0bcc66b8a228ddb0bcc25c877d1242283a179c2f30e1a4eac8d742efad460ff413484f702a6) (ReplayFast.packedGroup 6 0x37406f86e5227e598c335948f28da44dc1c19659141207e207dcb9f013a01543cd865d144e12e4055815700a603cc3e691e126462b3c14080f90f9645b444486e50f9e2b5402b8383227e19ac89b40f3ab260152055c79b0cba027402a80ab01c603ec13384b905ca222c444939501e62b3c13b877d01fa2b448f081130f9a2d1c91284f515ad0b963cd865d015603ec133805505ca10ec2fe939501e600fca268335171117f602a83ed1196510c46b443b80aa256446442e581f61e6c32e85012761099e254809d0f36197402a8a2710c621849ca80f3007e29448ca8a5302262d1c52c84f525f64a4425b8425086e295c53085a32c8503ee04e80fb144e099c16b82dd05be014c2fe8a5284cf027407d8a2700aa10ec04e879b0cba03ec51388610f862e8c43180dd01be014c13f8273070629449c8879b0cba1b9402a80cd018e10940338a5727aa1f2c89b916d09ee2b6a07dc09d04ce222405580e305ca03ea14ad1e10f9a564a07dc0550972564c3e691e101f5099e3cd865d01ba037c02a826705ae0b7402982c3119211dc471426780aa2e24133828100a5099e02a82c309ee5b1c46482e504cd02ae02a88c701562b7414a84b901ca583c07dd45501f50a5633f8add0156231c02a87c317460a5421dc2c30876294a14ac05500a609fc139838314a2033421287e3052a294a5d1c0551d9a3b0418e8bae8f8702741388bb72db629443419195295e294c16180528cff2b7405587c3174609c45db8a510cfe08b469986a91db52ede138805505122ebe02987f906252e8e055805523e219ac8bb47c395ba02ac02a84b901ca2e24b0780fb00a20cd613882810506014c1c183350f8647c25cfc4f700a92b7604e8a270156231c02a84f704cf015425c92250f9a4784063826700a23a52055c8c7013a015456e8a270156014c14084f728aa1332055c055013a1e6c32e8add144e12e444580ab173e0b0cad0939515ae13d491287cd23c22e8c1e08ace9747015404e95a115ae13d451e83830506133402b804f15a92e7e04e8add0f3619745138ad10efa2b3c365805509720b2c46380c709ee3f14028866b099a12fc3468289050609b4a1b86be95bb231c02a82d705ba0b7c0298add14a6238e06384f711c52e3614494d695bb17f402a947314e309c4b2d45fdae0a2942055c09d02ca058c44480ab05ae0b7416585fc918f027446382cb05ca05940b1888905ae0b742fec0530bfa2322463c79b0cba037406f80ab08ed0b963cd865d01be037423b40ab813a01544308889215e583c2fb88c704e21a34a4c409d85ca29c43cd865d00aa0b940a88add0972564c3e691e101c603ec07e8051018e03c486b80ab013a0014a558277118d2b761728151025e2b74b9248db82a2043489342e592ee1e6c32e88db171a0b0c17295dd172d2e3646d82eb0f3619745c68b9782a604349a780052dc9236e46d8055097213dcac987cb22da2b6c3cd865d00a60434a36833d006a03745cb80f113762d2c17b81252bba4a525cbc0550972564c3e49193290e1f348f0810d118e0a045a191e901f9236e029805509721e6c32e86e50d960b4425f84f704ce3f143a1867d0cd609c413f88db0d792e36464877d118d028e06f80a295bb0c2c3cd865d10c62184513897701be29748b980a294bf154ca5c8f76938b12c427992250f9a478424741098212289a470d2f300a91e6e5a280548e674dac71e8fe28b0f5a0c32e4109a67e2b4202ac05515ba0424029858717960b9c5cb870d0d12297c46f88e1267e1974280890b0f35161e52f8587171a271402a8add0212014c0ab877d172e0b0cad08bb709fa3d0447a92e08b0f015456e810900a6271463a87331795015652f89c511be23840a8805516960bac5cb933f0592297432e405594be2e345cf80df0cba2e8c5e5877d00aa2e5c2c3805297475c444e24b9f938a054446f88e101462e34b888a5f17961df417d8b96972b486c6c14b8b988a3b6a5c0c2cf01d209cc8a04b758d964b4a5a8c10b24f1161e16181530b0e140428186c70cba0b045cf92e08213297c5a8810917b22e5a5a8c30b025e2d445c64109822604242878a5f01ca04bc46f88e12afe0a04ac88bc90c325a0c5ba865d0706117c28084bf0fe64ccc865855323861e3c2a191e101f20d64ae44109861604bc0848bca96eb297c56e8bd9172e044c07282810616237c470810916a25a0c5e58b8d0cba143c344828b05f2564428084bf02ee34e436881130a1e219c280845f295619b41e3812525c23b225a8c1091796297c56e80e500a6092c13d82d30f6e197418991cb097e1e343c784c7099e45b48f0954b0dba19acb3692e11dc628645d7410980a60424a958b8c82131b1c56e8a5f2db2042432e4733821219749668a5e8213297c07287330212014a56dc66b227d1cce52f873305c20a2416194c313891cce5cb82dd0d1a03944f2944b284208b4399847d15b619dc07e8283050e0e0a56dc289097e20dc8fc8125063a3eba4b2c4f712c9131626384c5052d2b3606f911b22252aee0e9916a94bb435c9ca465d8cba2f0a15dc2ff0575197632e8adb14ba05444254a5d94ba19746448ada94bb197456d8b9510965c4452e8bc71576318c0294abb978e297432e8adb05d61df45c548ad8f161e4c3d791c725d5197632e8bc7115a2e2c8578a5c91bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e403c910a844f0154ac987c921ce1a2438682270cd653947e288c91196133c36292dd0e064d545c282cb24ae2b42113c70d0d12143c25f845f0156481435c91f9064a0a341138e62857b015425c95930f9a478404e965b01fa2b8407382eb1721099e08080ab06160b22084c12307d504060848101131e040405582c300a625dc5b5805482130424080897705fe02ac02a84b92b261f348f082c300a60a044b880e301f9042613381018212040405580550972564c3ea87950f9616541618053013a0a040b583130cba0b2c15e88e911ce2b84051c15101450af605580550972564c3e5859502d6197416180530faa1e541408313059613dc08986d125ee049406e80df099a014438c410182120274080410981560b0c029809d00aa0424280865d09620b7c53186750c260af4ac88a5085bf02ac16185cd00a50426084833506322d2405582c300a6015434482df14a2184c25784b70d7a1ae469b8a56866b027416f8a628633042408986d11e460b7c18c43318516297a16fc055015613dc9c287cd23c20b0c16f43198da2143c05581130d121c2c53082bd0cea1974433946d077600d409280dd01562184161805300aa4aec0df8a5b0bda10c4b2a87c90faa1ebc3ca94832666295c1c180672b950af653080550d1213dc95d81bf14b617b421896550f921f2c3d7916d0dba52a4265928114b2520c04980592e2e295a084c1130cd60af4791810906320cc434481bf10c219ac02a9187231e1972198c1131e4619ac02a84b91f8a513c16592f70cd602ac02a82c300a612e47e2944f0596039434492a5230e161a18cc66b01560b0c02a84f700a602745318713097259949c280e51f8a2e443e49683099e513c873865d059604cc33c867701261cea15ec0ab0586027402a86c5236a3f1425c8a62821319ac05582c300aa13dc0298113013a3c8c8ab8a63097259949c280e505023f145c887c90faa5a0c91e84cf289e1a3487387950cba014416581330632242c33b80930e762f3419094b08203042453140ab81561e6c32e897711b6289c0808055057a2944b6d917114a6567c173822d00a609cc169861323ea0c4a15ec79b0cba140405581010d1225dc46d8a2710c2218c22f805525ba014c15e8a5312ca0b3c1388c1c85db13dc5f942bd8a1e0154089971905f2533a084d711144d0406055809d14c502ae08080ab013a015408489c923060b9c4c78b6b00a50426084809d0156040482f8ae100aa5c645dd94bf0f9a478415e82dfa426014a15eca3d25b20b7a084c0ab0202417c089829100aa12e417c82bd2a460bb408484f10a0248949e8865c8213040405582f90212527433641098202044c02a9719015655fc17c9523169212e450d845f0bf61974138810921450bb634a80550972222c173959100a62b7cac987d50f2a4ccc1c1828b03a642b216fd5a105d6015425c809d15c22eeca5f8109abc21f32080c0550972564c3e5859505be02ac080805302121404981869505da1c3425f82890a9a574c485833121d2185449e41098202014c04e89c902ae2e34055410182022d0c02a410182120b3c07280ab00aa12e4ac987d50f2a1f348f0809d17365c2c5cc8281266604041c1805106430a2cb044109859602ac19a873701560274570970b01560c8456f809d15c21a5402a84b92b2633cca7287cd0faa2b5c335921f0f2a59c44878ad9070610c4145912d15aa0db488581090cb90cd64c780ab013a2724b8580ab00aa5a6c4e082cb01e25a6404989c7086222b449f890f07050c86055809d17362b448e289ba857712e415d40ab866a02aa15dd1e32b2502ae4dc832101560cd415d8b8508765c44567443b97b2014a15dc335064202ac029805505762dac56742bb82a20aea15ec16502c6232436882bc866b02ac029805509724c8c14a8054864302ac0298055097202745c8959300aa12e48f142e3889a5972133c09d139102ae133809d066a02ac5c88321159d02ae13382e3013a02ac5cd8267220608bc6998e8b0d523c4a19ac0ab013a015419a843b120a2e6a21dc26705c50cd6133809d17220b8e3868eda84cf02ac0ab92bf1372055c02a8905137502ae02a84b90156564c3e691e104cd0b7e0b5865c84cf039c02a84b925f902ae04e82e71721027602a8267013a0b8c335833501560b7c53891f081570cd4055809d00aa0b0c27b92d711c242bc529433585c619ac055809d04ce015414484f725ae47c41618a532cb6455414180512c120e0a171c0ab013a099c3cd865d0a02015419a84f725ae294c16193b085bf02ac04e82e304e2294416f92b685c702ac04e826723e24c7c528919505be294c1718fae866b015425c82e58d8e3f12055c09d00aa014c3fc962b015625da170c7f905ae0c4a04ec09d05c1099e04e826705c302ac4c7426784ce014c02a84f725ae1b1c05589bb12ee016416190af270a26fc4dc945d05c2172445189c684cf02ac04e830b02b103ce35687c081570154055815700a603cc3fc82d704ce016407d80530626015452c84f500a61e6c32e86e504e609fc5288383226e287456d42678156055c02980f300aa099c529810b2349099e055815700a603cc16b805501f70a045c440f3813a03ec56b8b9f00aa1e6c32e8a27097202ac0ab805301e61f348f09323159e0a0407c80510f9645b4444888b024a) (ReplayFast.packedGroup 6 0x520fbc1f7061e005219ac2c5066a014a0fbc12f002a00340ee8125024607dc19e924910ca0a04631843d0706240a0fbc01505be0b2400681dd067a13dcb52882f059a1b240b181f70b8a1b7c4059193250e161444044c583ee014a23fc4b90502467a21ec3132b361e2c23f847d09721de485488648623044c188438385960e0c21e88d9112110f616688d92e1622321c1c16302ca044c5fb430f858a0af60298125066900560ee800d002a10ec1c1833d02c60594187853d057a22043858305235e2192187c16509725394335830f1a650cf621e88690972564c3e687d523c21e5407e93230626038c47582cb067910ee0b28539087a596c434438382ca224436488590972318c7e288a90cd61c2c993401583ba0054aee82cb02c60af200ac3832bba0b2c00a88a9243a240c13983130f26471cb288880802b0054140888087db0c04137434f824a3b9a15eca1d09ee598c2e280aa856b287427b82c52cc62e740f0805283cb4a14029401b89ee04d4110847f255100360ee81e5001a20fc00d88eb10d259944a588912e22246a00dc1e5001a077448b84f710d212e491287d50f2a131499982cb11620a2c874400d83ba044c188800d12de006c13882731be60bd4481401b82260c4442a801b247622a200dc11309ee058c0b2801505960ad497b82c50d8a014c44085cb28ba4e1200ac3130f264514440400d85be077408983110e260d3c17083ed003e003400d801510660af417a888f1296216215ec11306220af21f6c53b02c614b40b282fb056a0b1402985e3024a23ca1a7c1dd02ca09c4140827313fe19ac8be843b10b10c460b181651755079629581dd069e0794b88882e83cb14ac16f81dd069e14f427b816302c20594389854104e608bc1f68fb31e863e2c906881d104a45b43ca96630622385c0c481e48a8314ac0ee834f10ca1e84417453d859a0b44440830510c90d3e27b84b905021d0cacd83ed060a0d3a295c1dd02ca14ac29cc96504e20bb4120824513aa0494738452b83ba229442c828109725a94ac9959b111a1f5416590e90f2a0a2c999888489e33a1475e82431e0d1316189843d850221a221dc16102ca219407896ce87db25bc44084b900aa240c078868d2bc60b2cb27885508625c1c4ae434f85960b349ad883a83bb07741a783ed11425c4442743ed82c605941f6891302262eaa1f6cbd910f10c1634a816102ca0c14078826e87071b44b01434f85be24aa19ec68d2bc5077616f830f03ba09c40b18341067a014c16281f712260d3c45f896b12260a2c47d877d10f10d3e4b5892b05a217140b2834f129e1774389896704463ce47e5824329650d3e98e880b2326483447d887924a22f64450433d861e0cd60b18dbe861f04941a041dd85be24ac0ee8053066a0cf413f8167043a3caa0eec2df1256077447d830f10f20a04874903d058a244c8d1830111410c3e0b18161067a1c4c243864903ed077616f816102ca07741658341125625ac1399487104a1e54188830f00a60b14489822f202e3cec7c4818906790c3e16f892b12d609cca4388250f2a0774165816302ca377c187833c8683058ca968fa500a5077616f816303ba0d0446f892b04e620aa0eec163069e09cc0ee952d00a50d3e0b18165056a241c49982db1aa10d060b2892b11ee0b14489433d82c222fc1a0871285bf0b7c19e831d00e2058c0b0834f1e5208521a7c07100a6058c43d42bd82c6058415e43418b4a06ea19ec07100a60cd60b18d0a85bf01c4029853b02c614b46fb85e30e2201c402981631ded0af6a4680ad0425071ea518052819f00140b19306816f0b14029400f8e2a18ea002c541016e071c15e80050a1a14e429e82df066a150405b81c7057a003c1f680cf0a7214ac16285e128d61c4c7814335824a0af605b83ed019e14e429585e103fa003c05b83ed019e15040e3946b0e2641ba0fdc07100a60af45d240cf9d2602de42880b71062003c0fd8845019e423c41a41fb90ae02dc418800f000a14f42a0852b0e1645bc30086d12d6a0b2c42288412d4a5b1c41e96fb1069033e25c82d7228a513c41186eb0bda3ba459f84250126216c1a740b79062033c4298851097207ec19e8849068202dc42587cb22da172419a43418972003c42290a30f9a478424783c1106a5cf441e433d800a0cf41a08503265107ee4288853108e17e43e5859522da07ec84485c5192a0cd619e946d0cd61b6a0fdc85110a6211c2fc87cb22da165419e8849239a212ca36866b2951033e260884710a621442fc87cb0b2a12fc64a4021a682026200ec2090155005eb4d8158801f01c40078021003a005c0678319288e0b0c0fd431980e221ec02940cf80e214e429585e9019e178a16fc6d711f10af61948d8084cf529c0294227805a023a0fdce2700a5054e18487130be63b9a080c6ed0a31033e002843d0c223ba2055c1fb1bee014a04ec2d3241d01e634491d480ab0b3411783130f161e4c3c091c7098a4892029c101013a099c029805514c6294c386807914a245c41178a2702a6473c06c8ebc80f302745318c7512ed015602a80ab09ee027425c95930f921f2c3e6859522da487c0b5865d097e089c4728b9b057a1b248d68271050609dc36f866b0cde19cc1228383172251b4067868d05d644b40928bcd2a324f345708bb1217232fc6de85c7255a)) (q (ReplayFast.packedGroup 6 0x2cd22f7c2c5193e0b240298903058a327c4b382910606241c59a80f1156a5a642f780af016a2152483cc5b17b22ad2482c2c5193e0b240298c5b059a240ea538c30901338f42b642c58dca1c4c162807a89f355ec02942c5956a316c1648053058a30c45ec877d166a23fc18082c900a60b146188c5b17b22cd42f78967000a287a164c4f90592241459a42c98592327c62d813115690b2662d82c910120a0455a42c983b6241c27c82c90226240c59a480983b6241c27c82c9022646d4aaf861d0c32185434a850f12ce2ad407287b71932117c28084bf111234e42a98331024a22fc4048e7f19da5b82483c907166a13e40ed8c5b12ce2ad45ec82811862044c17a86d5122e1a341458331100a3aba48bc4f9120e2cd462d8ab517b230c417a81130502259c5bf8809224a1e3c8f0848f1932117c2808f451eba3d44354868d05ae154c64f91d50cda1db4913490789f2241608689039186287a27cc903166a13e44828c3089f3241c4818b35021a23fc0ed8967143e5c440a88c9f168e23ac9068c8d1932207427c916d25c2598a483cb7312062cd4482c2fb26b6287a481c8ff03b6316c4b382d301d22ad413d89030592044ca9592ff193e3264344850f0d2614040df87f306265534a36878f191a0d4c8f08a1918f1240e62d8ab504f6240c8d18c309207316c55a827b01d2240c64f8683295d240e62d811304f60b4c36882fd057208b4189827b01d20b4c3c5878f0ef247848ef82508a9b13ec33a82d70d8e453a0f6cdd503da153247ec8b10d7d1d566a98e331be21d5471c48fb80e22e9402946f199d61bc2337c66f1e323c941208f1a83571d5c0d548f98652079a479c5bf0a8523be101865691c31a3428b826c814718144704005800a028a198c005066103b600280ec91db001455d48eb800a2972134c00504d111b6002846c90d7001443548e9800a53a2058c00501611646002859091cf0014ae648e5800a4a4a471c0051b0d0c5e002831691c300148cc470f800a1c3a1ecc00507b1237e00289388dff001437f48db800a3e8246bc0052771026e002809a811b001404645a7800a169a2b6c0050ad9155e00285568eeb00143ba43c9800a0f22465c00524812326002909c918f00148054685800a1a1245fc00522b922f6002895e916b001458f48b1800a4742454c00512c5228e00289609143001494a4895800a46aa448c0051269223e00294de911b00149c6488b800a4b92444c005230d0d36002834c910b00149324881800a5b4243cc00523f51fc600287f090eb0014b624873800a2e1a436c0052b592196002965890c700144d24609800a18221b7c00506dd2186002938e90b700148db4859800a550242bc00529fd215600294aa90a70014a524517800a145a2ddc0050b751b8e00286e290a300149ca43b9800a0ee2427c0051681185e00286168fe700143f947dd800a1f72424c0051679211e00291c8908b00148704841800a432241fc005219d045600281148a8700142a14023800a008a0d1c1a3107e06940d38d9c907f47f47a741eb83d637aa3cbcca92d5d1bc6a1786528a4f00148d585250a4e183ca7581d900220612252c4a9093248d20e5c1cb00a509d63cb827504fe0a0c533411b870216aa022c005094a127c022811b21b2008a042c0050a624394a9a852f01be140406b845f216e0be443386f1078e0214336951b024a0b140f38052907b314461e8c4f085e316a03cc00d00f11f0e2af94c48aab1f0c69443399e563e8c7e78fd71bfe155419c4835ac7a27d2419c71313fd20c64188ce91a4e090c68b48319062339467d4831847e091468e482b90de4b445c746ab83ee1c4c4ff8b8f0d5611cc88787e39a52340411f8d228f8734041228d488f833dc412290928f373ce47ec8245201d19fe76688bd1d0907de038867f06521e6c66985b903ed1e6e3cd807100a619fc1948dbe84734dac5a582391fa51e6e33f8071226614e42dc88050e1a16e40388503058654bc36b90df0d7e127425182b68e771cec70d82431c211cee11f82451c2919fe03880530cfe20142dc8d0a8cff0b0c33f47379a0232f40f48d148cff01c4899867e8e2b00141a690a08cff54d44ff4673abaa34e42f185b911f919be3378fb7047e3ec2337c24504863eb232ec327051d18ee2868453045635022fec0052df2537a2fdc05305923e922c3c0050a6e0034a558b8e8b0b0804063454d9ec215066ea81e91fdd14fea208cb483d707ac0f7900903d207aa29ec07121d622ec02980d70476199c29dc89f19c632ca29cc0712a52014c296c125174914ae2778759093a23b4b2f443d99c221d4658443b864a2e920f5ce3b03d638321c1c96910e6375c6fa8e1b0486376a19ecf3f1ede09047a4422b8456525c19e843114150cf6a4b8a06866b40c489a430f8062583216fc03507e10af6002800d24ed077600290d7022e52aa006c00d05be0af444a81dd10da12e4ac987c90f9a464c8f0830f078223ba187c16102ca1a3418280f1126609acaf1827105962f5c07e42bd800a003416f886d03ba13dc29f853b2cb64554138828300a2404c45a42b5824a0b140fbcdbf00a50056138913a801b00540ee81f7024a003415a885918c60cd444842b582c610ec16b82b4801b07740fb8015001a0c3c15e843a861f13dc4548859070611fa15ec2c5057a) (q (ReplayFast.packedGroup 6 0xb4c30991a109ee04d4aa6954b096e2acc0428aa50b8a111c54e4a5794ae2624529827301d20b4c125830b0c2613dc09a809d095e0214335966c94af59945294607897e0034287892b251659b430387f294ab599453e487990f202724c4ca5314aa0c2c4958cef14a60b4c07481352cca262252ac2732cca0b844c54a538616294c5b980e905a604d4914809694a7294ca958a2094a7294c1858b7304e603a4a958ab70f6e326c52a902d001a04949ce8dbf03a6215252ad52b14a609cc55b82d32ba21e2c3c790e723c25794049812528aa03e2529ca550616294a52ac0e905a604d404b4a53925633ba528c70b1a09293652683090435293610b829f043528f62808ba51b7e575451cc5b90bc9289e222861108d6196432b85b70b3a179250fc2cf23b9287600681f32a7a223a504c4fb227d281e3068875276527560e6964690f319ac43c49c9aca24674487404981be117c42a856d0092169a4ddc12524a1247609280dd1c7a434a476c4f7016e0034b2887cb22da1b7c09280dd01be5b8415488ec922b16fc0ec45d18ba22a3211ac013115208d2312c625122a18c448e456791620d6a234c0a90db1107e2c08542879b15241c385672c3d0a866238c5518ba11a461e41dd801a0014086970902a2435c20f851103ba1264255814513760f3443382a113922e5c5b949c9801a00140a8810d03ba051486b8855083e5c2424c84ab13760f344dfc1cd010d0f36226800d10aa14042e183cd137e031c6ba84c50c861934325821703621b024dfc87d10f526ee006800502a207740a286d890fb57542f24853897e443a174c35b21a902160428a3905d25c4455c4745869a2b32176c2e91572021451c971113110a5e0868b46810b214c0928745151e0ba455c809705da2ac428084bf1376214c14b8a8100b22a8c089850f221e13dc43e959f1eb2059c52689bf04e209cc83688ff0cf255fc04287f2937f40e41458d3511fd26ee1748ab9052e099c54042ed85d22ae414b8a8104ce025c4298297150201644e44297812e0a5c3dc8ab0852f025c3a28a8f12ca1b24167810b131221f44dd82ed04821f3c14b8a9b0f0a12dcb344853812e214c2808ab113aa26fc3dc8a8093ab214c2808ab10a06025c4e4caa3138126fe17482671571214e04b8853168a2ac2429c9890e8a26fc547809710fa1f3c54d84b72b261f243c089c910a62a0408582cf0d922594aba82ec93931d1454782e9157226244df809710fa1f3c54d84b70c2623fc25f8303138f0d545d249bf8e8a26fc2c78aa31daa2dcc73f8c6705d22ae404b87451daa27045588b730d1221f48f98f009383428c33a9564937f214c54089bb85d22ae404b8745151e259413886c90d120bb48b8915104fe19ac47f8ab1149a12fca36912d279a42e23a2c09709ee26fc54089bb0e8a23fc1748ab916a219ac33a870d0d1244ec55849bf85d20b9c55c49bb8e8a23fc16c829105d22ae4386822f25b60c6ca79474593120ba463a8ab885d30ba454792030e8a5c8c04b49b98cea1d12416c2c30f43140c9dd42e98f420ba4ad0898885d3025c27b8a8105d223fc906881d22da44fc43e8675232a2ac45cb8a388f4314e43d088ff0512531c04b87a111fe1d14258807115461b1c9de882c8f43262404b807115461e84a3d8a388f4313dc7a04745812e2ac437289890e8a2a3c389868d002a1e8451c4015a2fa1fe416b866b002a0c4a3a2c9892e0a0ba64c4807105d20bac51c8a8105ba0a243a294c6934b302c61689c515010b262f3889e83b7076c164452783b6149a34bc1db222117f60ed869680a717f402945fb83b617ea19ac1db066919ce0ed867281db03b4029498fa0ae014a4bbc1db1c5d029e053805284d309a4029435583b60d524b7ce9100a521ae435805292d72954029407180e2014a49bc1db126d259e0ed8d389073076c41c495183b625424b1c1db2265026e0ed809a909b21340294961ab0a014a464c8c900a5231e463805292bf076c85a495da02a014a4a6c94d00a5253e0ed8de6856f076c15b493983b64de249ac1db19a523160ed88c49267076ca97488f911e014a495c1db2369246eaf48052922f076c81d4907ab2a014a482d5b100a5240eaed8052900b076c40247398e72014a429d4b700a51dee42980528bd3076c93345e783b643aa2ebc5d700a507ce0f98052839f073c02941cd839a014a0e8c1d100a517562ea80528bbb177402945e583b617a20ecc1db03b107f60fe80528bbf177c02945db8bb6014a0fac1f500a5178e0ed85e2890717947a68052820b464c24140978bce23fc04b8a1f051251cc50f80970bce23fc63a8c9f0512041459a807100a630c416e82e929861d160fb81ec8bcf287c04b8967156a179c161853918624cec13b8c9928f62cd43bd876d193e1c342f7c2f11121179e04b8ab500e2179c97095a1186201ec38687448bcf17bc59a80970bce3234ad08c3105b2240c64f870d29ed240e04b95a118621df455a45e7812e01c41e885e720de1c346bf8c9e8bdf51ec04b42c9a9d60852162c4b51f39025e1628c9f0592014c2f788ff120a529c618822f1206241c59a8307024a025a483c5ef11fe0b2402982c5193e529c8b88c30920717bc47f82c900a60b1464f94a71862240c2f788ff0592014c1628c9f294e30c41178905060e440c80c4903a2e2) (ReplayFast.packedGroup 6 0x274346811d00ba206c525850f04461c4c68a411d8a020c2c00a829116e61b2405e809702160b3c0068855023a04e41e581c503e60a64ada87812e062a8209cc30b002a0a445b9800d0062210442a811d017a0b3c06689d5012e2a8422780670742292ca36827f0cd6294a08ec00d10ad03f63858a06817b005405e80fd120204742a68ab6823b5c2c04e40fd802a2f6455740bd813a02f4b8580150a020274346800d156e287c4f2944b04e209fc11682411016292cabb86db0b4a51249308aa10b8a145c8798986813b005404e8bd914dd03ee3248712817b2f6400a407984b2085a00ac09d002a01e407e80b7017a047414080fb05c20b2c09c8bf92ca21b443ea8a510f2a558c47f413981fa047414082e1017a02dc27b9651247a1f540288795224a558c09c8b490e160c845bd413996fa252464e411d817a02dc07e809d14da047455982d70ff245f400d90a50cd60bb44068a48823b1a34abf8b490e1617b4176815525762a9a05ec0b701fa027485189c50f9645b4b91811d14e648a405e411d81fa02dc85187d50f2a451cb9187cb22da2714b3a82ed2b224b0452740fd82f602dc0898139155e04c407e957f0c2a17b4140800d0d1a564495d8097192208842e58cb92ac643c4335878d0f2210bc19887630b2a45b43fd8c7316f2059c215832d10960bd408e844909821a34006957f2b2217b404b85cb233607c431c866b038a160c35f8bf704aa08c44729720827302dc0bd81ef0cea13ec16382d7027244fa163c0b703de19d40bd80fd05f255fc04b85ed0442172cb3a8cb9102609c413f87fb149618e40b88583037507be0bd80e50502123c25a91e123da1e3c1108313012e0b5cac880fc82f7027453785cd17e903f655b85cd193501e600a817b05ae03f41638079024a564405b84bf001a28840f78a3c85f3564455b417b802a0be40bd41ef823a56e4052885482f701e416380fd2b222adc05b81ef098e0db40bd878a86db0c4c8a382712cce292a0f7c079058e03f4ac88ab70d8e02dc0f7866b0dba04e68af880b102e12348738f950f2a04e42f691470126496452541ef956e1b1c05b830b03de44dc36f8a4b080e205a17cc28106261e348b68f7f099e131c072954b0dba19ac0f7c5c5016e049496581e703de0a7c73b40fd858e01e404e830b14de03f40988bfc858f01e404e830b012e0b1c53780e5016e044c28082210b9604d4382850f097e259c0928ea4858f0c2c09280b70a0212fc08982f90e2619cc16342f9816e140417c89c680f32dac25f809d016e0db4335917d00f229cc3468401088e533436d8aa500b25b8414f82a31dca293c0b3827f11b9111e04e866b22fa29cc40a8817238e1e54ac984b7153a168c8a392af149d100618582ed0e26466c65c881504e209fc8e386c1149e17e42d48a9c80f30db433c867700f10db625f8501016e044c04e830b024a0db4200847b088e143c07e89671749111e7718113016e13dc185800d14e62a7422391370c12293c176821d290911ee27b82d71a19111e27b830b14e62ab454e913727ae293c3ea840784fe5542200c125016e17145d2436d824a51b4280845f016e0db41e3ccaf198607a4665436d822602dc5d2812fa1fe15842f240fd8a02044c05b870b2b22181a00ac12f01fa00541b68b6b05da29e42e484372caa1f2c8b687ab190652a21b6c01501fa0c2c097809d134a1bb41288281138a03ec9c282e1185e2f4c0a582cb0f921f2c3ea85c90f5e45b43ca945d0db6243c26586c50cd62d74611912d0802304a128ca79104e29f200ac0fd04a200545a28a7c802b094407e84f7025e0274532836d013a299418580fd0d1a04bc389801515050db622f82ed001a143c181823d2abe17b4444861d23ca3b8c5558a7b0f92227c53b836d0f5e5662128cb6b01fb04bc53f809701ca0a04b418c2b01fa3dfc18984c7099e1e343c7954b22da47842e486dd183e19ac771922d182903f618580e52d0630ac22f8281012e02745ea800d059655142878251080e17b430e8889184a51b41a18035113e03f460f8ee3078e30546138517097622cc5af40fd8b9210ac3d487ab08f61cd407e42518d2a1b14366823d183e13f42e486df102e1e5448788cd16bd08f636786cd0d2a00343b68aef11ce2244236817f0d66160425480dd1cd904be11e8251047a04bc22382d716d61a42223c09d061603ec5328a8305c245f4b91827f0cd629f489b8a4084a330cc0988a7e847b0c2c5b9970b0e1602741858bd514ca08f44e28bd2847b003434491b10d9a1f7436784d9097e242c94788470c020a3c0ba83d9109a2eb41ba83790cb207cc11e8450813b02743db898904e603a4169800d0c26472c18984af08fa131c3c5877904a208b443c409d97021edc22380b72cca2a042238b810f6e02dc074827305a6472c263966523420c4c04e866b0f26471c8f28a548f6f45c44c48447016e09cc074824b0616003453f87b70d1230ac25f8a5714b2025c385966d2362481c33b88470fba1804b7c8bad0cb20a3c0f98175047b08f40de4a5994ae111c05b8a7f04e603a43db8c2b05a600347bf8313098e1e3caa591e10b92307c3e78a191829295e22380b713cd2206307888094a7088c92e4989aa56111c05b92c3088e02dc13980e905a64504b328a82888f294cb328a5704e6294c170898901d2)))) (q (q (ReplayFast.packedGroup 6 0x177408e8af70d92591440a91c72ca228c208ec0850bba02dc2e28071002a300c36484f72c8a20548e39385150d02162128469016e1714038811d010a12e409080152c66302a090d63315fd0476006842508d202dc05e81f30b8a01c421c8431023a02b40b68121002a05ec60287cf189a4cfc5444121886200342128469016e01c40c5836d0f9e2c9c99f8a32823b11a410c82cb023a048400a8b43146504866028a89097258ca08ed635208e2a4c58896c7181d042642481be817b042408e8071017a048430d8425001a02dc09b83c3118e140c1f7824d06710d5e4cb843913410ce628183c3006a4a5c06e88e9131e2e4c20e424d88c6140c00690bf06ae02e447488412286198c06996a8828f02b409280cc826f184438985ed084a4f8c09b8c49100e581a09bc4250b8a005409b836b164904de389842513b2201c1ae40bd824201c4084811d0c22109409b80bd191e311c4ec86c707fa5a6c8c08bf0826f01c4212811d0212184405b87130c3617b42e2800d118e04dc62e8c09181a051c5859545232a1bac5f0881d22da1b6c31b866b18aa1f9c77191372199051e40189f4826f0f0c3088713026e02ec086841d095204940a34137802a17b42e28afd166e541c16886eb103a45b436f86db0c6e131c3358b2f205e1cb43f38ee315da0a2c8664121823a18440848425026e025c21a83d100e2184438985ed27c601c40908807187904de08e8611021217b42e28071086e13d405b950d2c8a202c40a9193238e093491284b90109047608485ed084a1714038811d016e04dc19c83b1085227c46298c0d263a11a440585ad1ebd0ec619c84251806312c36589ef2c8a11a44058b0523264ba43754339884a005419c842906d6283c2348b2486d71b1cb22880b23261baca1a82d108d2278219cc339190a306c27b836a8673005421284f506720db41b5c6c706d50db657c846913c50ce650b8469165904de05b8109023a17b42e28071067204dc6278c25192e13f4a83836b85a2456a19cc425017a11a45054137821202dc2f6842500e20ef4090879f18ba30244fa8c0d09fa11a4585810b2a8a0ce404981370a0e120219ccb0b019601440338a8d0806142ca1d80e5050611e48594121816e171400a82310d8e0482118cb3708d22882090c015263a202c8c986eb05960b444f3935b15f9047608485b30bba187c03887130bda10942e28231012e02dc1b58121023a084419c436baa1a13dc36f880b232609364fb89e92d42288a118c1090b66177430f80710e26177c0f982310422093408e842506731b640b6424d84220b2c2bd85790ade15dc298800d04d207bc180810d2c8e093438b867b09821aec3408271051e0c4c0de878f00a247842614231821216cc2ee861f00e21c4c0f985c51f7a04840f780af046202dc613807103de15e42bb800d049a1c5c19884af2c65093622f84bf01be169a118c5b30bba187c2bc856f0aee01c4389842509822fec38b41ef84d2005404e8431133504862ee81f3021216cc7de861f00e21c4c054816d023b15dc33884c10e2d04262f6842503e60034038850f0c3a183c30c811d0dee1bec37981ef15de4f8c231823102120db4b88816d0a060ce4071840102420fac27788d307760f2c06583b3094a09341d88093041e1acc136836b08121ecc3ca840326661742201cac9002a2d9a1e5c4c100ce018c02f80bf0796084c35486a50cc2575ca154401816e003403880cd01a21f849c5820f007a027c23b83cb108a1aa43528747090e2d545af88f716cd0ce6038861d0c1e047437d86f30dee07bc9f1800d15de08c4287810906da5c440b68381084a10c405b83d108c607cc2e280710802032c068820f02420fac1d984a5049a1a94359826d04ea0ce44e08b7704463132200c4c108c60034033806300be216c1f588d307961aa43528661075e45340268275090e2b145238b5b237e2d4a1e5c8450cd10db605b83310862212c4f1933f13050cc605b884b130e0be699f89e684d327d421889f08213118c25f84ff021108c6231850f0b8a08c42818269097e042633b8109238509a6134884a858f19dc77142699382025a118c5c5001a01c405b971102da09a40f88c0b18ae1b24160808483e3005487a41ef80e2177c2b0855f0fda08ac05b9711125205ec00a90f503172c740f7417b82f6062c0f7c0bd0856038a0c5d4d50862310a0bdc09729aa312208ec60f0c3a04742ef855f0ab2225c3f6411d8c1e1874006807115e21fc4465811d02f6062c48c8c0a831748042188c0522e22f720bdcb0b160e10c4586411d80e21874307800d119605b444882110fe22bc4212801502f6062c5768273013a04740658067051d062e2188ae915f25a94519417b812e23fc57f96a505d905b641e801502da025c58c842d165505b60b680e3085e2c5a0b6c43908622c4a08ec60f0c3a16cc0f9800d1c3a3ee403b811d0a8a177c2b087ed20820e040b6411d9e9e00ac57888910a3a062c1088f911cb61ba4392911681c72ca400a8c4e817b2c8400a8c46813b267c4fa8015813a005408582cf0d9213dc201409d802a2f644c3801502160b3c05e8aaf0cea13ec31b87871016205c116879521ce02743468015059e512c8b48313156e038c13891ba817b049408e80bd001a031c09cc09f10a904769cd80bd897e117c05e80970616) (ReplayFast.packedGroup 6 0x2d2c38984d90b6a1b4c2ed864d10c606446b58175051d09a6038812501c6021c05d80af273e144419887130baa193419c886f04d10ce6042832c866304940428087017602a418388d90d12114ca68832d9cf60c7e75a82431de503be13489fe81c700340388085024a021c07185db0baa02ec057939f015207cc46480ef0982114477a40ef81de49441989251001a232c288828f0b4a229c35c8269aa2a227a077c00d05f6046415f8b4b06621b4c41f88cf051d038e05d80a9270d021e09280e30a2207cc0389245292204348698fe3093212ac183832d06720a3c2d280870d721754a8a8071051e1694165808503e603bc32182170362031c18f40ef8c4219641068268810f01c40929245067207cc288810d21a63f8c183832d051e03bc071800d0c9a190435480cd042e05d4447929b0d8a13a4043885511e10ce603881f30a220494922810d21a63f8c183832d010a0ce43268d6a8673049403881f30a22491408690d31fc60c1c19684ab09320214198c6c10c96169413a9044865b127c389832d1066157c0959100865b5404255849f09320a3c9ec910127c6140410b8b8f1b550c7e038828f04e200340ba888f253619dc42591a10b5d09a68458e371ee216347cf424daa0202dca9a421f816e440a094cf311ffa09147e840e38252038c134821f015202ec2288085024a1c6c779412984d2087c08680af016a02ec0548511171e21bc2c395010cbe0f3c46c84ef063e04a4924421f84d2171403880b7021a206410f97110499087e08680b701c60214038831f060e087c0a7845101b227d44f3902313ad0c7e05b82a0849b27ec1264269897e02dc280826906020c1c288810d221e0774150c9e7130e275c3be8a2084d30034076c125109d038e0718071016e03b427e84c113761444086818b0b8a0934b88821f08a60c1c006812512e20534254830e8317140425e910e81db038c07680b70b8a01c427e818b11b209320c5c0710b8a07cc05b84fd031602a418082690c1e557c3668a1c84d3541c1508a8d04d23152150c9872a0e13f4140826919361b7c40b8795246230aa134c4fd0cea49b41d4418b821a062c40c824d915e08c4b31880b2326521c124cbd5063e29ba118cc09151a2f8499d8c5481db0434071808503e6003403880df017a03b400c808711520eec0c58249151a2f8413b8230849307cc0c5808504f208c605b950709fa12f40ee80b70b8a08c433586e110221dcc9958248846313f428085c523860d0c3d683dc8317183c7ed40e38a2217140068071188e02dc0868c1f0d92038c28084bd01be443c05e80ed003222a45f8952b11b2323a076c00d024a15b205ec0b5015e02f2071c14b13f619d437088150f760cb455040bd801a2152042c0ed01c6021405e842500e2282c04e85dd012e407c038809d084a284c2178a010662003406f835311a605ee092813b81ba2022071c0ed010a171407180b713c21b24b228815238e59444c040e38276038c00a8085084a17140c5843102f5062e04285dd0b8a02dc4f486c92c8a20548e3965105d904ee07680e3010a02f421281f302764e8405d82192c6a0bec50789e118c6260209dc0ed01c6005404280bd02760d5cb0b8998827703b40718015010a17744cc40ed81c6005404280bd084a1714076813b031642f405b89930d92591440a91c72ca225ca0c5c13b0852038c00a8085084a17140bdc0b706da1b24b228815238e59444c1413b81da0f440718015010a02f421285c500e2027485e84fd016e08ac4f386c90dbe202c40b91930f2a04ec11882d1290e275c49f8ba1136504ee042807111b20272076c08501c603b400a80bd084a07cc038809d1402109c05b810d1426279c10f80bb0462086418089870efa275a076c015084a10a421989fd132e02dc9d089df140a318c4bf40e3810a01c40bd80e31bf227d2071c17b00e202f404280e30bb617144fa807101c6109421484f513e2411c9518093077601c490b8995001a02dc4ee86c92c8a202c87392ad027611644e6884b079203b20bdc071017a021407185dd13dd038e0a380e31069051e4fa843713ed038e07181052c2e203c624410584d227da071c097188e585c1344085817a01c404280e3020a311c2ee9637107a01c400680b70f9e04766048c55267e2a32082c08501c602f4212800d00e2005405b846916422bf42ee96370d9205b43e78b2f2db228da071c105002a021405e842503e6171405b846915fa13f436480e30dbe205c3ca811d026f0494068411d801a11a400a8067159228dc13f933f165e047442b80cc823b02fc92a831281c710940388085020a00542348b17084e051c0714105810a02f421281f3001a01c4082879f187a02b421084350196085c2bf8097111e0f44b6f800d01fa0a8433b946c820b021405e842500e2041404b842b29f6313a082c085017a10942e28071251a313c27e85a30cb21c2c62e86c7263a202c05b846918122c2c08582dd0209021605e842500e211a4042811d086610dc2148425026e005458c94fb165504de2198437084a5354a7d8c3e823b02142198429084a11a405b80bd0b8a01c408e813702f61e7c60286c90b46591432c880b0e16570a0bdc0ad251a032c02882f3150904de583928d160504762348015230a12e4b19846906da4a3457a4085884a11a405b85c5010a)) (q (ReplayFast.packedGroup 6 0x4940238d6b0fde04a2010c0210fbd011e02985dd016e175c042807107c6011c38980ef025227fa077c71310de1fbc077404780a60f8c11d8123024a140c05b85d70bbe07cc006850f10920934131886f0d4e084436688470dea1bcc5c78219042a11b406e884f008e03d42be426380e2014c2ee85df0bae02dc281823b07c6093400688490a1e048c0928085025245e48e088310d7e231c10884950932160437a859102ea09d450a424d824600345788891220627fc28783470dfa14aa11dc053024602dc2eb85df03e6003411d886f0fde1a6c352824d07c603bc2878af11196084436688470b762e3c2b9857506b6570410b40ef8fc603ba126c085024a02dc11d87ef1ad508ee02985dd016e177c1e8808503e6003403881290cde25a441991792382231c134823b067a1cec015808f208608fc814423b9066143c418812304221bd44ff41298246049445d95350cce08ec3898555042204a211dc8bb0a1e084477988d11d8908461f4834a80034d040004185854a4d2a071c2111a35014e07180530c861904126405380a606140f9821f010f0954129821480a7061402987ef01c60614029800d0bb61984302833680a7061407182630c82035c02983370475014e02981f301c6098c320818500e250fc05b92df001a035c01880870045098e029818501c602140f9800d0aaa04a406b80310c864b7c01180b72a6a021e33384632206227c040821904c6085a029c18501c60214043864b0c92014c094c7c12089014e2ed800d298a198425f8052810f06140718087010a00340e182e90c9a190488f88c9025219843f780e3030a0cde14e8a1d213504a603886bf025212fc0c880b707950ba60c280e30bb6003446486c10d7612fca62425d818a056203cc0790431061609280b704ba038c0c2864d0c96190c2ed85d50c42021c0f9800d00e20ba401892df0756061c18f806b1d463704737943d1d4d0c7e0608219042e5b2c18f830885d3049412e8185066e038c326864b0c86176c2ea800d05d2212438083b111b606f2174c125016e038c326864b0c42021c0f982e907fa09648028f391c1e16347c343fd81c6192cab8864d0c86021c0428071143a1f9c1eecd5d07950ba603883090be63cbc6c58e031f4e25547f6425d80e207cc04380e30baa176c0c280b704ba0494326864b0c86188417443b18c9a0034b74889484bb0494326864b0c864b7c12e83ab8062515c6ba425d806200341d888870362085410b80c1223a0eac1cd83d90612096c12e92a6876300340dd92d5063e17cc1848fae863f212446d870085d335747828e9919ea37420c2c125010a3bd40928185010a1aa46b5424d810a049477a4185810a06140928e7a830b02141d84101863e378c7908f311ed63db403b85b081c7021412680e302020614128c6b30d5a40aa0c2c0e3049a021403881850e26094471b8fff21163dc42af81a10fbe152c9f1875121221f1c8864185830a0404071824d010a07cc372850f05d240ac1ee8cf11bc63c847988f6b00ee16c47b686f3113d0f76042824d01c6040417483b1824a0c7a174c6a90d5e3e120c2c0e3049a021403884d709c6137427591010abe0614128c7132055061612684eb09ae138c26e91010abe04040718087010a171481586a110a613ac27484e309ae01c499b80b71436557c38482cb04a10406071824d010a04946b540e3aa02093408094cb0b6a16dc07181230d56143c44f882b1061038e08080e303e601c40c28219042e06cc1fe418582021ab403886b3049a021c1d484f0820306140718087010a07cc038810105d202dc09180df01ba12fc280800d221e143c31d83b108ee5b2a1d8c3090be6140469e8da285d301c40f98085010e09340718185020254045c782bf824a13c2080c5c50e261a240df82e9042a08649a1870929a205c415f85610d8a44ac494827104a20ec44fd86df102a471c08083bd877a28da1d8c0152c1608c41d883c989e61c72174c7130a1e1714165830304a21404091885284a30ba400a823102020944a27945c84a3005411882ed14ce45c412842e983160ba45158a352a7228da174d64f0779062e1e48a2c830b038ca8d824d03e601c40c58219042e0ff41ee87130df2143c1818185009a012c17443fd84b20a3a1eec7e30d760fec095812310de44021e5c403079600545b2953916ad0f2e5639539157d0ea6061815883170afc043800d00e202dc092818b013e02940608855266a54045c78d6304e235741d443c995e64cfc58443bd965e4cfc57e43b194ea2a2c3dc8a8c8753100c3768339002a1c745214339958e2afc99f8a248317048c229850d03164cd40f1927a81c7546c12681f30b664f8ca6585610abe0ce41078211057e10542b480c10c3e038c9b9836d112e19746b1436d8d2a09ba19cd3e30abe16cca65951b049a021c0f9833906d618742278453112e1bec109836d024a031a1b6c06728550dae0388713016e0cc219cc12500e202dc2d9951b2a020ce4389861f0dae14342068cdb113d0ce6091951b0a1e1a5430e844f08a6062c0638f3d00620eac070846511250cc62f9830921023d8c1219024857f51e422b42698ade15d410a4191835a33da071c215272e4f8a043c087024a02dc9289102810f038c04380bb015e4e7c0928511010a07cc006807104d20bec08c8bf7057e) (q (ReplayFast.packedGroup 6 0x1c40928dbe8b630c946df4229805a08a22d7d29d1c3116b606b8836868f373c6de82431b85014e1a3805281b31adc256825701b116460c08580835f06bc4384587815612f22bfc9c3106d02ae05583270e2207da055c07111f202aa22ed0a10952043428183c324d21bcc22e43b981ae008a058d36b01620ee206ac46501aa0faa1bdd0ab07be0d3205cc37b017210722bdc5b90bc515e63b580688aef245c27743cd968e00c4420402f805e06941e64573897e21f22b6c64b03f915a645d84ac8aab168ca6c445988b220fa2a6c151273114d60869712897745bc274870b0c1a194420d892d0975147e2269162822f045c1c2888c835707a40d543cd8c520f3228ed0e911c1142e00688fc84730bfc11c450780321d1a22cc53508b105e62cd8178866b0cd401044eb82a223aa265c95100e11036333840c8733058c1cc40b38166263a261c87b098912f67d281f484670bd4aee883f05721b54119854282cb0594330854289771bfc46b44a589461a12247c2730edd123621784ba891354ac4bc41fd9c4e07f2240c83f227a150a23dc4d91e2d11b600693370ad911662988525119d111e0e98022883317741f8441187660ebc0219488881b0acc9764409807a033a203ce9f25c63712200c5590bc90ff6425918f144227d445b89d687d323fc13b82ec876309dc1408e97259a2f7a1ccc56f11e50de620685bc86d70824066426584e2193432480cd040209940dd827486a3165c2a1434b8696091411f8d1e869733f41208ce6868f20dc092834b068e0d2c41b81251d050d2e41b8125048a08fc75d4347848239c219ec837024a014a19bc931207d0c7e33c8bac85d3330c667823f19990a968d98ecc82f30a2c0bc4269ab022252131c0f101b107267b181c920f1094614786ba849b052c648842718e508ee5ab87b916c901b61c0806c84530f5c2c542279ece0e2c6bb421981e20bdc1374217908e1c22106c187051e121a105c4190b4d07ce759823f1d8507267cd858d1c6106ae1eb800102b506160c2898c833f134c2564191a83e426206dd24d0cc2036c3ce814882030404b424185802a26aa094c8bb025104e6248886f0d7104a6690810199fe090c6a340e3937a010c01f835a81332a2c53a95391519021e67b8191034e3caa042c8bb1061014e76588c11d59011e3329534804301c4029804700420f9c0428031020203840948467016e221c04383e30bae177c1e881f3001a340c33b88c701c6545444f8d151a02350c04c8d3e81c7221c018800d0a1e038caac88cb25be0a3c93a8023063e21743f241298d52340a080c123008e0214443805300420f8c1f485df0bba07cc038801301a6040438986b52182143c071839b113e26f437a80c10431040606e8047010a221c043805300420f8c2eb85df001a01c4080884901c61c04aac86cd108e0a3c5c781b10451040606b8125016e0afca8a8cdd113d02660d08350811f35143158d42810b021c04280710132023c05b8125020255c409441018246049405b80870042011c02985dd001a01c41479103037a05d4463810123821c4c1988dab21a6082c4b8410188c61aa432f8cdd0421023e043805300420f9c023800d00e2023c14781bd1a0605d433b88c6811f023c043805300420f9c02385d70bbe17740f9800d00f222c468184bf0cee231c0bf85812cfa0df41bc813908a9026604381251ab9023e0438021008e014c2eb85df0bba0034038808f01c61c4c14781010a3608342bd825504be24f446380990d5e0afa080c04700e2023c147805300420f9c04281851a0611c4080825f00e2014c2ee85df0042038c1f381250e26021c1e887551dfa3bac74787531acd061603880b702a70494094d2510795040603880530bba177c2eb802101c61c4c04383e707a2003445886b910de040430f85790e2e12b42338d0106a234fa080c50d2b15038e1f1800d0a1e2bbc30c884708c6227a04cc4630a1a104434384ac811f021cab881bd041a15ec107800d00a6231c2318021008e177c047800d0a1e224442386a9042206148bc408f80e2014c2ee80b7024a3f8c0a9408780a600841f380470bae177c2ee81f3001a01c4359808711621ab435b8d030202023c38b88830c3e500c0718411042612b412d920b057d023e0068053008e008403885dd0d66177c2eb80871162040435681f3042e0854047828b0b5206dc905836b024a03dc05d8454811f00840f9808f25be0eb46ba408f801a014c023802100e2177435985df0bae021c458810107ce0f440f9808f12da3ce46f68f79044e3da2047cd83013236c46c98d851aa600ac04740998f7e04a404c8e331c7e37c40ad81ab0e9104a67df8fc31efa44840ad409980ee026439487250e9a1d7484c851f039104061f385df0bba0f442ba81b3118e16ac3fa846307020eb41cc8d151956340469f819f09a103be6918d0104863522043c00d0fe22bc488188490d5a1adc8e082bc8043011c042808704a2014c2ee83d1010a07cc03880ef0e263dc471b8fc11ffe008484540ef824a021477a800d00a6177c3728125010e011c04281f30d5245e4080408781ae011c02985d70bbe177404281f3001a01c405b8503024a048c45d87ef2a6a440cb4b85310cce09540439251228624f430f86b30a1e1ad4145848907d6470c1e5404780a617740428071016e) (ReplayFast.packedGroup 6 0xb0c26189150ca5004e0cd831b0d3a1aa497a8289051a1ab4192800d01e617dc2e880130e32091a2fbc0070ba333ac3788659067a112c12340f381e6066a2e6cda50402116e06382c7858e0b6a0cdc12503361ab435480210986116c10482011ba23bf4742838f0b1a3a3a22dceab1ba23bf47428e450fbe00ac652419b8246049409586ad0d521abc006866b16e6342c6fd873722ae0aa414f845b10de173410886590412182c1018fe32b721fcc0cd828b07f9066e0f1819b030917362af89630ce619ea2e5c55f12bd16ee1ae8ef48b63145c13742b5898600842d88021056a2dca2dbc6ad1a0d1236626848d187516d62da86d68b5b000c221457f9ade36541218da68aab10342774551939a07ec4fa829589720a52240d6f90a850b964fa81fb09720b944e68295852a0f02172c9f503f612e42a8884b09ee120489b866b05ca27e2240c48103f627d44d592b505061332240c5511096037c06e89f503f612e44fc884309ee564c3e691e10782273424089dd25ae10444ca44818aa2212c0fd89f50972564c3e691e10782273406f80dd1086044c24088a9132912062a8884b03f627d425c95930f9a47841e089cd0f7a044c280920901be037425f845f10860bccb2d8051050626ac89b85a908ea18f4b3e84a10902446a2a8c9f521464f440fd4541a9422152022c6d105fe1b0c0228fe28a7b2ff45fa92cd14dd149e0ac8d66892f26b421989b289171c2cb5a448991d243f2208c10d11510d5e17e95228337059c0cd431d892e125491b43198b5a496a084c16303aa0422185d249051d0bde03792b5223d066e7b98f15033635e2175c4bf05cf1ae42a886ba85b702744fc42c7813a00544d142a1813a2882123c09d136d08f63b3897a844b07ec07280e7132107ee123897d03f6262c11288d90e1625cc0ac80151db5089611e897905da091c4be898703f6262c34482a112f61b241668edf21ce3b844b98225130610c4b2a90ef0fa90a86176824712fa261c0fd898b0d120bf4150423d85da091c4be898703f6262c3448303047a25ec150c2672e1e4aec2f68155130508f60fd898b130e0bb467989810a061b2414883030d1220bc8a8884b047a1db4384958910da17b44448983058e4c54218897f2caa12dc3e489090f5e1714adf9482848f261c0fd898b05ce25ec0fd898b05e201c441786890e1a574ca6d87031122260c17684d90bd6242c8cb41fb83f625f4038809d048e173c2e5898105da261c150882d12e6016447a42a183f625f403882470b9e260404e82a10f4225ca150c987284625ea123c2470542260c4c384f7102a471c405919303f625f436395930a3211f425b86e712fe17b4b0b833d0aaa4ef2150c247102a471c0fd897d105e261c27b93d712fe13044e0851910961094218842905da26041a985a3117a1042123c6c72c8a261a0fdc1c1130d07b633a8a0883c3139c3b5884083830704185809d02b225cc16b87f922ee47bc18941c1891213dc18586e52e46003442581c112f60b443a1917704fe19ac89b8974838303c417b811901be0374450409d83820784161809d12fa00540f68972813b07040f0809d03db04945a5409d813a12e40e080b7058605640f689952b261b1c3e587d522da1e54b22848b0f6107b604e81c103c20b0c25c86e50d8e4b34ac98fc510961f3433591e1226e17dc141818483c3070416181c1013a07ec0f089792e461b1c476884a83c307ec0f0897d03820274966884b016e1b1c13b80e70232003409280df03da4a1c165873283db13dc25c881d103e208c8b691e1238e591465180ff0b9e27dc02889ef0c12438c4f893d713d9078604e81c105aa02dc3639487103a20948b687952c8a57442e281e1053e07b20fdc1fb013a26544c8894b12e507ee04e801512fa42bc4e641c1813a07040fd824705ba042c81796c712f1091e0e0824712f226440fd809d001a4b34631884b172e2732123c1fb0efa25cc0fd822f05b6483440e878305260a84412879522da1dc43be800d048e25f45cb86371095091e1398246854301c40fd877d16ea25f20fdc97b0382272c04e800d129642bc4ee8993259a2e5c42541c1838207ec4ee8015132603c44bd809d16860a1e165897083f7049492881c1013a13dc0fd92d7132907ee04e801518c625ca0e0c09d0d8e13dc143884b038225ec9c2945d0b8a07ea0e0c09d097e0a2427b82eb054212e496b81c10e224bbc958899700de263402b92b8838301c429c89a103ee172c2f58909133607041ab42a1813a13dc17592d712e50a1e3639151013b027442592cd130d0276092800d050e0b0c04e80df05f61cca143c9870542279c5b9877d13ae0bac4cf82dd097e0a2429389b325620a1c04b81f70e5a19dc2e58319063a0e0c2a0853c8a4f0a0c0b38f47063a3d3a143c68d05420a1c5b942a18dca02dc150807113760272282c12524911236141848c8697042c28284f7255a1b243e487a72b261cfcb86433d8b6e16e4038857f0a720b0c22d85fd0bca24cc2b0833d06360c9c1a592ed0012006409590df276a03821a5c16300e255741468526867b16dc2bf82c300e216e42f2894f0bce17f422d8539067a20c41a5889f024a519c976457f8b7616dc2dc80710bfa163c2f2855f0afe4a7a2dec45f00e224e438792ec8b7701c49e480710656101a2dbc0711f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1c029813d08de491c8814295850e011410c81590e2603ec3548ec7016e11d409e4287808a08640ac80fb050e1aa47638246850f02dc10c946d029908e62bc8d5c8433049410c413d851a0ce400a8a4316ca04f40ee422b9176155210cc0b700421c4c02280fb04324354262836b0caa10941d583dc843312fc22f87130c42011400680fb01ba037c23b871911c603346ba90bb0c8e2934346876b198e3354661858d195d07c62148a3283db2a2c3dc8a7483bb00541e4851c83ab15a413740f7802a4ccc512408185da07c42e84045821a02040228125061502768ac82a304020862022c12501021aa43508045013a2dcc17d8511001a03ec8a997012922213c399849f095203dc0ea86411b7e0aa415182012536160445a812b1e69075632a82091b7d03de25486a90d4203ec32686470986003415482a303aa080494d85810a8615941af88ab03790276040800d004202740a896d5015203dc1c2828f098a0734446409d8102027408685050cb905265278b7d267e2d8204ec0b7008a020413881490e160b6c0fd82a1013a27ac02a89da829b07ec425809d141905261458080828b126c231841e810326ec0408145029a2f9462e8045052a05220a6c0fb008a02040a28149001a077425f822b097207b4606814d1f8908ae0228081028a05240ee8be10efa30240f6c00d05f603b20eed2cd0a7e48ec16d4149951a2a44363822b03ba0b6a0a2c1450102011407d81ed04720a1c0a48ab2850f2adc8d082cb26b607ea11cc239050e0774150428797fa4bfc64d4239aca21f2c2ca816b05762fe40ee89da83db07b411c84f708fe0b2c9ad809c847354ac29e81dd013907b60f6952b14dd07b636381ed1016464c8c8823883db58ec0f6866b050e54ac53642878d8e12fc35f84ab0cfa0a1c8b241458102011407d89bb028a0a04139827914e608e6b918a6d029307740fd41459e161b1c0a28a8d029208ae8a88a8a82933c2c0a28a670d062a34363800d097e0524284881d22da58ec0a6c66b0d7e4ed425580351239052600682cb01d9051636383b104ee12fc5f084b91f8a19ac35f84ab0cfa5cc44b84143981a1baa09ec13d050608ec28e413d952229d43658b730042026454584250c6e217c32a412f87d604ba058c021098902063858045824a1c4c02283071fc501961768097052a23fa022c7132e2217a40a2813d0e26003407d806509d224ac01080450102115422b80b1006a51a2040c14501d604f4006808126e600d4058845306a60382040c02109d200341d0946908a600c405840458e26019437985e91256008402280f1027a03ec2a88eef1dda3bc431182ed012e0aec47f40658bd205140a180eb01e204f4254849f09321c4c3448511001a03ec38480650292144420a845526c2140c277808107c21c54018863c82931ccc38986890e12008416f8417113d01963448709001a2dcc1048fd322461afc1478065016210541154065801a0534115814900ca1152115cb730472258c16f812b16d901162f4814501d604f425484990e261a2400684252e22106c384835d04560d342818b730412011411c896305bd0d76212800d01f61174058835d0bee4e921a6c021084a0034115850305be0fcc040834c8837109438984e90de624ac20d80210ed208aa2fbc0650fd517a6389830712e11746605933f18ad17360a881fa86d7191c1b545cbacea18dc05b8afc8b77366c9fd8d6c80ab12e402a459f98161df462f453f980e31646be8a8a8a7733641218ccc851b368400a8263a82a2afa11ac7ef054903ee35286b301f6079e092805281f71a9407d8071064e0b0c29d81e7043f179c0f5c8bb03d654d4333889f051a091429f41e781f614ec19481e700e103ee07d8263043e035c85b955e843f08d410f451d98124cfc62a4263824a1acc11a80fb0df61bcc05b88bb0042143c881812b23b6130c08482090406147401881b9018e098a14ec28304fe026211ac0fb16e60a8c14e970f032a130a064d46d01be0e7c23b80c881f703ec11a87130d66169432785a3024a167c6ba806f014a03322cfc125026e1734131c199030908d608680fb054608d434f82630d62144445d932f095a1c4c2d1837f2d36440a11ac00d000e08d207dc0fb0985042686e84c4811345e40844025804a022229dc3270c9207da21ec25328150f6625f800d08be51b406f80dd0e3211dc3b580cd10aa21041d081cd0166591c22743d5869a22820a4c00d021a02ec0a4873308aa167c22940a38026003434e86a922ae14ec1ec85fb12ee07f421e85e9001200640eb855f100a197c1ea91290bca028c0ac43d9802612f435686a90026003421e81cf039a197c0fe855f171e224439e884710aa07fc1be83d88a77004c276843d097909a62af88490a1e201449c82fd04d10db628b836c887b1aa4682820725150ad686e8022851b10f429d4213ac7e115c2dd40f3910a0e12009c19b06360a3400980f3064a00341098019013e1cbcb8b88e30a71084e0cd82c300260034038831b042621541ff81d90569084e01e80410426245410d40f3806201c403495132d5a0104109821b05862452009c19b0d520c94009853900e204ac144873701e50a26271965f10de58e2079c123025601c42e588fa8027066c18d869d0d524bd414686ad064a004c28d824700e256ec063809f067a) (ReplayFast.packedGroup 6 0x42600782a480d300c4038806900de078c01f95330d120192076c00f01c200d41094065801a02dc07680650612042414780b103fe07340de803102f504260768065016e0c24288800f097e008400686c10d762e9c25586790ace073c2624065816e12fc007806481db02dc25f800f01da019634686c10d72036c03240ed801e0084076907d20f204243188ff0821302dc084809707d20bb447f859f1296015461a40ed816e024600680ed0be5019608480b7097e0084007829503de02442f9907d20f23fc43188064853b003c2f9834e83df0a5405b829d2d120a3c2f981ee853b003c25f868d00261b0214ac0b7097e003c184868d0513066c3604109801e1f9c010800d063e008400786530cb602dc28084bf0fce117c00686b90946048c86588a30dae1db4433810906f1036e0d7868d01b62dcc01080f1021a0fb40788259029e080426140db824a036a0d7c0f112e2094c0d7428789820c3cb5e426983fa130c00788ee84cb3f7c6438fe4848f148447f408383b254542f38082821f043c096423f8abe15ea11ccf5120a6091481942298a5214c42d5421f801e117c25f82eb074651b20f9c4bf0991059e0078e8502ce010a0f7c00f066d07460078125054906be092800f09e1061668284d90d12242c445910482df179c2bb41579f06179a09bc00f080e01c2055c6490c82551c45a405380e2003c02984bd03fa16e4388880480a7161c02982b31f8d014e038805301560cf4281800f01ae04dc1f287a52add04de0388053015616e409b833d0a06003c096832b02ae16bc09780e11f7600c40d7832f10962d144d9413780a60cf42c38d0300e202ac2dc833d09fe117c00783e507ce32ec27782b30cce16f4462412f978224d2055c4ed09c2139c26d82b11271014e0fe800f801e01c4193813703ee02ac02980d7054643b410f4053801e0c9c1948053001e0b0c00780ab064e04dc0fb853900e2140c2f3828907ea33e423a812f00e20b0c16441378e22003a097c70d0ffd003e092800e81f7005407d8b2f15f6318cb528b3315d60a2cae3924681f74cfc33a916115f9022625f9366808b2d14425402f8a1a104a007c00f008a03ec017802101121aa41458137016e440c09784c5068e3aa475885f30e1602041c78209040606140b74137801e022414586b50d521a84017802101f604dc262416f9cfa39fc7358e410a8e18c40b74137839604da0c2c1d104863bec78081851d19074675b8eb91d120616318858c826f117c0069103030a06f40e8876b026d074629d8cc2830b05cc09bc1cd10a902260178021001e011400680fb0376070c0208031026e1a9c05b87ef098a0ba496a92750112117c2be8168811303ec007802f008a070c0188137016e008426292d50fde06ec0978faf040602242f941698cee19e442a81d10a8504de05b80532206324c990412f808a03ec18486fb01131c2c1c78080805f2dcc6df82a3005e3aa47378e9b0d5208fc74e402f878e00bc5d287130c8219345b98dbf055204ac08980fb011207a473e8cc1045239ea044c3c7005e2dcc6df82a9054604ac5d28113195a0d1c09786a902d100be5b98dbf05522e942dc82a302560034017805310de09a2017c50f16e636fc15482a3174a044c00680fb00260d1c0448ea903d2158473e8cc11cf21a2438581bf0b1e08241088e4104fa39ea007c00d005e143c092800f0da204dc22f81850042044c0958dbf21fe04bc134946c830b2e9405b4137801e0114092802f01f602dc5d285c500863574763865d0dde5b9a021c40313822b1c00a8b64801f0114017800f00861c2c040404396e60084092802f0a1e003426281cd10aa04dc05280c7008600fc344835a826f00345b98021098a073442a8137005e143c0c2803f007a01bc02095330df2086a0c2c00f008a049401780fb1aba091a09bc0df08be003c5b98045024a00bc287800d01f6183c37b81f3097e22241ec8238801f2dcc0108045024a00bc287800d01f618841c786f7001e117c25f80df11120f642bc8d5d0309003e0178b730042011409280fb071e187437d800f04e209d40ee842503de04dc0668f33249d077614e83ca801f01140ee83cb03ba4cdc0178b730042011409280fb071e187437d8371001a003c01a8ec7098a4c8432e820306d9077699b802f16e60084022812501f60e3c30e86fb001a10940f78fd5026e033432e8f330062083c1b6400f852a0a1c00a800f01320774132428783164ccc3c6879322da471c14390a30b950a1eb2a8b2e801f2dcc01080150132147425c81dd1096003c143429596e60084111818b01322c3c28e84b903ba0394603848d12420a1e689814a84cb039424642478e1607ce565801516d104f60638f3d019900be09e824716e6044c38980fb025604945d28dbf0c9a190415482a300a60ba46b5886f066a04bc1e881691d463a747378ea1005e3a9a0b4cba516e636fc15182e900a60cd41e887130c9a35ac32080fb04ca05a40f481f31b92162c6e642658e262e945b98dbf05460a7c739882904ca0b6a123c13d16e6044c38980fb0d5204ac0928ba51b7e193432082a905460cb4754834703d239f46618cc104533a0409782291cf1086633a8ac6827b1c4c02280fb043205641438295027a197435082471aba01bc0198069282205f468389b5198a226c664413d816e)) (q (ReplayFast.packedGroup 6 0x41f481f8627051e41fc0db8209024a031c2a8405580860214038800d00aa29d454584f7011a28b4002897c8133061444496b4811b0034007919516a22a44335818480ab13cc233824b0026021403882ed14ea026433a8b51084a10c40c5855113b22a22021c08500e202340218055046207b40428071011a010c02a823105960274603853f2d8e0c1c0c5409d811a0214038804300aa4bfc040c23117be1ee45e74055810a01c400982cb011a010c02a8015010209245a18a2914ca29b4a9c8425086207ec4ec8a6a81030054165808d038a020404e80b718562cbc3be8307193502de0e282cb011a0204162809d94fe2abc31b822f1fce202a040c27305964684165808d1686005404280710026010c02a81c514fa28d411784f705261e143c1878103f6471c3c6880b02a2144c3bb9351152e29249c5814a80ab025c47f82ed07d2091c02a912e80870234042812500d2435404e8259051635d45ca89bb011a004c0428071001e02041e580430c663aaa04ec125001e0a940428069011a004c00787d92a6a3ccc35d9609045102360468207001e556404281cf00e212fc344928b0d9a08dc15e800f024a0272046c085039a0234006812501be04ea046c00d010a073c280807100ca12fc2ad88b1002607fc1038205039a003c52680b722761f6400680df011902de0428071001e1ab421e828b04b603bc10f406f80560642009c08500e200340e680b7002601bc22f80dd28da12fc092885501be220440480650d46168c2ce90b9010a241c038800f01b60294080d4450a9d036eadc80c9810a01c4163406f802602dc08081af0026003c080970b016e021403880c900de10f415f40c98026003c08080b704aa0afa037c013001e04048258085004201c40378657043610941d480c9079501be06d80850b46003c080970b00e208243228125019a116c66e806e81b7004c00781012096021401080710ca6196c101842501b5040600980b70c4202140108071001e59ac3299353040e082410190832d3203ce2f981c88027004c05b40db8796146c12e80c9801e37f205bc085039e032405b859d01b653140e840b7819202dc0428021001a003c329865b0412080c3058425090e06ec435808500e20f2c071c1251fc5032605b8085039a0084038800f01c6194c32d8203084a121c0dd80c906de054a071c0b7010a073c0108071001a003c2d285a30b3a22c435e91d922760324a6e820104d205f4b4c8425079635d477f40b7810a073c010800f040e07fc32986570b4a167406d80b701c60c0406440e3810a1094038800f079603cc3cd40b7810a073c010800f040e194c2ce80db001a165c2a188b10cae109443a85a503fe08140388661016e038c18083cb010a01c40078f7501e707747848f4e81c70214010800f0ca6003443a8071061204fc15240b7810a01c413583092d3a053204ec0130549021604e8085024a1f64007819b05490276042809d16e5021607180b7058602143bf833d0a060c9400985e7001e1cdc11584f081c70b0c042832500260c6c007800d1122253c2784085816e0cf4006800f03ee17642f78085016e0b0c2dc840d2a2a079a042c0b7067a07dc16185030b72003c980808510de1cdc0414085816e0b0c19e85030b72003c0428737056d036e006800f0e5a12fc24040b78586179c05b843b03d60e0a05bc43b0fb204ac16185e7001e33e409281230a560ccc2e082f12a29027606d85c5001e038c35d829f016e0aa415382a3001a03cc092857b0b1e03bc095876d013a040414791430422201c815816d1b4a4eb41bd409d801e038c35d80b70d1a0a2c04e816681e70a7c079856128da176407180b7001e4e0415482a7054604ac08486b901de12ac24e84ef1e6a289c83d86110cb204944b895a9081e116a084c0e3053e02dc00782a9054e0a8c248849309321d6479a8a270c221964207814f02b213c2079c5b901c602dc15182a925360a9c006800f0bca22c435c8139092608445d940e3816e0a8c154929b001a036c2dc855906a224d206dc52d016d036630288b1274e150a064c00f13fe0a8c8814069816e01c4007812500d20324881828f0549032603481250212003c06c86ad01920e9ca368f3309e10326092806901b2042435683810042003c0648f031ba23a142788eeb04aa0f6caf384d081b31a3409284c1016e003c06c40c98d1a049426080b7001e032406cc2350d790326092806902120e5401a868d016e01c4006800f0d5a036c09480e301b24c8406b80c92889038e0078069024a042435684f080d316a409280e3001e01a45df80f302f70384b7380350c7903ce00785a9024a01a444b80b7258e440c005802100e2003c07984c480d304240bd806700d105ee07183ff001e1304038800d0369042607184c100e20034007817b07fe04240dac289094e22c42b1863c82f7003c17341098042003c07181e300620384799812b098202dc1ff81091ae2227436087e30ffe1ff49a685631e390426038819a81c701c400780651ae2066c44b40db81b60a3a037c06f036a06dc2d0802100e2003c01895a909863ea488e872d01c60e643468689149901a6038800f19ba01a4ad480650d12038a034c071001e130403486c103361ae2034c0b7001e01c466e8069258e440c01880210d12019407081090d3a130c079c0f30661) (q (ReplayFast.packedGroup 6 0xd7e000894c86bb00046ec4351800234ea1a7c00109050d3600093b0868f00046a8434180022e0a19ec00111710ce60008820866f0004935433580024ea2199c00110e50cc60009648865f0004482432d80024522195c0012bb90ca6000866c864f000465d432580022d1a191c001209d0c7e0008fba86370004938430f80022142185c0011a310c1e000918285e3000489442eb80021f6a174c001196d0b9e0008dee85bf000478642db8002389216ac0011a610b260008f96858f00047ab42c5800238aa161c00120c50afe0009050857b000482942b98002388215bc00120990ac6000905a855b00047ee42a9800234b2153c0011cb90a9600090608547000483342a1800238a214fc00120e10a760008ed6852f00047ae429580023772149c0011ea50a360008f508513000473a427780023d12135c0011c2509a6000901a84c70004687425b80023442124c0012021091e0009018848b000476742378002329a11ac00119a104b6000812c83eb00040fa42318002367a117c00120b908ae0008fe084530004834421f800240da10cc0011b4d084e0008f5a83fb000476c41f780023e020f9c0011e5907be0008fde83db000471141eb800237120f3c0011ea907760008e4e83a300047c641b780023a7a0dac0011ac106ce0009034835f000475f419b800238020c8c0011b1106360008e5e831300046dc418180023ed20b6c0011ab1059e0008e5882a700047e6414f800238620a6c0011b2d05160008e5282870004716413b8002419209cc00120d504de0008f988257000481e4129800236a2092c00120e5048e0008e6080e300047f4405380024152012c02500e2014c01081098002020c41b41019b42501c13140fb80023b4207bc001097903c60008d3280f7000403d404b86fa12b4025858081df000414b40ed80023b6a075c0011dee16e4200800127921772071c001278e3f840c48f5681b700040c640c986060db205bc2ff0aad02c63639630815726ac4d382d5059a1a844db8edd13510076000801c813b000429a409980024f0a041c0010abe12f465d87a50b721794042809901061f0c265809d055a00043e18b8f0cbe43da04ec001010a020c9e4800100a604dc1918b4c8107000404284bd0b72157c2f287a519760d042818082812300049e440838b7220142af809101060bc444a4099800212f42dc88050abe1794042847508e64f24000864d00a6132c1f740918b7220143858082810b000425e85b90abe1794281880527921e9465d83410e161a6404181d30122021445a40918002044c35485af097a14c432f866104660ae40ff91a904e9021e0068542810b021442a8b8e810b06040554077893a0512034c497135d01960008ed2809300049934043800220da012c32b026d008600081fc802b00c40f9401389c21daa007c0870b75001603b8024800300040078d0b0161000604281cb008600040928fe301520214021800112e203ac0928069093200341ef84ab009204ac009802101d90006002804300260214038800f0122019404e8099002a000405b81251d5502de0078223051a0a2c0b88d2480030214010800f1fe238c483e8f6304461724000899c802b00540078aff16724c4463189b92101026604e80650122001400a8043002602dc04c800d001e19d40c28b30816f024434a8043001e1c0c366950b0b7e02740328005002a004c04c8675016e59443ea8795121e005433a80b7001a003c0c282190dc603ea05bc00d001e061451a409d80ca02440028043002619ac04cc015001e026468280b7013a0bb205bc4b929ca3f143638b00813b13dc00a80850042003c5158a3b235a0b448af88151fe241f423e91c70c66145204cc4f7002a003c36286dd102a205c8e387952ca20bb42898a2f258e03da032c091000a00540218085001a003c57e8099146e4cfc59780651112542a032c015146e0a04038800f00ca2cdc35682d1207d0266002801515fa004c04b8091008602641688b37001a003c0c283bc81330214038800f1fe23d8c8408223048a100c145903e8123001400a8043001e02445768afd059a08bc81293ab2d120262048c08500e2010c0028091053902660428071001e440c19840918122005400793ab024a49f427b91ad102a20448e387732ca21f5c5144091802a28ac15d8ae2811b03c4850408180ea01ba02ac68d07ed0016042807100aa0014040800f011a0a2c09282a50fb219fa046c08500e20014046800f024a01a486a823b1aea561a002c04300260214038800d0122019404c800505c9026604c8501097e156c042800d039e22c422f808500e2003400780df01ba23a423b81008133140425f855b010a003400780c9039e026410d856f073224f433b850d024a22c41ec40998a0212fc2ad800d001e15d42a1872d036601a411440918a02010c00786892d6a242c39e408d80aa010c0428071001a003c5f08a8d0a3a1404346890b11220214038805517c230240098097008600840e2800f18ba26ec585810b2a8a41647f8907d0f06189c40e814280ab02140388055151a01540428071011a147202ac043010a01c402a8091001e5b6457286c51a09024602a808d0496010c0428071001e301c29f91712d6a062c10480e2811b010c006800f013209dc1258043002602140108071001e01942cf80911fe2) (ReplayFast.packedGroup 6 0x94014826f040217fc0424029804a0c0419781590a4e391477e8eeb1e0a00a475540bb8cc2059412a840480930084029800b0092190c07b8209040e047406585ff0175012600580530042177403480490bb6597c32c80fd0fce0d84310811d022e1114092851b1952068c3579214824b04e41e5829702864dfc14f411788a2009400b80ec81fb00842ed800d009201a4464800b111e19ec25f86c1004a0034147817f0b020df442a80d9839a03da024c0690042176c006800b0092181406c888e80930094051800b001a014c01085dd119201a488282510d76188401285530092094c12a8d83029203d40e4810105a204a49ad823c80d300842ed85dd001a168c2cb888f00d212fc33b90b9276901a601280210c96168c2ee805300160d2403486ad051e012412a8d8300e20ac414b8143035604ea07ac02516ce2d8c5b28b5708a610cca9c40698146002c02980210bba168c32580f5087603dc012813b1dfe01a423480cb0202081411c40f5887600340108597111e197c32585a30bba014c005834101ee049c08f813b06a23bfc295806915a6170a079c02502b20d0205dc025010b056407640538042175400688c90016021432580bb0d8212fc02940bb804a0214321864b001a232400580bb111e0eac0c1828e81b300948eb831d04a102ee042800b0c961f9c321923f0a3e078a042c5db0baa003446485dd0016021430586110c7e18143f380530176005435c40bb8fce226432f86af247e0ebc25081e32dce4d3407b8127041204f2042c00d0bba19642cb93cb111e168c00580850d5a51b491f40858b461cb491f4053801a237c91f400b8b4a002c05180850516024402981b1001a03dc10482070396073405d810d0062155a05dc0250c4203ca029c0530379021600585a500d706ec029c20301ed002e005800d0b4a194c5d383fb00a61f9c06c85b901ed014e2d286530cb2002c00692b307f617c445380a3171e1f0c44e83ff0d0e124c24c80bb00d6070c0628861018204b408b805303960f7a029c0252892014a035c5a50ca601ac04240bb81761792042c9b1038501ae1fd84c11139002e2d28653051601ac00586af001a12549d38091111e021426c929b2206024421d4085804a00342d286530cb201ac0058495274e124c25f80910bb6175442680f502260214431812d02b2111409f40f5804a028c14580f507c2014e2f9830900a503d62d286530cb20a2c035800b098212fc3578495274e0244426800d111e114407b95a9220606f494d82012c2502ee28183e30bb24cdc1ed809b107101ae00680911191002e2d286590ca6028c00686b927b2002c288810d00d621342ea88a7010a545407e8b8f0a6203d409284ef028202ec21184a9024e434a0a0c659109a194c2ea81250282003432c884d01ee07fc0de8f3d0b4e01846e58450828302bc0e690c4824b049409fd337079d049626b810d0a22102c256813f025903d601285a50d72002c03580a301fa0a2c335935b07f9021617d81cb08b20f22035c0250b4a0214329400b801600942d28653010a1ae2005c0250b4a194c9ec828b0cb2028c453806b000e002c07a81f5039617cc1848031037a0494222851f06a2441a035c0250b4a194c35c80fd171e14c49ec88a705161964051806b01ee072c0ff85f300a5049601296be80d70a2c2d2800d037a0494269876b24ea12b479e839b088a01aa092c1410ed61384092414190820496012825d025903f62d286530baa4f6432c800d0a021f9c2a180d906fa05d41ba8401037a03144de40a3804a1a2438580fd024a169435c80a30d81049601281252e160a3a092c00d01fa4a3c3078874823b009413a828f025503f607e84bf09221c2c287860f130a514c26c84ed02dd03f607e81410bda100c08e84c1097e1c2c34480ed049a0e64ac88ba904f20b2c09583130d5e1e2c09287af0cea3e3a1cccc151856307c3da8c24849b1b24126414181fa100c08e84c1097e1c2c4c294530d8a03b40a0824d87320934557813b0502468c2288151165d0e661cc96d925561d041584141982a30ac4868a7e81fb009424a870b001a03f48b7860d09d2122c211814101d9100e26084bf095e1244385850f19de136427686d1080605be0b783e888071b148a8840282df342c99b816e8807052cb1885c52a76100a08ec70b22ae12fc25780210b8a009408e80252c6627046034453804a30ec60087b9187910f62e796308877072c0fa441f88c614c43cb851a8837009413a441796aa00945a78a3f05020a3c0d78417157a05444d34417804a2dac5a74415804a0a3a11fc0f7047e00820bdc0d302f5104e26c84ed0259103eaea857a804b009403d415781060082000c00102ad09960008264880f00043a544038002319211cc001047110060008540821f0004087431980020c621fbc0010afd0fd600085ae87e7000487b435780020d5a1e6c00107990fb6000856c87d300044814233800208ca1f0c0010a990f7e000847a87bb000420343db80023e921e5c00119010f26000895c878f00045c543bd80025c621d8c00109d50e8e00089768743000449243998002244203ec00100f90e3e0008d5e870b00044b74383800225aa1bdc0010da90de600087a4835300040d441f9800207e21b8c0010f890dbe000956c849f0004127436d80023faa1b5c0011d5d)))) (q (q (ReplayFast.packedGroup 6 0x46607b81d3001a1da4ab380090022158438588b127f22ee4a3f872f2e720d4c1434117804a03dc00687690ac213641d1809b056612943058049021200d401180d30bea0a3a083c67503f903f601284d30a22056409640b78766005a049d2a3002d022ea7c802080b30bfc1958119041602da00bc093002e04fc07e8b1900b2305c0458107059a23fc8e28a02820f04fc094801716860bb207ec059002e04fc0498c17059e04a4b6382ec8127028c045c129026a022c09f805901263062045c135027e2c6c5028151153a016460c96d52d4a2fb202cc059011604a409a84b915390166045813500b22c6c045813505f64d6c5024059827e022c0948113026a184c5f682f506f604940458059025204d463485cf0042270463b85010ae5022e051813f002e022c58c812501760162045c017027e04d463e812900b2041c183811711fe452c1764059826a016407e808b01462c6a045c12902ce022a07ec017026a099c63e408b84ce04d454e4059879204d436884d907c2281200bc059002e099c07e808b00b22bd4b8880fd13bd005e09f801704e6047402c80fd028629dc08381fa828704fc09482212b6604fa08ec13f0252088400b808b229628ba07ec129027e03f400b96a512fd03f6094808b023a005c09f96a5145d005e00b808b15ce03f408ed71100b103f600b89ce811704a400b808b00b204fc344816517a203f40df408b827e04a416980590116006c133408b811604a409f8a7705a62842045c1292cca04fa02cc129026a005c5f6813f05762a7200bc621002e02ec012862101161c4c09a811d1832044c4a2813f00b2088c5b8828b02e20bd427c837b00aa1b4c3714059827e022c09a812902922a7200bc0250c42022c3898129026a047460c80ed00b2005a08ec08b026a047400bc0171635047609f808b026a024e5ec8a9c802f00940458621021a49444618143002e115408e408b827e1a540aa8093011605d40b78155012604fc045812919e62c4419284ed2b1105be0aa8093145e00940aa813f0126022c0948695097205640b78175a5762bd20b7c13f011633ccb198b110b8a1d920aac695027e04a40b2816f2afe03f62f6813f04ce4aec0aa80fc82df29dc094816796d604fa0b2c2cf02161b244b28edf21ce1e0488c916881270cec04991db238a092c09f81290c4248840a180fd115a25fc4878164826b00940b386e50e2604d40764167826a00a40764135826a059c2e68a2e82cf02c40944165804a05644d6893f139d04d609a8131027d04d609f816504e61b9409a8a6882cb04fc170812882931c1cb284143825221dcb4d80fc827f00940948a850972564c3e691e1027e0f045ed413f804a04a409f8a850972564c3e5859502d630ec48f80dd01be104209fc025027e27b20a0d5890c3a13a427694d32b5600940ac82f7064a115a09fc025160604fc0128129150a12e46208141186e13d4363959325ae517460085c50b9e25820a0c025150a04a41de8959180104fe0128b030252247c2878689014630fc27b814108be140425f8a85097203949c287c90f96439c8b6814322ea04cc1658093029230048b894e52b5e04fc1798bdb0cd6037c02883d901ba061439c80cb023e1bcc10880208293044c1de92bb06dd050e0128129099e042c6518267180105060128129168a30ea09fd24b004102c625c80b1027b17140104135804a1b1c094917d05c24544335827f152e44dc5224129804a30f409a8c15027a04a458b82fb26b6280209ec025187a04d460a81130a1e1b44344826706ae33bc0df8209012e088413181450042163c10883eb032a07bc0cd82ad04fa0c7a09ac025187a04f409a8b16827b04f463d9711140104f60128c3d1282280409e8b17076231cc1688a9e827b009461e813597b22a62092c125245204d2092c3bd024a025a09ac3bd025304a454c41258c42044c1de812505ae0b4c63d8beb04ce1a4c119823f0eda0d7433a8c72824b0ef454c80e5024a04a60988c7a824b04d4133411d804a1c4c09d41178442280a045cb17023a2c6408b8ae701160a2c51789c91585022e012811d132e03f458c8431024a113c1e88a2f2ca20a043ea81af029e1e541d480c52666059c045814c824b06cc1408a2e823b045c0518ae7145e009458d84f72ca21f2c8b696630b8a44fc33587d50f2a19d46318b1515ea44dc561912512c1045e58b82bb145d03f663680fd162624ec08b83b113f9045e493959318d61f2c2ca816b152903f608b80fd1821045e0128c39023a31c49848a9481fb03f408b411d952a00949148c6f0da230e408e82d317d213e4b2882210e0d047601280e5097248a46378c390fd20a04ab18266822f318427a92d718e233cc0518c6e81fb00941de8c11021630e41679175152902ee2c78020809f038c0fb81a105bd001e005953504a614dc00381db0c820082003d5350a52035c145800b0d6a1aa435982710d1a028c00683e9010a0364003802310aa00c401a851b2cba052407a840716de2d643e98a44800f0094006800721aa10449da8365009e21640ac8234810b002c034c64d0041014e01282e480930df42c84029851206dc01081eb0c921904032829d0a9606843ef937d2219002e04880250016003402980210bba23242ea85db00d2012426088df0d720a3c05d880107660b8c9b9864301ee) (q (ReplayFast.packedGroup 6 0xcdc346801506e2023402f800f019e01fc06b8201040a16c2046c57909c203f2007c33700620034066805f07360eb4187817b033e043a003c00f082a03dc0038065040a0232003c00700ca02b400d4007800e02d405e8334800f019404a8007001e019420980f7082a01fc10082090d1a1fdc137833f01a2008406380e2800f003c0328413220603dc12a82090fee001c0a180e3972a040477340c78c9a050a007c00f016b019404ac20501ed003e01080f7001e019405a80df018e0c942768113041201643fb80ef0129031e2c79501171e010c0e59534816b03dc2dc806500fe003c00680b510aa2104087832509b2178410483fb013b1fdc0a1400f81ee003c20d808d013a03cc05ec3dd03950276010806501a20fb4326820100a9003e1968065001a006c06880b5061e02f400d806501ee003c100820900420fd42dc94cb064a027448d84ed0fee0252007c01b001a02d418780d1084a0cb4007828702ea06ac33a91eb1b8d02f6226844b01ee0804005864d0c9e065c1b5896101e902d69cd801a812b0664080834680cb031c00d40598b0a006a029c56b031e4dc2027c38b05590116071804f059100961d98407002d006e022806500b226440fd8025003623fc05180bc8037011403289d7016a01644c8801b012a014a00dc02503f6594405a804500b201944c8944f0036079417740bd8262276a05ac04500b201944c881fb004a272c8dc90e70f9259444eb4065804a02f416980b503f609ec02c8045044a056405182bb012e3dfc03d8245035e131c1e386b32a96188c03240bd83f6009402c82bb133d02d6012952b00b20c1c4d140af8042547407b4095804a01640ac8267044206da029c045004a0b4c16b89da808b011402c8158808b07ec022868d004a0a0411a80ed035e0a2c35486b30d6a041c032884b23a606d414481a7136501160228053060d0116029802500b2268c0e08c63008a02bc4c940538a1e00943468059008a117c25f81fb01be59443e691e102920a0407681af05161acc2bc8065036a06b4909898c804b02d402c81fd046600941de8238804b05040f580bd03ee014c11980b50a0602542f58025004212bc258830306aa212a04ac05902b201640fe810b0d9202f40a0810503d607dc11984f703f612e407293852cb61f243e590e70f0245b40998095235a24241418241036e0a6c2e3875e82830094029868902824aec11c414180b207f408580bd00a608cc27b80b503f64e143e490e72c320b940a040bd80a65c2c01240b584ea014c10580b5084a08cc0a38429097607aa05ac0530416028c0fb85c9046601640fd815909722d14484884b047202be06f80dd06610166057824b004a02bc05a80bd00b2092c086851113ce0b34116884b04f24cac881838f0492091c37a86fb0d52219ca29946d2a420082116c4fb0cea123a02cc0b50672035c17f970f015e07ec13d822d049659cc347805911aa212a02cc33901ae0c4417f85110a02037c25f83290e8a016205ec1fb057602ba05ac1fb015e54ac15d8a20815f0434057823d1076275c27b80b513b60704b918c6308fe212c4e582cb01ba0c6c06f81d307a902d605180af065607ec47f823d13ae20ec25c81492ca208843e591a704ce16548b689d3139605ac218963329ca4d4442586270cd6274498a876d22f60a92057c0af03f602d442592cd168a288205ac10d017a2062057c10d10320bac18280b5015e07ec42a884b168a0be2195c14300f50c761b98016861300242ee430780a607ec14080532cb604c451042fba39634bc18942f786aa00820a3c1470415057e10480f6800b057c00242f3803a1952012c0250aa108ee012823a841b0094106418b804a062a0a3c025028d0416012810485cb009441a42e3804a17ca080c02502010b7e01291368567009461442b1804a551214fc02528350a760129408852f00949e9428f804a24ba143c02516cd09d6012884282b300940ac425d804a312a128c025160909360128c46847b00944e64239804a2772119c02513e9082e01289ee83fb00944ca41f7804a27da0fac025151107ae01289f083b7009462741c9804a2a2a0e1c02518a906fe0128ac0835700945b241a3804a2a1a0c2c0251519060e0128a9082eb0094521416f804a2d5a0b3c025179d05960128a7482ab00946044143804a1c4a09fc025161504d60128b0c825300945844125804a28b208cc0250611045e0128c568157009462e404b804a302a004c0090033136c27384e109da008407b81131271002600480210ac2174c048800d01560f6c324831f07ce026419386410e1622c4206810905161aa401a804b12662ee40088019266e12241a9801706fe0e341ad83f7267211a44de404b812200842b085d3001a02ac1ed870b081a042401a86b5116219241bc83270c8220fc0258119006a0034223400980120f9c0104009801202ae193802106f20faa04dc4c113e50026004811701ee00343b4856109be139426c80ab0746026c252860b009200d4011811981a6217406e83668157009408b80f7001a1da427284df09b243fc362801103a601fc4588091014619042da840d021209c435a83252912056440c81fb05ca107c4db80ab17fd002600481178ed203ae32480ea801300343b484e509be136487f84e908d6045c004801910ca046408ec6410121) (ReplayFast.packedGroup 6 0x1bcc44483eb28d902c631082f6814702a451580a301d2299427b8b4514fa02c418a878d0f261f448b691c7099e1b7433591e48163088c520830305160d1a051c6210655001605480bb000a012c05180b3145602c458040b3800a012c05180bb05ae04ac5414005817603a4186800515c6596c53240058176088c002828b0275001607386890a1e088c11080bb000a12fc22f82cb001a0cb4098876b018a0c8c42a8439086202cc0338b5a81cf088c11080bb000a0b2c00682e302021a34145817102620cb41368061017e1dea002c0e9000a2b8c5e989c514c90016002828b02ee088c025800b0d6607e4002828b02ee088c025821d000e002c35986b5018a039c11781a103cd039e05180e700420fa444c40e7884a10640a784290866039c1598af8829f50d461040058d1a0b2c002814f00c205c4b5e826c829f0c34165836d02ee088c025814d043e068413b414d8c920082002c2cb06da0c340a69609029e00140c081770446064c0d4804b03a2193c069417796ba29044e28abe82ab008c28b952482630c340a78131027729040958abe82630c340a6800905961a34006817710aa00140e6818082570c34b2d40f5863a1084308804a81d302a405d8131017604acb3282d301d209cc17091cb06262a0c26387930146471c02580f523c904e6051804a825709cc05480bb025612c49898131857628aa095c0bb14fa599457d40e782720c7409d40bb81ce2d7c0aa80bb025604c4111813dae16012a098cb5f02aa29fc142813100f6054c35981f8826302ec346812b000e29fc0548afd01ca03142878b5f122605540519683067a012c131807118561acc35a82650a0200c406e876b0de60ad407b412b82aa29fc0548afd026230ca08bc0fd027502ee0aa8bd5017654ac61940bb82aa2f5453f80a30175039e0aa80e717aa045c05d8a7e822f039c5ea80a915fa05540518c332a0e462c41287952c5629fa073c28b14fe0c84033805d01522bf4072891302aa04c4b418281186604ac0d78c2b0e16012c062815303662154110842f0166309205dc04b057602ec96782d304f6039c7bf82fb0626131c335878f097e552c9da91e10b92286409a8c1e81770aec0548afc812f117c027404b8152025c05d84f705da4e143e58595009605ac08b40d1863a1072025c09709ee0bb49c287cd23c212e402583c111fd012e04b80bb05da12e4147832b01a2012c089c13d2c650346181850108be1a2428792bb0d26044c3de88bf06dd006e068801a826704cc00d406380c6006a033c0670035017e02f801a831f112c00d417b887e006a061c0c300350306060801a818b031400d406180c2006a02ec05d00350296052801a813f027c00d40bf817e006a054c0a9003505d6250902682b313840f0400583be00120a8c691030502263468088803f007c283414787020d9a0a0c38106c5005e1db801682770ebc00b41398882005a09bc39f002d04d61a980168267112400b406380c6005a096c39b002d048e1cb801682430e5400b406780ce005a087c359002d04362cc801682130e9c00b4107874a005a02fc05f002d04161bb801681fb0dd400b40f38982005a046c161011902ee176809716d6025c17680bb11fe0aec09a40bb803602ec04b82ed2ca21f2c2ca88a502d62cc428092090f9e02ba05dc017012e02ec27b84b701e6117c28a8b3127a20bb205dc017065603f405d8267002e12dc08240fd896e564c3e487af01fa041609e812081fb140c195850f0da2044cabf875b09de17b4adb8b2a81e712dcac987cb22da006c452832b086610b45918b2b0eca46f42e2856102421b6c94180f281eb19ac17d40f38c2e55fa069c2010197032c00d40698766005c06980f300d2363a079c387071a3632069c3b301a6005a077c2b9052607a415640e3806207fc02083f301ae0cca069cff71b220e247fa40cf857a0a341218246819b073c07b40bd9bca36cc3c48dd28153054405480cd00ca04340a8812d0a0200c4060846c816b18fc43a40a79b5e3a1c7b94095859a0b640df408d83fe0c5a045c543108e19dc94d407f823e0842034cff307163fda027c4bf2262215201ec13b026e048c03881390c6a4fb200cc3b5002d002601080f7007a002400c80250ac215ea021c23705520e2c16a4019801201ec00c8379064e050c02186d102260842021c009003208fc2dc83e71a064cdc0ec40198b1e0026048803d003619340128009003100f62dc80eb12690076379814280270644027822a801f01a4012801b001e004c07b801981960bcc2b08a388027009400d800f01960034009865501ee01fc1c29335006a037423792528027190400e400f8012029c2ee8bb50985001e0078007006200340098337002a00640a1850f0d121dac0f08799079a0bc402380d323fe1afa00cc00f000e00c401e801905e2008406b8108807b022c003804301ee003c01e923f089a03340e58095065a01f2045c04301ee003c003803d247e168c22680cd0402121a01ec0070086004c006830f007a022a03ec23b050d011e010855f015d010e003800f002600c40f18337002a1404046834d008e1a6402140138036003c003802107f6003407b85b911620cdc00a807d0a020c3c009812c80fb003c003802107f603dc2dc800d001648fc03e85e0815b033400d400f800e00c400680f7082a))) (q (ReplayFast.packedGroup 6 0x7423193c4803702a400d800d0002063c0bd8133084a008407b85c50ab2072c0028055007a001c05880c50186086c1df82cb023614c4002804b00ba0a1c09f81db030a50ec3d18f3680bb001403d832b01b61bd443684171592106c59d403d8002063c01e832a80af01741e6403d8036008400080f70b3611841af8559001a22c402a850f0eea023401e4055803600842ac800101ee0d7c006817b031e04cc081888328061cf41018071109200f635986b1037203143b583cc803700842ac80eb0145000604180010062057c06540018a0600f41f783c309ba138c00d811f00ae020c05280010042177c2d9800d00aa01ac081884901161cf407b408b801a1a94358917901720ee2035c00d016e019c02f802301ee035c101820700d603247e485b080d7083420a841b049e105a02ac503007a0fbc1e184dd09c6006c08f8bef00ae020c05280010042177c2d9800d015222c404581c701ee080c10480cb019a01ac448893d02ea02cc17185b102f2015412b801503a902ce73290791c6241dc13e907480d70034041801b014a00842d980010bbe015c01e850307de0f0c27184dd01ee082406580cd1162047c0a180b3264245e435486a700d6013a066c1030ade1cf408d86a500ba0ee48bc408b8106081c07b403d807a008202bc08b0041000601085b30122050c28786f70df6000409b88d28003003428185b3032a231409b80f706f20264077831f000200241c380d7006203cc02b408b807a234a041c07b011600841ed85b90116020c00d8009017e0034281803d07de2fbc09785e701c6086c15582fd02864a6c45a80ad013702640778387063d022e07b809b001a02a4281803303960fbc1f88bef0832138c26e83c30bbe050c458809d0096557c08481ff006249d4881808b21aa0334256839d0255033635886b503764fe205cc76b2262032a056c0f301cd022e086808a80370034003801b02920f3201ec3090ac200f401980a38af603da01ec03506120f942b0800d0a061a5c06c80f702be081c0e580ad023e00f427284df003a22440b780a3017203c201ec11f006a0084052800d007a050c059850f01aa038201ec11f004216cc052813701ee1584006815f040e224410180cb007a040c4a393da814b063c05283090041029620c811d07e1026e28185d7078900fe32c804a8067021401f80330cb20592019c08501a600cc10a803f0022086c04d85dd006a4cd406e8409001d026e095804a807f034c019821b042a0734491808502e2033401080a5116202140b8803510aa4cd404d81470bba5af4090922f065500ce069803f019a045c07b8163010a05c401993db028e0da40088077020e1774008803302e2059c458814302b2143c37a83ea807f045c01980d9010a05c400680dd004600fc0ce805e807f00842ee804b007e00cc042805d0256012c09a845f010a05c408d8571053e055a08bc08501ee042610280ca81a70214084803301a603da084c0f7040202140b880d902c204240b98855028e053a084c0f70402008404281710a6603640b08007023e032c020806d0212048c42a80bb2d7a22642ee83e5022e059a0bbc849042d05c62b0855d002105be5dc90d080b301640b4408d82c602320b5c05901ed05a60de8006810b0e0c0108561010a02ba095c12b04ca18d431682a2810f142c33b808682cf559c0b2c95b0095055e6a08d150c5a35120a7c0670195052602e801a827b08c41c582b68277074c00241378ac2178a098c295048609aa095c265045e18ac1524117828603cc860410d9a0611d4469800d09fe0fbc26e885508be1a2c238876b012e032a082c209019503c642a814681d3099c00240d18396001205dc46509c6139c4df80228163192c2ba811a8113035c07840718ade046a030c0670035015e0118017820a1dac00b404f8ed601b2008c6250caa012a002c0bb000a428c3e5859502d601c2002c01101522bec00280bb2cb601c2002c005050601c2008c00d000a061c008800901b2013c20a8b9502fa2152027c00d000a12fc0088009019a140401095d51162036422f8ca11dfe06a432486a5009651b402b804f026e032a02bc00500e2015c1c980ba802300140c38007097e14040188051001a00140c38071018a02ec07b80210b725754458806128da004403681090d7e09c427b84cc8023001425f85010062031401080f70b72575400688b100c251b405d845f0022017c020876b0746067466f8d0707d21acc02584391a81018600688b1097e117c0c3867708ea021c073806d00821dac2db8cde800b0344006800501d20174030808902ae03dc0bc816880c303440748061001a0014145868d266e038428b80d72891022606880e900ba00140068501097e022442a85a501ee008420781cc800b02ec058800500e103a606880bb016201c41908004814302840254005800a059a073c10d022d034605d8071000a05ba058c0bb00e212e4ac987cd23c20f040384005968600140a440a38786034204fc4fb24dd0236424808c80e301c40548a2a80e301c454186c702ca0b5c05d80e914ca45448bb8a7d05c219ac13f82df148101c60b280e914ca04f40b280bb0c4203a453280a914561a3443480a30596001416b8a830a1e2d1453e845f097e140406e80df016201c40db811f0042214c0598739013e013a059c45f0a1e) (q (ReplayFast.packedGroup 6 0x4c02e80c51d02007c06285b9009e39e4101801f018a004c04180331cd600b46de4033803e03140608e40803f004c02e80830b06007c0198085044e00dc101800107f200fc1c58d551a9a00ec6b4403f9e1e378401d8e48806f030c10781688067004c02e800f0065007e009805d001e007c019c1051ed9007e00980830b06021401e801f040635ec0198d551ae635346b4802d805a1d8488b40338b061efc0198db31c8e1d4c724403390fe1c7c39087570e4e445c05e401f80ba3d9c6bb8e4d1bd200b40d6872a802707cc009800f1c0e007c6a780c51b81007e0418013001e381c0428e050716069c22180371b6e030c6e040138106160c00f801300d204140194013803e152c0418583010a004a01ec0c300b1004e0fc819100260ab42d6806e803f152c041800f0b0600f403a806f030e007c0d28153082a03cc12d826303de01140968260807b003c0a280c103dd003e01f800f004216e402782ac80531cc40018956801f00fc01e8425001e01fc1048e5504fa3822007c3870a9200fc01480830722382c04181630412073404d8099013601b40418583068610941c380b7012a003c02f8063017621040938070813700fc707827d1cad026630e8018809f158402740938c0601ba035c56100d60184049400b81ba002a04ac0db00150006005800101b10246095800a811f00040a0404780160004023408d80160004057408b811e002a043c00b00020332041c0010192002a03fc943001501f6b3a800a80f3002c00080a680ef000444c40738016000404a40718002286a036c00b0002020a035c0710015019e000806b00150186005800128010176315800a80af088c00540558b92002a027c001222a002a026c0010295012e00082508093000412640438856002a020c435001500fe31a800a807b18bc00540298c52002a011c4370015007e2c4800a803b10e4005401b8002068a00cc03d00150056000800b01920082005c00b005203b2008c001055d003e03080068017002c025800b001e003400c868d0016012c00885250a5e05fc0218ef90b0201dc25080fd02f200c40274011804200c400c80c5017e0044005805500f2071414586a904e200340258051002a086c1658301003a094c026808d00664a6ca3686c50036011403e401b862601143c5878f0f02478414c80f90216289200ac019017e0314005805500f20a2c3548271001a00fc020825904be09540368115019e03d40938015039a013409d401580020c2c2dc85c5001a008c42a934d11321b1400a80d101320d74077867502960f5c0984015802a032c03f82dd2cb6060a00ac2d1059e02c41608b3280230034005804b0036004407b80010d1a16e496a80150d4e157c04385e5039a00c486a96bd003e07fc0aa4015802a491a00dc0550041006600580f70002006c02486b30d6a0034062803f017e008402a89370bfa16e42a18379064e158404d814f01ea006402b821b024e029200dc049001a031401f80bf01ee008406880550066015c0d8801a80af006c020942b015a00c4036404981ee031405f805700420154006803f01a2012400d81ff0139006e10d80a90035015e01080010bfa03dc2dc85e50abe0c62024c0a9016500fe02b8049011602d401f404d8152013402e806700e60022033c0ab027d017602680a90012031405f80730132024451b94e1102e1e548928ac900ce109c59480a100ba0f6a048c2cf0d92538427e880b21ce1214a40943b15520eec050404d8012000402680a901222c845ec8aa0812302fc062804d0152038c000810b059e46948ba81391549013600080a904a201341264073800202a406280bf013210cc214814f01ea035401080c7012203dc069807303ae015418f85e502e203bc2c983d3052a066c17481a106962b12071c00101c628c425c811281c713dca7085cf1b322054b1980f5238e12e40f8851881ab000405480d5027e049412886c9097210f206ac001009a0934055d4e11016512c055805701210136000810b09ee4b5c00480c5017e01340d1825d2d8e012416580d4809b1b2427b94e10b9e3664405963301ea11e425c90a703e90066026942b0031007e00f949900450376287803c81b7188491c40d98c425092025c14d009502d605a804a808f1884023407d852201f2057c621015d003e007804a805300a4025400588760012005c00b00950356245804a81a703ac02540cd8c42214a065c29103150326310858e818f0a441d140b985220e82059c29105c502c61488150814f18841a740a59e960012051c34d000902761488346812b1884880408d911e012a045c6510095020e310951a80ff0a4415840718c425482035c6212a01017614885e680af1c2c02540558c82012a024c60f0095010e305804a807b18840a1401d85ea001200dc291023100060008007001a015c0008007003605ac0de4001803a00040628008803b008400e8001031e0caa00ec50f003a000404280c5003604cc1e58043007a1bd403f403d827a0afa00ec0a90a060004062801b031e04cc1af802101ee0f8c2ef81cb003a06f4ab8808d05c500760e58021059602a400680c3018a012c00e8203007a162405381a91952031c458809d0d6a05dc02484e502fe4ce42be403d800a0b2c080809502ee05fc20b401d859602a4006851b0436040414e889115de) (ReplayFast.packedGroup 5 0x8403380030002011c05c4003802a0012000c07b00021ad42808078800301ec00086b3002600cc02c80f68003005403d86b30002030c06281f9011a03dc010854500060b6c0c68081058d0006000807b0d66001c004822f0042000c07b4009802a109401280bf0042024403080f70a8a003c16d818d058e08ac02b8080800f00540098085000e002433a822904260b14014802100ee0862004c04d00460104021802100d63242003c1e70586090c13480d70056007c07040018152004c1388001000e01240258009009a19d489c801a8013596c14b4007800202a403d86a10d6a1acc005800d002609c427e80070022002409481c30e3a0722004c45f28da0c3c02f801700120212008c07b003202a4008813f04e2007439a8185267e039425a802701fd00768b6863700fa03a2008c02324c5001e02a80a904e200444e080068023000400e80110385007603d800b0026117c280946d021e047c0398020802302a403d8019001609c400e802309fa015409481c9097200ba000c0a900f600640058271000200b402a84fd0082004400e81290386072425b802fa47a2424013c051001203a200ec501004d00462918007827e56340c24001802214040008049003a0132000c01300f61ad4350801109aa1404018800101524354003828b267200bc032803381125b9a018c04101f500ae01a808e802302a4009802b005a00c40e1946d01be004401040318082015425b8909014500b61388049009613dc8c484b70f9a578400d402b8cea00ac024801d803a498a015c4b300aa0d1404f86c90145009e08f80870041007e01a8031016d004e357869d00421aa4356855f00c2004c2af8067171e597c006850101be01cc088811f02b2025c032401381163452001c083003e152c00981a10006020402e800f054207b404282b902b61d243ab878904060b9a001c01300ba00b401380c1018a390c01680270182004c00f81a10a96020c0c4802b00de000c101805303b9009e041802d010a004c00f81a100ba00cc01b802700720e2c4a987490eae080c0ae8e50807300b4019816c804f020c009805d003e06840168085006600dc2a58203004e352c6ab802b00de000c02940278a96254c013874f0e46024c02d80391b6900de2c18d5b1cce39a46dd85ad0e6100ce2c1803c805b004c00f81a10a960174041800f005a00cc3ef802b0e9e1c8c01b8093020a36b201bc01300ba003c01b8105210900de01a80108067003c0828e34805b003c01b82a6803f16e4027801300ba020c00780331eda378c7b282031e22007c0168e4a803f003c019801f006f02fc07d4033803e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37005 : (runProg 6 (evenMask 217) (s37005,get4 s37005 0) p37005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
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
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h74 h76 h78 h82 h87 h88 h90 h112 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37005 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R Z7678 u88 88),(R u1 Z4 1)⟩,⟨(R u87 Z1186 87),(R (R Z4871 u8 8) u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2017,Z5708,Z2017,Z2017⟩,⟨Z2815,(R (R (R Z6973 u30 30) u70 70) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z233 65),(R Z4118 u76 76),(R Z7817 u64 64),(R u65 Z233 65)⟩,⟨(R u26 Z1425 26),(R Z5008 u76 76),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2216 43),(R Z5818 u112 112),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3016 43),(R (R Z7304 u16 16) u82 82),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z590 u16 16),Z4500,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1615 87),Z5267,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6348 u64 64) u82 82),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3258,(R Z7393 u16 16),Z3258,Z3258⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4743 u8 8) u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1837,(R Z5411 u112 112),Z1837,Z1837⟩,⟨Z2626,Z6801,Z2626,Z2626⟩,⟨Z3589,(R (R Z7503 u30 30) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R (R Z7704 u30 30) u64 64),(R u65 Z32 65)⟩,⟨Z1216,(R (R Z4897 u8 8) u112 112),Z1216,Z1216⟩,⟨Z2047,Z5731,Z2047,Z2047⟩,⟨Z2840,(R (R Z7002 u30 30) u70 70),Z2840,Z2840⟩⟩,⟨⟨Z330,(R Z4234 u112 112),Z330,Z330⟩,⟨Z1496,(R (R Z5031 u76 76) u112 112),Z1496,Z1496⟩,⟨(R u107 Z2235 107),(R Z5972 u82 82),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3085 124),(R (R Z7336 u16 16) u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z700 78),Z4556,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1658,(R Z5287 u112 112),Z1658,Z1658⟩,⟨(R u49 Z2495 49),(R Z6530 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,(R Z7417 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z1002,(R Z4780 u8 8),Z1002,Z1002⟩,⟨Z1876,Z5466,Z1876,Z1876⟩,⟨(R u124 Z2669 124),(R Z6849 u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3654,(R Z7567 u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4008 u8 8),(R Z7753 u64 64),(R u65 Z117 65)⟩,⟨(R u26 Z1311 26),(R Z4941 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2081,Z5760,Z2081,Z2081⟩,⟨Z2868,(R (R Z7053 u16 16) u82 82),Z2868,Z2868⟩⟩,⟨⟨Z386,(R Z4296 u112 112),Z386,Z386⟩,⟨Z1547,Z5198,Z1547,Z1547⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6234 u16 16) u82 82),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3103 124),(R Z7354 u16 16),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z758,(R Z4602 u112 112),Z758,Z758⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5318,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),(R Z6672 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3463,(R Z7440 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4806 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1913,Z5493,Z1913,Z1913⟩,⟨(R u113 Z2725 113),(R (R (R Z6920 u16 16) u70 70) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3719,(R Z7622 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z179,(R Z4062 u76 76),(R Z7784 u30 30),Z179⟩,⟨Z1395,(R Z4962 u76 76),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5789,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7144 u30 30) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u74 Z509 74) u76 76) u90 90),(R Z4352 u112 112),(R (R (R u74 Z509 74) u76 76) u90 90),(R (R (R u74 Z509 74) u76 76) u90 90)⟩,⟨Z1599,Z5221,Z1599,Z1599⟩,⟨(R u109 Z2321 109),(R (R Z6302 u82 82) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R Z7373 u16 16),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4676 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1778,Z5372,Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3525,(R Z7464 u82 82),Z3525,Z3525⟩⟩,⟨⟨Z1099,(R Z4851 u8 8),Z1099,Z1099⟩,⟨Z1970,(R Z5667 u112 112),Z1970,Z1970⟩,⟨(R Z2781 u126 126),(R (R Z6939 u70 70) u82 82),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3793,(R (R Z7655 u30 30) u88 88),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R Z7683 u88 88),(R u65 Z20 65)⟩,⟨(R u87 Z1190 87),(R Z4877 u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2022,(R Z5712 u112 112),Z2022,Z2022⟩,⟨Z2819,(R (R Z6978 u70 70) u88 88),Z2819,Z2819⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4194,Z7834,(R (R Z268 u8 8) u14 14)⟩,⟨(R u124 Z1446 124),(R Z5014 u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2222 43),Z5824,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7309 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u45 Z633 45),Z4516,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1621,Z5271,Z1621,Z1621⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6448 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3263,(R (R Z7399 u82 82) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z990,(R (R Z4747 u8 8) u76 76),Z990,Z990⟩,⟨Z1850,Z5447,Z1850,Z1850⟩,⟨Z2647,(R (R Z6820 u30 30) u88 88),Z2647,Z2647⟩,⟨Z3613,Z7512,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3910,Z7720,(R u1 Z39 1)⟩,⟨(R (R Z1225 u8 8) u23 23),(R Z4925 u76 76),(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨Z2051,Z5737,Z2051,Z2051⟩,⟨Z2846,(R (R Z7006 u30 30) u70 70),Z2846,Z2846⟩⟩,⟨⟨(R u87 Z334 87),Z4250,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1501,(R (R Z5037 u76 76) u112 112),Z1501,Z1501⟩,⟨(R u107 Z2239 107),Z6012,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3091 124),(R (R Z7341 u16 16) u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z713 78),Z4568,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1667,(R Z5293 u112 112),Z1667,Z1667⟩,⟨(R u113 Z2508 113),(R Z6568 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R (R Z7423 u82 82) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z1006,(R Z4788 u8 8),Z1006,Z1006⟩,⟨Z1880,Z5472,Z1880,Z1880⟩,⟨(R u124 Z2674 124),(R (R Z6855 u30 30) u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3671,(R Z7574 u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4020 u8 8),(R Z7762 u64 64),(R u65 Z127 65)⟩,⟨(R (R u26 (R Z1330 u10 10) 26) u30 30),(R Z4946 u76 76),(R (R u26 (R Z1330 u10 10) 26) u30 30),(R (R u26 (R Z1330 u10 10) 26) u30 30)⟩,⟨Z2088,Z5764,Z2088,Z2088⟩,⟨Z2877,(R Z7075 u82 82),Z2877,Z2877⟩⟩,⟨⟨(R Z401 u70 70),Z4326,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5203 u112 112),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2308 45),(R (R Z6246 u16 16) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7358 u16 16),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z773,Z4624,Z773,Z773⟩,⟨Z1745,(R Z5322 u112 112),Z1745,Z1745⟩,⟨(R u49 Z2525 49),(R Z6712 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,(R Z7447 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R Z1065 u23 23),(R Z4812 u8 8),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1930 109),(R Z5499 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u62 Z2748 62),(R (R Z6927 u16 16) u70 70),(R u62 Z2748 62),(R u62 Z2748 62)⟩,⟨Z3758,(R Z7641 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4078 u76 76),(R Z7789 u30 30),(R Z188 u76 76)⟩,⟨Z1409,(R Z4993 u76 76),Z1409,Z1409⟩,⟨Z2176,Z5795,Z2176,Z2176⟩,⟨Z2942,Z7164,Z2942,Z2942⟩⟩,⟨⟨(R u43 Z531 43),Z4368,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1603 87),Z5251,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2325 109),(R Z6310 u82 82),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3234 u64 64),(R Z7377 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u26 Z900 26),(R Z4696 u112 112),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1782,Z5378,Z1782,Z1782⟩,⟨(R u49 Z2578 49),(R Z6779 u82 82),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3547,(R (R Z7473 u64 64) u82 82),Z3547,Z3547⟩⟩,⟨⟨Z1107,(R Z4855 u8 8),Z1107,Z1107⟩,⟨Z1983,Z5673,Z1983,Z1983⟩,⟨(R Z2785 u126 126),(R (R Z6943 u70 70) u82 82),(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3800,(R (R (R Z7659 u30 30) u64 64) u88 88),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R Z7688 u30 30),(R u65 Z24 65)⟩,⟨(R u87 Z1194 87),(R Z4883 u8 8),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2028,Z5718,Z2028,Z2028⟩,⟨(R u87 Z2823 87),(R Z6982 u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4210,(R Z7841 u64 64),(R (R Z273 u8 8) u14 14)⟩,⟨Z1466,(R Z5020 u76 76),Z1466,Z1466⟩,⟨(R u107 Z2226 107),(R Z5838 u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3041 107),(R (R Z7320 u16 16) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4532,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5277,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6460 u30 30) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u124 Z3308 124),(R Z7405 u82 82),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z994,(R Z4772 u8 8),Z994,Z994⟩,⟨Z1859,Z5453,Z1859,Z1859⟩,⟨(R Z2652 u60 60),(R Z6824 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3617,(R Z7530 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z3976 u8 8) u76 76),(R Z7732 u64 64),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1292,(R Z4929 u76 76),Z1292,Z1292⟩,⟨Z2057,(R Z5743 u112 112),Z2057,Z2057⟩,⟨Z2853,(R (R Z7015 u64 64) u70 70),Z2853,Z2853⟩⟩,⟨⟨Z341,Z4270,Z341,Z341⟩,⟨Z1509,(R Z5043 u76 76),Z1509,Z1509⟩,⟨(R u43 Z2243 43),(R (R Z6042 u70 70) u82 82),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3095 124),(R Z7345 u16 16),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z738,Z4576,Z738,Z738⟩,⟨(R Z1675 u88 88),Z5299,(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u113 Z2512 113),(R Z6582 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3388,(R (R Z7428 u82 82) u88 88),Z3388,Z3388⟩⟩,⟨⟨Z1023,(R Z4793 u8 8),Z1023,Z1023⟩,⟨Z1885,Z5480,Z1885,Z1885⟩,⟨(R u49 Z2694 49),(R Z6882 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3684,Z7586,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4032 u8 8) u112 112),(R Z7771 u30 30),Z141⟩,⟨Z1383,(R Z4954 u76 76),Z1383,Z1383⟩,⟨(R Z2097 u112 112),Z5770,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2887,Z7088,Z2887,Z2887⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4331,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1576,Z5211,Z1576,Z1576⟩,⟨(R u45 Z2312 45),(R (R Z6260 u16 16) u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3147 109),(R (R Z7364 u16 16) u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4632 u112 112),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1756,Z5355,Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R Z6724 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,(R (R Z7453 u30 30) u82 82),Z3496,Z3496⟩⟩,⟨⟨Z1078,(R Z4841 u8 8),Z1078,Z1078⟩,⟨Z1943,Z5654,Z1943,Z1943⟩,⟨Z2757,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2757,Z2757⟩,⟨Z3762,(R Z7646 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z193 u76 76),(R Z4088 u76 76),(R (R Z7795 u30 30) u64 64),(R Z193 u76 76)⟩,⟨Z1413,(R Z4998 u76 76),Z1413,Z1413⟩,⟨(R u74 Z2197 74),Z5801,(R u74 Z2197 74),(R u74 Z2197 74)⟩,⟨(R u62 Z2963 62),(R (R Z7296 u16 16) u82 82),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4476,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1607 87),Z5257,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2329,(R Z6326 u82 82),Z2329,Z2329⟩,⟨Z3238,(R Z7385 u16 16),Z3238,Z3238⟩⟩,⟨⟨(R u87 Z967 87),Z4720,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u43 Z1801 43),Z5389,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2603 113),(R Z6785 u82 82),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3564,(R (R Z7478 u64 64) u82 82),Z3564,Z3564⟩⟩,⟨⟨(R Z1117 u30 30),(R Z4861 u8 8),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R Z1992 u70 70),(R Z5682 u112 112),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2790,(R (R Z6958 u64 64) u70 70),Z2790,Z2790⟩,⟨Z3818,(R (R Z7666 u64 64) u88 88),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R Z7697 u30 30),(R u65 Z28 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z4889 u8 8) u112 112),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2041,Z5724,Z2041,Z2041⟩,⟨(R u87 Z2831 87),(R (R Z6992 u30 30) u70 70),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4220,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1490 u30 30),(R (R Z5024 u76 76) u112 112),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2230 107),(R Z5853 u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3079 124),(R (R Z7331 u16 16) u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4540,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5281,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6500 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3325,(R Z7412 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z998,(R Z4776 u8 8),Z998,Z998⟩,⟨Z1869,Z5460,Z1869,Z1869⟩,⟨(R u124 Z2662 124),Z6840,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3633,(R (R Z7538 u30 30) u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3992 u8 8),(R Z7737 u30 30),(R u1 Z91 1)⟩,⟨(R Z1304 u90 90),(R Z4933 u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2066,Z5754,Z2066,Z2066⟩,⟨(R Z2862 u64 64),(R (R Z7030 u64 64) u70 70),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u87 Z345 87),Z4280,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1515,(R Z5053 u76 76),Z1515,Z1515⟩,⟨(R u43 Z2249 43),(R (R Z6066 u30 30) u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3099 124),(R Z7349 u16 16),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4592,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5309,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z6599 u30 30) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3436,(R (R (R Z7433 u64 64) u82 82) u88 88),Z3436,Z3436⟩⟩,⟨⟨(R (R Z1036 u82 82) u88 88),(R Z4801 u8 8),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨Z1889,Z5484,Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R (R Z6892 u30 30) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3710,(R Z7596 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4054 u76 76),(R Z7777 u30 30),(R Z162 u8 8)⟩,⟨Z1391,(R Z4958 u76 76),Z1391,Z1391⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5778,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2891 u88 88),(R Z7128 u30 30),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4344,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1584,Z5215,Z1584,Z1584⟩,⟨(R u109 Z2316 109),(R Z6288 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7368 u16 16) u30 30),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R (R Z828 u76 76) u112 112),(R Z4656 u112 112),(R (R Z828 u76 76) u112 112),(R (R Z828 u76 76) u112 112)⟩,⟨Z1771,Z5364,Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R Z6739 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3505,(R (R Z7457 u30 30) u82 82),Z3505,Z3505⟩⟩,⟨⟨Z1093,(R Z4845 u8 8),Z1093,Z1093⟩,⟨Z1959,Z5662,Z1959,Z1959⟩,⟨Z2772,(R (R Z6935 u70 70) u82 82),Z2772,Z2772⟩,⟨Z3769,(R (R Z7651 u64 64) u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4102 u76 76) u112 112),(R Z7811 u64 64),(R u1 Z201 1)⟩,⟨Z1418,(R Z5004 u76 76),Z1418,Z1418⟩,⟨(R u43 Z2210 43),(R Z5807 u112 112),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 Z2986 124),(R (R Z7300 u16 16) u82 82),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4492,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1611,Z5261,Z1611,Z1611⟩,⟨(R u45 Z2334 45),(R Z6336 u82 82),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3244,(R Z7389 u16 16),Z3244,Z3244⟩⟩,⟨⟨Z971,(R (R Z4739 u8 8) u76 76),Z971,Z971⟩,⟨(R u107 Z1827 107),(R Z5403 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R (R Z6792 u64 64) u82 82),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3572,(R (R Z7487 u64 64) u82 82),Z3572,Z3572⟩⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R Z4867 u8 8),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1996,Z5697,Z1996,Z1996⟩,⟨Z2804,(R Z6963 u70 70),Z2804,Z2804⟩,⟨Z3827,(R Z7674 u88 88),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3855,(R Z7679 u88 88),(R u1 Z8 1)⟩,⟨(R u87 Z1187 87),(R Z4872 u8 8),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2018,Z5709,Z2018,Z2018⟩,⟨Z2816,(R (R Z6974 u70 70) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z237 65),(R Z4120 u76 76),Z7819,(R u65 Z237 65)⟩,⟨(R u26 Z1427 26),(R Z5011 u76 76),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2217 43),Z5819,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3018 43),(R (R Z7305 u16 16) u82 82),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z4510,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R u87 Z1616 87),Z5268,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6356 u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3260,(R (R Z7394 u16 16) u64 64),Z3260,Z3260⟩⟩,⟨⟨Z982,(R (R Z4744 u8 8) u76 76),Z982,Z982⟩,⟨Z1840,Z5414,Z1840,Z1840⟩,⟨Z2628,(R Z6805 u64 64),Z2628,Z2628⟩,⟨Z3591,(R Z7506 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,Z7706,(R u65 Z34 65)⟩,⟨Z1219,(R Z4900 u8 8),Z1219,Z1219⟩,⟨Z2048,Z5732,Z2048,Z2048⟩,⟨Z2841,(R (R Z7003 u30 30) u70 70),Z2841,Z2841⟩⟩,⟨⟨Z331,(R Z4236 u112 112),Z331,Z331⟩,⟨Z1497,(R Z5032 u76 76),Z1497,Z1497⟩,⟨(R u107 Z2236 107),(R Z5984 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3087 124),(R (R Z7338 u16 16) u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 (R u74 Z703 74) 78),Z4560,(R u78 (R u74 Z703 74) 78),(R u78 (R u74 Z703 74) 78)⟩,⟨Z1661,Z5288,Z1661,Z1661⟩,⟨(R u49 Z2505 49),(R Z6532 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,(R Z7419 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z1003,(R Z4783 u8 8),Z1003,Z1003⟩,⟨Z1877,Z5467,Z1877,Z1877⟩,⟨(R u124 Z2671 124),(R Z6850 u30 30),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3656,(R Z7568 u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4010 u8 8),Z7756,(R u65 Z118 65)⟩,⟨(R u26 Z1316 26),(R Z4942 u76 76),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2082,Z5761,Z2082,Z2082⟩,⟨Z2869,(R Z7065 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z388,Z4300,Z388,Z388⟩,⟨(R u78 Z1548 78),Z5199,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2299 45),(R (R Z6236 u16 16) u82 82),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3104 124),(R Z7355 u16 16),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z761,(R Z4604 u112 112),Z761,Z761⟩,⟨Z1731,Z5319,Z1731,Z1731⟩,⟨(R u113 Z2521 113),(R Z6688 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,(R (R Z7443 u64 64) u82 82),Z3464,Z3464⟩⟩,⟨⟨(R (R Z1041 u82 82) u88 88),(R Z4807 u8 8),(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨(R u109 Z1918 109),(R Z5494 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),(R (R Z6921 u16 16) u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3733,(R Z7631 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z180,(R Z4064 u76 76),(R Z7785 u30 30),Z180⟩,⟨Z1397,(R Z4965 u76 76),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5790,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2930 113),Z7149,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z512,Z4356,Z512,Z512⟩,⟨(R u87 Z1600 87),Z5247,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2322 109),(R (R Z6304 u82 82) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),(R Z7374 u16 16),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4680,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1779,Z5374,Z1779,Z1779⟩,⟨(R u113 Z2556 113),(R Z6773 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3528,(R (R Z7467 u64 64) u82 82),Z3528,Z3528⟩⟩,⟨⟨Z1101,(R Z4852 u8 8),Z1101,Z1101⟩,⟨Z1972,Z5668,Z1972,Z1972⟩,⟨(R Z2782 u126 126),(R (R Z6940 u70 70) u82 82),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3794,(R (R Z7656 u30 30) u88 88),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R (R Z7684 u64 64) u88 88),(R u65 Z21 65)⟩,⟨(R u87 Z1191 87),(R (R Z4878 u8 8) u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2023,Z5713,Z2023,Z2023⟩,⟨(R u87 Z2820 87),(R (R Z6979 u70 70) u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4196,(R Z7836 u64 64),(R (R Z269 u8 8) u14 14)⟩,⟨(R u124 Z1448 124),(R Z5015 u76 76),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u43 Z2223 43),Z5827,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7310 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4520,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1625,(R Z5272 u112 112),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6452 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u124 Z3295 124),(R Z7401 u82 82),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z991,(R (R Z4750 u8 8) u76 76),Z991,Z991⟩,⟨Z1853,Z5448,Z1853,Z1853⟩,⟨(R Z2649 u60 60),(R Z6821 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3614,(R Z7521 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3926,(R Z7722 u64 64),(R u1 Z41 1)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z4926 u76 76),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2052,(R Z5738 u112 112),Z2052,Z2052⟩,⟨Z2847,(R (R Z7007 u30 30) u70 70),Z2847,Z2847⟩⟩,⟨⟨Z335,Z4252,Z335,Z335⟩,⟨Z1503,(R Z5038 u76 76),Z1503,Z1503⟩,⟨(R u107 Z2240 107),(R Z6028 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3092 124),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 (R u74 Z716 74) 78),(R Z4570 u112 112),(R u78 (R u74 Z716 74) 78),(R u78 (R u74 Z716 74) 78)⟩,⟨Z1670,Z5294,Z1670,Z1670⟩,⟨(R u113 Z2509 113),(R Z6572 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3378,(R (R Z7424 u82 82) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z1007,(R Z4789 u8 8),Z1007,Z1007⟩,⟨Z1881,Z5473,Z1881,Z1881⟩,⟨Z2677,Z6858,Z2677,Z2677⟩,⟨Z3672,(R (R Z7577 u64 64) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4026 u8 8),(R Z7768 u64 64),(R u65 Z128 65)⟩,⟨Z1360,(R (R Z4947 u76 76) u112 112),Z1360,Z1360⟩,⟨Z2091,Z5767,Z2091,Z2091⟩,⟨Z2878,(R Z7076 u82 82),Z2878,Z2878⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4328,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1572,Z5204,Z1572,Z1572⟩,⟨(R u45 Z2309 45),(R (R Z6248 u16 16) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3121 45),(R Z7360 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z774,Z4626,Z774,Z774⟩,⟨Z1748,Z5323,Z1748,Z1748⟩,⟨(R u49 Z2526 49),(R Z6713 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3489,(R Z7448 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u87 Z1070 87),(R Z4838 u8 8),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 Z1931 109),(R Z5502 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u62 Z2749 62),(R (R Z6928 u16 16) u70 70),(R u62 Z2749 62),(R u62 Z2749 62)⟩,⟨Z3759,(R (R Z7642 u64 64) u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4080 u76 76),(R (R Z7790 u30 30) u64 64),(R Z189 u76 76)⟩,⟨Z1410,(R Z4995 u76 76),Z1410,Z1410⟩,⟨(R Z2177 u10 10),Z5796,(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨Z2946,(R (R Z7293 u16 16) u82 82),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z551 107),Z4470,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1604,Z5252,Z1604,Z1604⟩,⟨(R u109 Z2326 109),(R Z6312 u82 82),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),(R (R Z7382 u16 16) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z906,(R Z4706 u112 112),Z906,Z906⟩,⟨Z1784,Z5381,Z1784,Z1784⟩,⟨(R u49 Z2579 49),(R (R Z6781 u82 82) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3550,(R Z7474 u82 82),Z3550,Z3550⟩⟩,⟨⟨Z1108,(R Z4858 u8 8),Z1108,Z1108⟩,⟨Z1986,(R Z5675 u112 112),Z1986,Z1986⟩,⟨(R Z2786 u126 126),(R (R Z6944 u70 70) u82 82),(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z3813,(R Z7661 u88 88),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,Z7689,(R u65 Z25 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z4884 u8 8) u112 112),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2029,Z5719,Z2029,Z2029⟩,⟨Z2827,(R (R Z6983 u30 30) u70 70),Z2827,Z2827⟩⟩,⟨⟨Z300,Z4212,(R Z7842 u64 64),Z300⟩,⟨(R Z1487 u30 30),(R Z5021 u76 76),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2227 107),Z5839,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3042 107),(R (R Z7323 u16 16) u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4534 u112 112),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5278,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2456 u64 64),(R Z6476 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3314 u112 112) u126 126),(R Z7406 u82 82),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨Z995,(R Z4773 u8 8),Z995,Z995⟩,⟨Z1862,Z5454,Z1862,Z1862⟩,⟨(R Z2653 u60 60),(R (R Z6828 u64 64) u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3618,(R Z7531 u30 30),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3982 u8 8),(R Z7733 u30 30),(R u65 Z65 65)⟩,⟨Z1293,(R Z4930 u76 76),Z1293,Z1293⟩,⟨Z2060,(R Z5746 u112 112),Z2060,Z2060⟩,⟨Z2856,(R (R Z7021 u64 64) u70 70),Z2856,Z2856⟩⟩,⟨⟨(R u87 Z342 87),Z4272,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1510,(R Z5046 u76 76),Z1510,Z1510⟩,⟨(R u43 Z2244 43),(R (R Z6044 u70 70) u82 82),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3096 124),(R Z7346 u16 16),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4586,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1676 u88 88),Z5302,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u113 Z2513 113),(R Z6596 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3432,(R (R Z7429 u82 82) u88 88),Z3432,Z3432⟩⟩,⟨⟨Z1024,(R (R Z4794 u8 8) u112 112),Z1024,Z1024⟩,⟨Z1886,Z5481,Z1886,Z1886⟩,⟨(R u113 Z2708 113),(R (R Z6886 u70 70) u82 82),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3688,(R Z7587 u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z150,(R Z4036 u8 8),(R Z7774 u30 30),Z150⟩,⟨Z1387,(R Z4955 u76 76),Z1387,Z1387⟩,⟨(R Z2099 u112 112),Z5773,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R Z2888 u88 88),(R (R Z7109 u30 30) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4332,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1578,Z5212,Z1578,Z1578⟩,⟨(R u109 Z2313 109),(R Z6274 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3150 109),(R (R Z7365 u16 16) u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z806 78),Z4636,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1768,Z5356,Z1768,Z1768⟩,⟨(R u49 Z2530 49),(R (R Z6730 u64 64) u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,(R (R Z7454 u30 30) u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u87 Z1082 87),(R Z4842 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1944,Z5657,Z1944,Z1944⟩,⟨Z2763,(R (R Z6932 u70 70) u82 82),Z2763,Z2763⟩,⟨Z3763,(R Z7647 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z194,(R Z4092 u76 76),(R (R Z7796 u30 30) u64 64),Z194⟩,⟨(R u26 Z1414 26),(R Z5001 u76 76),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u74 Z2200 74),(R Z5802 u112 112),(R u74 Z2200 74),(R u74 Z2200 74)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R Z7297 u16 16) u82 82),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R u107 Z558 107),Z4480,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1608,Z5258,Z1608,Z1608⟩,⟨(R u45 Z2330 45),(R Z6330 u82 82),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3239,(R Z7386 u16 16),Z3239,Z3239⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4734 u8 8) u76 76),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1815 107),Z5391,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R Z6786 u82 82),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3566,(R (R Z7482 u64 64) u82 82),Z3566,Z3566⟩⟩,⟨⟨Z1130,(R Z4862 u8 8),Z1130,Z1130⟩,⟨(R Z1993 u70 70),Z5683,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2793,(R (R Z6959 u70 70) u88 88),Z2793,Z2793⟩,⟨Z3823,(R Z7667 u88 88),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R Z7699 u30 30),(R u65 Z29 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z4890 u8 8),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2043,Z5725,Z2043,Z2043⟩,⟨(R u87 Z2832 87),(R Z6999 u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z4224,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R Z1491 u30 30),(R Z5025 u76 76),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2232 107),(R Z5856 u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3080 124),(R (R Z7332 u16 16) u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u109 Z663 109),Z4550,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1652,Z5284,Z1652,Z1652⟩,⟨(R (R Z2460 u16 16) u64 64),Z6520,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3328,(R Z7413 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z999,(R Z4777 u8 8),Z999,Z999⟩,⟨Z1870,Z5463,Z1870,Z1870⟩,⟨(R u124 Z2663 124),Z6843,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3635,(R Z7545 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4002 u8 8),(R Z7739 u30 30),(R u1 Z100 1)⟩,⟨(R Z1305 u90 90),(R Z4936 u76 76),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2076,Z5755,Z2076,Z2076⟩,⟨(R Z2864 u64 64),(R Z7032 u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u87 Z346 87),Z4284,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1516,Z5193,Z1516,Z1516⟩,⟨(R u43 Z2251 43),(R (R Z6068 u30 30) u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3100 124),(R Z7351 u16 16),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z750,Z4594,Z750,Z750⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5315,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z6600 u30 30) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3439,(R Z7434 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R (R Z1037 u82 82) u88 88),(R Z4802 u8 8),(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨Z1890,Z5487,Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z6898 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3713,(R Z7601 u30 30),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4056 u76 76),(R (R Z7781 u30 30) u64 64),(R Z164 u8 8)⟩,⟨Z1392,(R Z4959 u76 76),Z1392,Z1392⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5779 u112 112),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2892 u88 88),(R Z7136 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z4346,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1585,Z5216,Z1585,Z1585⟩,⟨(R u109 Z2317 109),(R (R Z6290 u16 16) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R (R Z7369 u16 16) u30 30) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4660,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,Z5366,Z1774,Z1774⟩,⟨(R u113 Z2550 113),Z6745,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,(R (R Z7459 u30 30) u82 82),Z3506,Z3506⟩⟩,⟨⟨Z1095,(R Z4848 u8 8),Z1095,Z1095⟩,⟨Z1962,Z5663,Z1962,Z1962⟩,⟨Z2773,(R (R Z6936 u70 70) u82 82),Z2773,Z2773⟩,⟨Z3771,(R (R Z7652 u30 30) u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4104 u76 76) u112 112),Z7812,(R u1 Z206 1)⟩,⟨Z1419,(R Z5005 u76 76),Z1419,Z1419⟩,⟨(R u43 Z2212 43),(R Z5810 u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7301 u16 16) u82 82),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R Z4494 u112 112),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R u87 Z1612 87),Z5262,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6342 u82 82),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3246,(R Z7390 u16 16),Z3246,Z3246⟩⟩,⟨⟨Z972,(R (R Z4740 u8 8) u76 76),Z972,Z972⟩,⟨(R u107 Z1828 107),Z5404,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R Z6794 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3574,(R (R Z7488 u64 64) u82 82),Z3574,Z3574⟩⟩,⟨⟨(R (R Z1146 u70 70) u82 82),(R Z4868 u8 8),(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z2006,(R Z5698 u112 112),Z2006,Z2006⟩,⟨(R Z2809 u23 23),(R Z6967 u70 70),(R Z2809 u23 23),(R Z2809 u23 23)⟩,⟨Z3829,(R Z7675 u88 88),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R (R Z7681 u64 64) u88 88),(R u1 Z18 1)⟩,⟨(R u87 Z1188 87),(R Z4875 u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2020,Z5710,Z2020,Z2020⟩,⟨(R u87 Z2817 87),(R (R Z6975 u70 70) u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4190,Z7820,(R u65 Z239 65)⟩,⟨Z1430,(R Z5012 u76 76),Z1430,Z1430⟩,⟨(R u43 Z2218 43),Z5822,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3021 u60 60),(R (R (R Z7306 u16 16) u64 64) u82 82),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z618,Z4512,Z618,Z618⟩,⟨Z1617,Z5269,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6364,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3261,(R (R Z7396 u16 16) u64 64),Z3261,Z3261⟩⟩,⟨⟨Z986,(R (R Z4745 u8 8) u76 76),Z986,Z986⟩,⟨Z1841,Z5443,Z1841,Z1841⟩,⟨Z2634,(R Z6817 u64 64),Z2634,Z2634⟩,⟨Z3595,(R Z7507 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R Z7711 u64 64),(R u1 Z36 1)⟩,⟨(R (R Z1222 u8 8) u23 23),(R Z4921 u76 76),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z2049,(R Z5733 u112 112),Z2049,Z2049⟩,⟨Z2843,(R (R Z7004 u30 30) u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u87 Z332 87),Z4238,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1498,(R Z5035 u76 76),Z1498,Z1498⟩,⟨(R u107 Z2237 107),Z5992,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3089 124),(R (R Z7339 u16 16) u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 (R u74 Z709 74) 78),Z4564,(R u78 (R u74 Z709 74) 78),(R u78 (R u74 Z709 74) 78)⟩,⟨Z1663,Z5291,Z1663,Z1663⟩,⟨(R u113 Z2506 113),Z6556,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3372,(R Z7421 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z1004,(R Z4784 u8 8),Z1004,Z1004⟩,⟨Z1878,(R Z5468 u112 112),Z1878,Z1878⟩,⟨(R u124 Z2672 124),(R Z6851 u30 30),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3660,(R (R Z7569 u30 30) u88 88),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4012 u8 8),(R Z7758 u64 64),(R u65 Z125 65)⟩,⟨(R u26 Z1322 26),(R Z4943 u76 76),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2085,Z5762,Z2085,Z2085⟩,⟨Z2872,(R (R Z7067 u16 16) u64 64),Z2872,Z2872⟩⟩,⟨⟨Z397,Z4312,Z397,Z397⟩,⟨(R u78 Z1553 78),Z5201,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2300 45),(R Z6238 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,(R Z7356 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z767,Z4618,Z767,Z767⟩,⟨Z1742,Z5320,Z1742,Z1742⟩,⟨Z2522,(R Z6708 u64 64),Z2522,Z2522⟩,⟨Z3465,(R (R Z7444 u30 30) u82 82),Z3465,Z3465⟩⟩,⟨⟨Z1042,(R (R Z4808 u8 8) u112 112),Z1042,Z1042⟩,⟨(R u109 Z1924 109),Z5495,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,(R (R (R Z6923 u16 16) u30 30) u70 70),Z2734,Z2734⟩,⟨Z3735,(R Z7633 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z183,(R Z4074 u76 76),(R (R Z7786 u30 30) u64 64),Z183⟩,⟨Z1407,(R Z4991 u76 76),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5791 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7151 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4365,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1601,Z5248,Z1601,Z1601⟩,⟨(R u109 Z2323 109),(R Z6306 u82 82),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,(R Z7375 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4692,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1780,Z5376,Z1780,Z1780⟩,⟨(R Z2574 u82 82),(R Z6774 u16 16),(R Z2574 u82 82),(R Z2574 u82 82)⟩,⟨Z3545,(R Z7468 u82 82),Z3545,Z3545⟩⟩,⟨⟨Z1102,(R Z4853 u8 8),Z1102,Z1102⟩,⟨Z1975,Z5671,Z1975,Z1975⟩,⟨Z2783,(R (R Z6941 u70 70) u82 82),Z2783,Z2783⟩,⟨Z3795,(R (R Z7657 u30 30) u88 88),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R (R Z7686 u64 64) u88 88),(R u65 Z22 65)⟩,⟨(R u87 Z1192 87),(R Z4879 u8 8),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2025,Z5716,Z2025,Z2025⟩,⟨Z2821,(R (R Z6980 u70 70) u88 88),Z2821,Z2821⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4206,Z7837,(R (R Z271 u8 8) u14 14)⟩,⟨(R u124 Z1457 124),(R (R Z5016 u76 76) u112 112),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u43 Z2224 43),(R Z5828 u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7318 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4524,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1630,Z5273,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6456 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u124 Z3297 124),(R (R Z7402 u30 30) u82 82),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z992,(R Z4768 u8 8),Z992,Z992⟩,⟨Z1856,(R Z5449 u112 112),Z1856,Z1856⟩,⟨(R Z2650 u60 60),(R Z6822 u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3615,(R Z7522 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3930,Z7728,(R u1 Z42 1)⟩,⟨Z1254,(R Z4927 u76 76),Z1254,Z1254⟩,⟨Z2054,Z5739,Z2054,Z2054⟩,⟨Z2850,(R (R (R Z7008 u30 30) u64 64) u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u87 Z336 87),Z4254,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1506,(R Z5041 u76 76),Z1506,Z1506⟩,⟨(R u107 Z2241 107),(R (R Z6038 u16 16) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3093 124),(R Z7343 u16 16),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R Z4572 u112 112),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R Z1672 u88 88),Z5297,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2510 113),(R Z6574 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3380,(R (R (R Z7425 u30 30) u82 82) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z1008,(R Z4790 u8 8),Z1008,Z1008⟩,⟨Z1882,Z5474,Z1882,Z1882⟩,⟨(R u49 Z2682 49),Z6871,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3677,Z7578,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4028 u8 8),(R Z7769 u30 30),(R u65 Z130 65)⟩,⟨Z1367,(R Z4948 u76 76),Z1367,Z1367⟩,⟨Z2094,Z5768,Z2094,Z2094⟩,⟨Z2880,(R Z7079 u82 82),Z2880,Z2880⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4329,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1573,Z5207,Z1573,Z1573⟩,⟨(R u45 Z2310 45),(R Z6252 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3143 109),(R (R Z7361 u16 16) u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z775,Z4628,Z775,Z775⟩,⟨Z1749,Z5326,Z1749,Z1749⟩,⟨(R u49 Z2527 49),(R (R Z6716 u70 70) u82 82),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3491,(R Z7449 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u87 Z1071 87),(R Z4839 u8 8),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1936 109),Z5505,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2750,(R (R Z6929 u16 16) u70 70),Z2750,Z2750⟩,⟨Z3760,(R (R Z7643 u30 30) u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4082 u76 76),(R Z7792 u30 30),(R Z191 u76 76)⟩,⟨Z1411,(R Z4996 u76 76),Z1411,Z1411⟩,⟨(R Z2178 u10 10),(R Z5797 u112 112),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨(R u62 Z2952 62),(R (R Z7294 u16 16) u82 82),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u107 Z554 107),Z4472,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1605,(R Z5253 u112 112),Z1605,Z1605⟩,⟨(R u109 Z2327 109),(R (R Z6314 u30 30) u82 82),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3236 u64 64),(R Z7383 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4708 u112 112),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u43 Z1789 43),Z5382,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),(R Z6783 u82 82),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3551,(R Z7476 u82 82),Z3551,Z3551⟩⟩,⟨⟨Z1111,(R Z4859 u8 8),Z1111,Z1111⟩,⟨Z1990,Z5679,Z1990,Z1990⟩,⟨Z2787,(R (R (R Z6945 u64 64) u70 70) u82 82),Z2787,Z2787⟩,⟨Z3816,(R Z7662 u88 88),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,Z7693,(R u65 Z26 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z4885 u8 8),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2032,(R Z5720 u112 112),Z2032,Z2032⟩,⟨(R u87 Z2828 87),(R Z6990 u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z315,Z4214,Z7843,Z315⟩,⟨(R Z1488 u30 30),(R Z5022 u76 76),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2228 107),(R Z5843 u112 112),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3044 107),(R Z7326 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4536 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5279,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z6492 u64 64) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3318,(R (R Z7410 u64 64) u82 82),Z3318,Z3318⟩⟩,⟨⟨Z996,(R Z4774 u8 8),Z996,Z996⟩,⟨Z1866,Z5458,Z1866,Z1866⟩,⟨(R Z2654 u60 60),(R Z6830 u30 30),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3619,(R Z7533 u30 30),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3984 u8 8),(R Z7735 u30 30),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1301 u90 90),(R Z4931 u76 76),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2061,Z5749,Z2061,Z2061⟩,⟨Z2859,(R Z7024 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u87 Z343 87),Z4274,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1513,(R (R Z5047 u76 76) u112 112),Z1513,Z1513⟩,⟨(R u43 Z2246 43),(R Z6064 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3097 124),(R Z7347 u16 16),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4588,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1677 u88 88),(R Z5303 u112 112),(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R u113 Z2514 113),(R (R Z6597 u30 30) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3433,(R (R Z7430 u82 82) u88 88),Z3433,Z3433⟩⟩,⟨⟨Z1025,(R Z4795 u8 8),Z1025,Z1025⟩,⟨Z1887,Z5482,Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R Z6887 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3707,(R Z7588 u30 30),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z156,(R Z4046 u8 8),(R (R Z7775 u30 30) u64 64),Z156⟩,⟨Z1388,(R Z4956 u76 76),Z1388,Z1388⟩,⟨(R Z2100 u112 112),(R Z5774 u112 112),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R Z2889 u88 88),(R Z7114 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4336,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1579,Z5213,Z1579,Z1579⟩,⟨(R u109 Z2314 109),(R Z6276 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3151 109),(R (R Z7366 u16 16) u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z811,Z4648,Z811,Z811⟩,⟨Z1769,(R Z5358 u112 112),Z1769,Z1769⟩,⟨(R u49 Z2531 49),(R Z6733 u82 82),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,(R (R Z7455 u30 30) u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u87 Z1083 87),(R Z4843 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1950,(R Z5658 u112 112),Z1950,Z1950⟩,⟨Z2764,(R (R Z6933 u70 70) u82 82),Z2764,Z2764⟩,⟨Z3764,(R Z7648 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4096 u76 76),(R Z7802 u64 64),(R u1 Z195 1)⟩,⟨(R u26 Z1415 26),(R Z5002 u76 76),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u74 Z2201 74),Z5803,(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R (R Z7298 u16 16) u30 30) u82 82),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R Z559 u76 76),Z4484,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u87 Z1609 87),Z5259,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2331 45),(R Z6332 u82 82),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3241,(R (R Z7387 u16 16) u64 64),Z3241,Z3241⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4735 u8 8) u76 76),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1818 107),Z5396,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R Z6788 u82 82),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3569,(R Z7484 u82 82),Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u88 88),(R (R Z4863 u8 8) u112 112),(R (R (R Z1142 u70 70) u82 82) u88 88),(R (R (R Z1142 u70 70) u82 82) u88 88)⟩,⟨(R Z1994 u70 70),(R Z5693 u112 112),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2795,(R Z6961 u70 70),Z2795,Z2795⟩,⟨Z3825,(R Z7668 u88 88),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,(R Z7700 u30 30),(R u65 Z30 65)⟩,⟨Z1212,(R Z4893 u8 8),Z1212,Z1212⟩,⟨Z2044,Z5726,Z2044,Z2044⟩,⟨(R u87 Z2833 87),(R (R Z7000 u64 64) u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z328,Z4228,Z328,Z328⟩,⟨Z1493,(R Z5028 u76 76),Z1493,Z1493⟩,⟨(R u107 Z2233 107),Z5859,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3082 124),(R (R Z7333 u16 16) u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4552,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1655,Z5285,Z1655,Z1655⟩,⟨(R u49 Z2490 49),Z6526,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,(R (R Z7414 u30 30) u82 82),Z3339,Z3339⟩⟩,⟨⟨Z1000,(R Z4778 u8 8),Z1000,Z1000⟩,⟨Z1873,Z5464,Z1873,Z1873⟩,⟨(R u124 Z2665 124),(R Z6847 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3639,Z7552,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4004 u8 8),(R (R Z7740 u30 30) u64 64),(R u65 Z115 65)⟩,⟨Z1306,(R Z4937 u76 76),Z1306,Z1306⟩,⟨Z2078,(R Z5756 u112 112),Z2078,Z2078⟩,⟨(R Z2866 u64 64),(R (R Z7033 u64 64) u70 70),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z348,Z4292,Z348,Z348⟩,⟨Z1517,Z5196,Z1517,Z1517⟩,⟨(R u107 Z2270 107),(R (R Z6100 u64 64) u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3101 124),(R (R Z7352 u16 16) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z755,Z4596,Z755,Z755⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5316,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6628 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,(R (R Z7435 u30 30) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1038 u82 82) u88 88),(R Z4803 u8 8),(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨(R u45 Z1892 45),Z5488,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),(R (R (R Z6917 u16 16) u70 70) u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3715,(R (R Z7604 u30 30) u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z173,(R Z4058 u76 76),(R Z7782 u30 30),Z173⟩,⟨Z1393,(R Z4960 u76 76),Z1393,Z1393⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5782 u112 112),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u49 Z2895 49),(R Z7139 u30 30),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 (R u74 Z492 74) 78),Z4348,(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,⟨Z1588,(R Z5217 u112 112),Z1588,Z1588⟩,⟨(R u109 Z2319 109),(R (R Z6292 u16 16) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R Z7371 u16 16),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4670,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,Z5367,Z1775,Z1775⟩,⟨(R u113 Z2551 113),(R (R Z6764 u16 16) u82 82),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3517,(R (R (R Z7460 u30 30) u64 64) u82 82),Z3517,Z3517⟩⟩,⟨⟨Z1096,(R Z4849 u8 8),Z1096,Z1096⟩,⟨Z1964,Z5665,Z1964,Z1964⟩,⟨Z2776,(R (R (R Z6937 u30 30) u70 70) u82 82),Z2776,Z2776⟩,⟨Z3773,(R (R Z7653 u30 30) u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4106 u76 76),(R Z7814 u64 64),(R u65 Z231 65)⟩,⟨Z1421,(R Z5006 u76 76),Z1421,Z1421⟩,⟨(R u43 Z2213 43),Z5813,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,(R (R Z7302 u16 16) u82 82),Z2999,Z2999⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R Z4496 u112 112),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R u87 Z1613 87),(R Z5263 u112 112),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6344 u82 82),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3252,(R (R Z7391 u16 16) u64 64),Z3252,Z3252⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4741 u8 8) u76 76),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1830 107),Z5407,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2616 113),Z6796,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3575,(R Z7500 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u88 88),(R Z4869 u8 8),(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R (R Z1147 u70 70) u82 82) u88 88)⟩,⟨Z2012,(R Z5701 u112 112),Z2012,Z2012⟩,⟨(R Z2811 u23 23),(R (R Z6970 u64 64) u70 70),(R Z2811 u23 23),(R Z2811 u23 23)⟩,⟨Z3830,(R Z7676 u88 88),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R Z7682 u88 88),(R u65 Z19 65)⟩,⟨(R u87 Z1189 87),(R Z4876 u8 8),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2021,Z5711,Z2021,Z2021⟩,⟨Z2818,(R (R Z6976 u70 70) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R Z244 u70 70),Z4192,Z7833,(R Z244 u70 70)⟩,⟨Z1444,(R Z5013 u76 76),Z1444,Z1444⟩,⟨(R u43 Z2221 43),(R Z5823 u112 112),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7308 u16 16) u88 88),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u45 Z631 45),Z4514,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u87 Z1618 87),Z5270,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6384,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3262,(R (R Z7397 u16 16) u64 64),Z3262,Z3262⟩⟩,⟨⟨Z989,(R (R (R Z4746 u8 8) u76 76) u112 112),Z989,Z989⟩,⟨Z1849,Z5444,Z1849,Z1849⟩,⟨Z2640,(R Z6819 u88 88),Z2640,Z2640⟩,⟨Z3596,(R (R Z7511 u64 64) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3906,Z7719,(R u1 Z38 1)⟩,⟨(R (R Z1224 u8 8) u23 23),(R Z4922 u76 76),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2050,Z5734,Z2050,Z2050⟩,⟨Z2844,(R (R Z7005 u30 30) u70 70),Z2844,Z2844⟩⟩,⟨⟨Z333,Z4240,Z333,Z333⟩,⟨Z1500,(R Z5036 u76 76),Z1500,Z1500⟩,⟨(R u107 Z2238 107),(R Z5994 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3090 124),(R (R Z7340 u16 16) u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 (R u74 Z710 74) 78),Z4566,(R u78 (R u74 Z710 74) 78),(R u78 (R u74 Z710 74) 78)⟩,⟨Z1664,Z5292,Z1664,Z1664⟩,⟨(R u113 Z2507 113),Z6562,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,(R (R Z7422 u64 64) u82 82),Z3373,Z3373⟩⟩,⟨⟨Z1005,(R Z4787 u8 8),Z1005,Z1005⟩,⟨Z1879,Z5469,Z1879,Z1879⟩,⟨Z2673,(R Z6854 u30 30),Z2673,Z2673⟩,⟨Z3665,(R Z7570 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4016 u8 8),Z7759,(R u65 Z126 65)⟩,⟨(R (R u26 (R Z1328 u10 10) 26) u30 30),(R Z4945 u76 76),(R (R u26 (R Z1328 u10 10) 26) u30 30),(R (R u26 (R Z1328 u10 10) 26) u30 30)⟩,⟨Z2087,(R Z5763 u112 112),Z2087,Z2087⟩,⟨Z2874,(R Z7068 u82 82),Z2874,Z2874⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4322,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u78 Z1559 78),Z5202,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2301 45),(R Z6240 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7357 u16 16),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z772,Z4620,Z772,Z772⟩,⟨Z1743,Z5321,Z1743,Z1743⟩,⟨(R u49 Z2523 49),(R Z6710 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,(R Z7445 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R Z1063 u23 23),(R Z4809 u8 8),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 Z1925 109),Z5498,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u62 Z2736 62),(R (R Z6926 u16 16) u70 70),(R u62 Z2736 62),(R u62 Z2736 62)⟩,⟨Z3756,(R Z7639 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z186,(R Z4076 u76 76),(R Z7788 u30 30),Z186⟩,⟨Z1408,(R Z4992 u76 76),Z1408,Z1408⟩,⟨Z2155,Z5792,Z2155,Z2155⟩,⟨(R u113 Z2937 113),Z7155,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4366,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1602,Z5249,Z1602,Z1602⟩,⟨(R u109 Z2324 109),(R Z6308 u82 82),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3232 u64 64),(R (R Z7376 u16 16) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4694 u112 112),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1781,(R Z5377 u112 112),Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3546,(R Z7471 u82 82),Z3546,Z3546⟩⟩,⟨⟨Z1105,(R (R Z4854 u8 8) u112 112),Z1105,Z1105⟩,⟨Z1981,Z5672,Z1981,Z1981⟩,⟨(R Z2784 u126 126),(R (R Z6942 u70 70) u82 82),(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3799,(R (R Z7658 u30 30) u88 88),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R (R Z7687 u64 64) u88 88),(R u65 Z23 65)⟩,⟨(R u87 Z1193 87),(R Z4882 u8 8),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2026,Z5717,Z2026,Z2026⟩,⟨(R u87 Z2822 87),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z272 u14 14),Z4208,(R Z7839 u64 64),(R Z272 u14 14)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5017 u76 76),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u43 Z2225 43),(R Z5831 u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3037 107),(R (R Z7319 u16 16) u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4528,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5276,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6458 u30 30) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3299,(R Z7404 u82 82),Z3299,Z3299⟩⟩,⟨⟨Z993,(R Z4769 u8 8),Z993,Z993⟩,⟨Z1858,Z5450,Z1858,Z1858⟩,⟨Z2651,(R Z6823 u88 88),Z2651,Z2651⟩,⟨Z3616,Z7526,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3974 u8 8) u76 76),(R Z7729 u64 64),(R u1 Z45 1)⟩,⟨(R u26 Z1255 26),(R Z4928 u76 76),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2055,Z5742,Z2055,Z2055⟩,⟨Z2852,(R Z7012 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u87 Z340 87),Z4256,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1507,(R (R Z5042 u76 76) u112 112),Z1507,Z1507⟩,⟨Z2242,(R (R Z6040 u16 16) u70 70),Z2242,Z2242⟩,⟨(R u124 Z3094 124),(R (R Z7344 u16 16) u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z724,Z4574,Z724,Z724⟩,⟨(R Z1673 u88 88),(R Z5298 u112 112),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2511 113),(R Z6580 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3382,(R (R Z7426 u82 82) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z1009,(R Z4791 u8 8),Z1009,Z1009⟩,⟨Z1884,(R Z5476 u112 112),Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R Z6877 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3680,Z7584,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4030 u8 8) u112 112),(R Z7770 u30 30),Z139⟩,⟨Z1371,(R Z4951 u76 76),Z1371,Z1371⟩,⟨(R Z2096 u112 112),(R Z5769 u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2883,(R Z7086 u30 30),Z2883,Z2883⟩⟩,⟨⟨(R Z404 u88 88),Z4330,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1575,Z5210,Z1575,Z1575⟩,⟨(R u45 Z2311 45),(R Z6256 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3145 109),(R (R Z7362 u16 16) u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z776,(R Z4630 u112 112),Z776,Z776⟩,⟨Z1754,Z5353,Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R (R Z6719 u70 70) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,(R (R Z7452 u64 64) u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u87 Z1072 87),(R Z4840 u8 8),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1939,Z5653,Z1939,Z1939⟩,⟨(R u62 Z2754 62),(R (R Z6930 u16 16) u70 70),(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3761,(R Z7645 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z192 u76 76),(R Z4084 u76 76),(R (R Z7793 u30 30) u64 64),(R Z192 u76 76)⟩,⟨Z1412,(R (R Z4997 u76 76) u112 112),Z1412,Z1412⟩,⟨(R u74 Z2196 74),Z5798,(R u74 Z2196 74),(R u74 Z2196 74)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R (R (R Z7295 u16 16) u82 82) u88 88),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u107 Z556 107),Z4474,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1606 87),Z5254,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2328 109),(R (R Z6316 u30 30) u82 82),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3237,(R Z7384 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R Z959 u23 23),Z4718,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z1792 43),(R Z5385 u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2602 113),(R (R Z6784 u30 30) u82 82),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3563,(R Z7477 u82 82),Z3563,Z3563⟩⟩,⟨⟨Z1114,(R Z4860 u8 8),Z1114,Z1114⟩,⟨(R Z1991 u70 70),Z5681,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2789,(R (R Z6950 u30 30) u70 70),Z2789,Z2789⟩,⟨Z3817,(R Z7663 u88 88),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R Z7696 u64 64),(R u65 Z27 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z4888 u8 8),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2038,Z5721,Z2038,Z2038⟩,⟨Z2830,(R (R Z6991 u64 64) u70 70),Z2830,Z2830⟩⟩,⟨⟨Z318,Z4216,(R Z7847 u64 64),Z318⟩,⟨(R Z1489 u30 30),(R Z5023 u76 76),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2229 107),(R Z5846 u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3045 107),(R Z7328 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4538,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5280 u112 112),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6494,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3322,(R (R Z7411 u82 82) u88 88),Z3322,Z3322⟩⟩,⟨⟨Z997,(R Z4775 u8 8),Z997,Z997⟩,⟨Z1867,(R Z5459 u112 112),Z1867,Z1867⟩,⟨(R u124 Z2659 124),(R Z6839 u30 30),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3620,(R Z7534 u30 30),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3988 u8 8),(R Z7736 u30 30),(R u1 Z89 1)⟩,⟨(R Z1302 u90 90),(R (R Z4932 u76 76) u112 112),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2063,Z5753,Z2063,Z2063⟩,⟨(R Z2861 u64 64),(R (R Z7026 u64 64) u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z344,Z4276,Z344,Z344⟩,⟨Z1514,(R (R Z5050 u76 76) u112 112),Z1514,Z1514⟩,⟨(R u43 Z2247 43),(R (R Z6065 u30 30) u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3098 124),(R Z7348 u16 16),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4590,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1678,(R Z5306 u112 112),Z1678,Z1678⟩,⟨(R u113 Z2515 113),(R (R Z6598 u30 30) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3434,(R (R Z7432 u82 82) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z1035,(R Z4798 u8 8),Z1035,Z1035⟩,⟨Z1888,(R Z5483 u112 112),Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R (R Z6889 u70 70) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3708,Z7595,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z161,(R Z4048 u8 8),(R Z7776 u30 30),Z161⟩,⟨Z1389,(R Z4957 u76 76),Z1389,Z1389⟩,⟨(R Z2101 u112 112),Z5775,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R Z2890 u88 88),(R (R Z7117 u64 64) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4340,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1582,Z5214,Z1582,Z1582⟩,⟨(R u109 Z2315 109),(R Z6280 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3153 u126 126),(R (R Z7367 u16 16) u30 30),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u78 Z817 78),Z4652,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1770,Z5363,Z1770,Z1770⟩,⟨(R u49 Z2532 49),Z6734,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,(R (R Z7456 u30 30) u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u87 Z1084 87),(R (R Z4844 u8 8) u112 112),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1956,Z5659,Z1956,Z1956⟩,⟨Z2770,(R (R (R Z6934 u70 70) u82 82) u88 88),Z2770,Z2770⟩,⟨Z3767,(R Z7650 u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4100 u76 76),(R Z7807 u64 64),(R u1 Z200 1)⟩,⟨(R u26 Z1416 26),(R Z5003 u76 76),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2202,Z5806,Z2202,Z2202⟩,⟨(R u124 Z2975 124),(R (R Z7299 u16 16) u82 82),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z573,Z4488,Z573,Z573⟩,⟨Z1610,Z5260,Z1610,Z1610⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6334 u82 82),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3242,(R Z7388 u16 16),Z3242,Z3242⟩⟩,⟨⟨Z970,(R (R Z4736 u8 8) u76 76),Z970,Z970⟩,⟨(R u107 Z1819 107),Z5397,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),(R Z6790 u82 82),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3570,(R (R Z7485 u64 64) u82 82),Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u88 88),(R Z4864 u8 8),(R (R (R Z1144 u70 70) u82 82) u88 88),(R (R (R Z1144 u70 70) u82 82) u88 88)⟩,⟨(R Z1995 u70 70),Z5694,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2801,(R (R Z6962 u30 30) u70 70),Z2801,Z2801⟩,⟨Z3826,(R Z7673 u88 88),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R Z7703 u30 30),(R u65 Z31 65)⟩,⟨Z1214,(R (R Z4894 u8 8) u112 112),Z1214,Z1214⟩,⟨Z2046,(R Z5727 u112 112),Z2046,Z2046⟩,⟨Z2834,(R (R Z7001 u30 30) u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u87 Z329 87),Z4232,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1494,(R Z5030 u76 76),Z1494,Z1494⟩,⟨(R u107 Z2234 107),(R Z5865 u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3083 124),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 (R u74 Z698 74) 78),Z4554,(R u78 (R u74 Z698 74) 78),(R u78 (R u74 Z698 74) 78)⟩,⟨Z1657,Z5286,Z1657,Z1657⟩,⟨(R u49 Z2491 49),Z6528,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3351,(R Z7415 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z1001,(R (R Z4779 u8 8) u112 112),Z1001,Z1001⟩,⟨Z1875,Z5465,Z1875,Z1875⟩,⟨(R u124 Z2668 124),(R Z6848 u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3641,(R Z7556 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4006 u8 8),(R Z7747 u64 64),(R u65 Z116 65)⟩,⟨(R u26 Z1309 26),(R Z4940 u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2079,Z5757,Z2079,Z2079⟩,⟨Z2867,(R (R Z7035 u64 64) u70 70),Z2867,Z2867⟩⟩,⟨⟨Z384,(R Z4294 u112 112),Z384,Z384⟩,⟨Z1518,Z5197,Z1518,Z1518⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6233 u16 16) u82 82),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3102 124),(R (R Z7353 u16 16) u30 30),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z756,Z4600,Z756,Z756⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5317,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6652 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,(R Z7438 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R Z1039 u82 82),(R Z4805 u8 8),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u45 Z1904 45),(R Z5489 u112 112),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2720 113),(R (R Z6919 u16 16) u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3716,(R Z7617 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z174,(R Z4060 u76 76),(R Z7783 u30 30),Z174⟩,⟨Z1394,(R (R Z4961 u76 76) u112 112),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5785,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2924 113),(R Z7140 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 (R u74 Z503 74) 78),(R Z4350 u112 112),(R u78 (R u74 Z503 74) 78),(R u78 (R u74 Z503 74) 78)⟩,⟨Z1591,Z5218,Z1591,Z1591⟩,⟨(R u109 Z2320 109),(R Z6296 u82 82),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(R Z7372 u16 16),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4672,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1776,(R Z5368 u112 112),Z1776,Z1776⟩,⟨(R u113 Z2553 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3519,(R Z7463 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z1098,(R Z4850 u8 8),Z1098,Z1098⟩,⟨Z1967,Z5666,Z1967,Z1967⟩,⟨Z2779,(R (R Z6938 u70 70) u82 82),Z2779,Z2779⟩,⟨Z3774,(R (R Z7654 u30 30) u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4108 u76 76),(R Z7816 u64 64),(R u65 Z232 65)⟩,⟨(R u26 Z1424 26),(R (R Z5007 u76 76) u112 112),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2214 43),Z5817,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3011 43),(R (R Z7303 u16 16) u82 82),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z589 u10 10),Z4498,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1614,Z5264,Z1614,Z1614⟩,⟨(R u109 Z2360 109),(R (R Z6346 u64 64) u82 82),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3255,(R Z7392 u16 16),Z3255,Z3255⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4742 u8 8) u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1833,(R Z5408 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R Z6797 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3578,(R Z7502 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u87 Z1185 87),(R Z4870 u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2015,Z5704,Z2015,Z2015⟩,⟨(R Z2812 u23 23),(R (R Z6972 u70 70) u88 88),(R Z2812 u23 23),(R Z2812 u23 23)⟩,⟨Z3831,(R (R Z7677 u64 64) u88 88),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37005 ok37005)
