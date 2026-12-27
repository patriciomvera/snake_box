import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s26648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 9298023798844391161900) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062970472298791108) (lf 10738630676) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 139104396091621)) (node (node (lf 13490004103) (lf 954870333990141982) (lf 13490004103) (lf 13490004103)) (node (lf 11879637135) (lf 950340894362599432) (lf 11879637135) (lf 11879637135)) (node (lf 729159) (lf 1098982773421408318) (lf 729159) (lf 729159)) (lf 1675403390463279188)) (node (node (lf 11879587977) (lf 1135023667417153620) (lf 11879587977) (lf 11879587977)) (node (lf 134153036513444) (lf 116010422566962) (lf 134153036513444) (lf 134153036513444)) (node (lf 1040479) (lf 8707718983484380266544) (lf 1040479) (lf 1040479)) (lf 1148553160883421374)) (node (node (lf 1288081174635470870) (lf 7379454321087469649950) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1614019) (lf 846773496096096264) (lf 1614019) (lf 1614019)) (lf 7449927719) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792726454291169416) (lf 7600959383852160712768) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8781650092566125297862) (lf 11007164452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192090831)) (node (node (lf 5033287691) (lf 1144021519011135528) (lf 5033287691) (lf 5033287691)) (node (lf 1071961176731369638) (lf 950349690858405902) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 2023647) (lf 91270471270436) (lf 2023647) (lf 2023647)) (lf 2023543)) (node (node (lf 5704425491) (lf 7084261376612771282968) (lf 5704425491) (lf 5704425491)) (node (lf 1405158271937216536) (lf 116011228954686) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 843877) (lf 13154877508) (lf 843877) (lf 843877)) (lf 3326217)) (node (node (lf 123708011454623) (lf 8855301933377975222302) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302198343) (lf 846758103201513484) (lf 5302198343) (lf 5302198343)) (lf 13282160193960349040712) (lf 3195205))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416811) (lf 9298167925027583557696) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027448521) (lf 1044928582776586282) (lf 14027448521) (lf 14027448521)) (lf 62129856913489)) (node (node (lf 1155205) (lf 927847081589628992) (lf 1155205) (lf 1155205)) (node (lf 11879686313) (lf 1071972719723921428) (lf 11879686313) (lf 11879686313)) (node (lf 14564368537) (lf 114360215797796) (lf 14564368537) (lf 14564368537)) (lf 2056315)) (node (node (lf 188423) (lf 7379472332187444281368) (lf 188423) (lf 188423)) (node (lf 4362592287) (lf 1099005866588143720) (lf 4362592287) (lf 4362592287)) (lf 1892515) (lf 3424537)) (node (node (lf 10773096719422698307588) (lf 9372026940224896368670) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729796874249) (lf 846770197829599244) (lf 57729796874249) (lf 57729796874249)) (lf 16175145161) (lf 3424597))) (node (node (node (lf 13355786375) (lf 1008913529116033048) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577765) (lf 8855446074954330406990) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728707) (lf 1044932980823097394) (lf 1728707) (lf 1728707)) (lf 132506789224625)) (node (node (lf 13892837519) (lf 954873083104755784) (lf 13892837519) (lf 13892837519)) (node (lf 16174686377) (lf 14161313828) (lf 16174686377) (lf 16174686377)) (node (lf 1826971) (lf 103365501976618) (lf 1826971) (lf 1826971)) (lf 139104664527037)) (node (node (lf 88520954912905) (lf 9371846792941266337816) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028280) (lf 792721504474628104) (lf 175926223028280) (lf 175926223028280)) (lf 7852564549) (lf 3326245)) (node (node (lf 1035920284480454790) (lf 7822320299542938452008) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302214667) (lf 846767998940528654) (lf 5302214667) (lf 5302214667)) (lf 16040943819) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 9298059827641410191404) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062970471896088716) (lf 97866467393556) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 139104396091565)) (node (node (lf 11342520453) (lf 1134996726899245086) (lf 11342520453) (lf 11342520453)) (node (lf 16040468623) (lf 950357387037261832) (lf 16040468623) (lf 16040468623)) (node (lf 778311) (lf 1062963872007028816) (lf 778311) (lf 778311)) (lf 16443662549)) (node (node (lf 792721504878035080) (lf 1080987066810892384) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 4228325427) (lf 1044951123972915250) (lf 4228325427) (lf 4228325427)) (node (lf 2089183) (lf 130853695766576) (lf 2089183) (lf 2089183)) (lf 3195139)) (node (node (lf 105014166282395) (lf 9297915704756752678942) (lf 105014166282395) (lf 105014166282395)) (node (lf 11953868501719538221060) (lf 1044909887320424456) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16040927463) (lf 3326265))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881915941000) (lf 9298059838636526469184) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8781650092016033906830) (lf 91270202982438) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203907735759)) (node (node (lf 13624254603) (lf 927848737165393964) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176328683662) (lf 950363984509779982) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 2023575) (lf 8560081973902582349860) (lf 2023575) (lf 2023575)) (lf 974951)) (node (node (lf 10268876947) (lf 8264852997332330070040) (lf 10268876947) (lf 10268876947)) (node (lf 172631513350186) (lf 130856045215854) (lf 172631513350186) (lf 172631513350186)) (node (lf 942183) (lf 13960183888) (lf 942183) (lf 942183)) (lf 3293453)) (node (node (lf 15101075617) (lf 9298059819944828796958) (lf 15101075617) (lf 15101075617)) (node (lf 6912794631) (lf 792721504743063564) (lf 6912794631) (lf 6912794631)) (lf 13282160193960348811304) (lf 3342661))) (node (node (node (lf 13221666949) (lf 878294296514854936) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 9372081002112122585152) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948553) (lf 801737501433020464) (lf 16174948553) (lf 16174948553)) (lf 62129722695729)) (node (node (lf 1215988393071165446) (lf 954868679756505152) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12953460905) (lf 14161510560) (lf 12953460905) (lf 12953460905)) (node (lf 1777865) (lf 8560081975002093977638) (lf 1777865) (lf 1777865)) (lf 17114833147)) (node (node (lf 10671546515) (lf 9297933715856727310360) (lf 10671546515) (lf 10671546515)) (node (lf 1040447) (lf 1099009165123027054) (lf 1040447) (lf 1040447)) (lf 1990851) (lf 3440925)) (node (node (lf 10773348923200854310916) (lf 7822194198753371848744) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99135754527527676485861384) (lf 936852085981970444) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8855486620552901755048) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 1144003925751349272) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 8855446078252865290324) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327403610181) (lf 104464342564920) (lf 64327403610181) (lf 64327403610181)) (lf 1085498367650955440)) (node (node (lf 14026924173) (lf 1144024269602144328) (lf 14026924173) (lf 14026924173)) (node (lf 942131) (lf 950363986120392742) (lf 942131) (lf 942131)) (node (lf 2056395) (lf 1062952877561839658) (lf 2056395) (lf 2056395)) (lf 1139548160517701820)) (node (node (lf 972865490711134344) (lf 8265096191712208519192) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115691421873) (lf 936836692550746120) (lf 106115691421873) (lf 106115691421873)) (lf 16443580645) (lf 3309863)) (node (node (lf 22542605918217) (lf 9298113868637915480104) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663115) (lf 1044938477173276686) (lf 1663115) (lf 1663115)) (lf 9224444023324234301610) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 8855392013067104190508) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523139599) (lf 747687708834709540) (lf 44535523139599) (lf 44535523139599)) (lf 16980484269)) (node (node (lf 13490135177) (lf 774711505823563816) (lf 13490135177) (lf 13490135177)) (node (lf 12819193999) (lf 950367282642059272) (lf 12819193999) (lf 12819193999)) (node (lf 1777875) (lf 15570567272) (lf 1777875) (lf 1777875)) (lf 16980549861)) (node (node (lf 936845490254889096) (lf 1144037461594194016) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 7986470969) (lf 14161510456) (lf 7986470969) (lf 7986470969)) (node (lf 1585320401457315920) (lf 1540152) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293443)) (node (node (lf 8191210140627843104910) (lf 8264916051025648255006) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14295834821) (lf 936852085713534984) (lf 14295834821) (lf 14295834821)) (lf 16040911047) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 10994736873683535806474) (lf 8855365002464456196160) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62128917192783) (lf 1062940782262845478) (lf 62128917192783) (lf 62128917192783)) (lf 17114718439)) (node (node (lf 13624500363) (lf 1080958479508570156) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446957) (lf 950350790772703252) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973385289) (lf 11006312484) (lf 5973385289) (lf 5973385289)) (lf 17114783987)) (node (node (lf 117108257235077) (lf 6346436649659320827928) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980123837) (lf 1540191) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1071986466303623276) (lf 1892581) (lf 1892581)) (lf 3293455)) (node (node (lf 352291) (lf 8265096195010743402526) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 882793497290637324) (lf 15503843527) (lf 15503843527)) (lf 15638257865) (lf 3244363))) (node (node (node (lf 1006706695) (lf 864780748853870616) (lf 1006706695) (lf 1006706695)) (node (lf 11068532859376786292772) (lf 9371900862525073948744) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1974481) (lf 936845490254381104) (lf 1974481) (lf 1974481)) (lf 13577312605488242360368)) (node (node (lf 1171595) (lf 1008911876090257472) (lf 1171595) (lf 1171595)) (node (lf 16174817457) (lf 116009483042852) (lf 16174817457) (lf 16174817457)) (node (lf 1007699) (lf 11140530214) (lf 1007699) (lf 1007699)) (lf 17114816747)) (node (node (lf 31337759285257) (lf 7822284261949826400280) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114341567) (lf 846753704886501384) (lf 17114341567) (lf 17114341567)) (lf 1876069) (lf 3408159)) (node (node (lf 11611185285) (lf 9371720700947792756776) (lf 11611185285) (lf 11611185285)) (node (lf 8560262142083443769540) (lf 12617613324) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315742763) (lf 3391835))) (node (node (node (lf 9740061028098481635332) (lf 774708756708950046) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8707655931444491223180) (lf 9372026969911710318676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544182333624451366932) (lf 1310776) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16846332147)) (node (node (lf 14027071631) (lf 1135020366734786638) (lf 14027071631) (lf 14027071631)) (node (lf 16443220147) (lf 1062965521677123622) (lf 16443220147) (lf 16443220147)) (node (lf 15101305045) (lf 1044931877552980016) (lf 15101305045) (lf 15101305045)) (lf 14093884496544902529118)) (node (node (lf 86871821664394) (lf 8855446045267516456984) (lf 86871821664394) (lf 86871821664394)) (node (lf 869299194305052832) (lf 846766899026231304) (lf 869299194305052832) (lf 869299194305052832)) (lf 15906676933) (lf 3244331)) (node (node (lf 57727649128487) (lf 9371954888128416448552) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906463885) (lf 747685509006147604) (lf 15906463885) (lf 15906463885)) (lf 68727060930605) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (node (lf 97318121808009) (lf 9298167914032467279916) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028197556239) (lf 103365100175396) (lf 61028197556239) (lf 61028197556239)) (lf 69826572574799)) (node (node (lf 1006739467) (lf 954855490918711336) (lf 1006739467) (lf 1006739467)) (node (lf 16040583335) (lf 1098994316682887176) (lf 16040583335) (lf 16040583335)) (node (lf 1777815) (lf 6494001601647080685604) (lf 1777815) (lf 1777815)) (lf 2007269)) (node (node (lf 10403094675) (lf 1144052854756982908) (lf 10403094675) (lf 10403094675)) (node (lf 4362543145) (lf 130856044576824) (lf 4362543145) (lf 4362543145)) (node (lf 8302034753247350751392) (lf 1044939579771912254) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178761)) (node (node (lf 106113677910169) (lf 7379562407478526738462) (lf 106113677910169) (lf 106113677910169)) (node (lf 15369674949) (lf 104462731952136) (lf 15369674949) (lf 15369674949)) (lf 9076870068535266164902) (lf 3506497))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 1053936882281627786) (lf 8855392024062220468288) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027448521) (lf 801734202898137130) (lf 14027448521) (lf 14027448521)) (lf 1974385)) (node (node (lf 11610988683) (lf 1144008874291871788) (lf 11610988683) (lf 11610988683)) (node (lf 1369155862660481064) (lf 950363984912433172) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 5973286937) (lf 1062952877159186468) (lf 5973286937) (lf 5973286937)) (lf 16510779608)) (node (node (lf 1237015) (lf 8855193843688383250456) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 14966833214) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 127557308317776) (lf 1876131) (lf 1876131)) (lf 3277077)) (node (node (lf 1400995) (lf 8855446048566051340318) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 846766899294666764) (lf 40136939708425) (lf 40136939708425)) (lf 132506789388457) (lf 3244369))) (node (node (node (lf 4765048839) (lf 927848735823216664) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125925) (lf 9372081006510169096264) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 11812470832) (lf 1728595) (lf 1728595)) (lf 132507192074449)) (node (node (lf 13892706439) (lf 1135012670153392192) (lf 13892706439) (lf 13892706439)) (node (lf 12953460909) (lf 1044951123033391140) (lf 12953460909) (lf 12953460909)) (node (lf 1810635) (lf 1071960076548161574) (lf 1810635) (lf 1810635)) (lf 208915598884980)) (node (node (lf 10330573028832560988180) (lf 9371810764144247308312) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1581121) (lf 720657313366704136) (lf 1581121) (lf 1581121)) (lf 7047258149) (lf 3178789)) (node (node (lf 1368103) (lf 8265006128515753967656) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769480) (lf 765699907113009166) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846266603) (lf 3318163))) (node (node (node (lf 9740205152083657170950) (lf 864777994370547742) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879669927) (lf 9372081019704308629600) (lf 11879669927) (lf 11879669927)) (node (lf 9003002018649834406036) (lf 129754989854828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007157)) (node (node (lf 14026907785) (lf 1008922877850550356) (lf 14026907785) (lf 14026907785)) (node (lf 16443220133) (lf 14161362986) (lf 16443220133) (lf 16443220133)) (node (lf 16980353237) (lf 1044938479454978096) (lf 16980353237) (lf 16980353237)) (lf 115457101795695841518534718)) (node (node (lf 2326540) (lf 9372026936926361485336) (lf 2326540) (lf 2326540)) (node (lf 106115489988768) (lf 747672308692598792) (lf 106115489988768) (lf 106115489988768)) (lf 15369543845) (lf 3178801)) (node (node (lf 31339370061861) (lf 7600923344060025405484) (lf 31339370061861) (lf 31339370061861)) (node (lf 15906611397) (lf 87970862792724) (lf 15906611397) (lf 15906611397)) (lf 16175177963) (lf 3228009))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 90117) (lf 90117)) (node (lf 57727112224777) (lf 9371810775139363586092) (lf 57727112224777) (lf 57727112224777)) (node (lf 990906280788394124) (lf 846766899831537684) (lf 990906280788394124) (lf 990906280788394124)) (lf 16175177957)) (node (node (lf 92919001325703) (lf 1008895937332641822) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040468647) (lf 116009215262728) (lf 16040468647) (lf 16040468647)) (node (lf 974937) (lf 12751994942) (lf 974937) (lf 974937)) (lf 13724936101522781798484)) (node (node (lf 14027071625) (lf 1144030864524427348) (lf 14027071625) (lf 14027071625)) (node (lf 134153036513428) (lf 116011094655026) (lf 134153036513428) (lf 134153036513428)) (node (lf 778271) (lf 104465416306736) (lf 778271) (lf 778271)) (lf 9408965512754617893054)) (node (node (lf 10551960982613777367054) (lf 7822176178857304195102) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 8560081958509419560968) (lf 1630403) (lf 1630403)) (lf 7986798631) (lf 3424567))) (node (node (node (lf 1089541) (lf 3342709) (lf 1089541) (lf 1089541)) (node (lf 1044931881915957412) (lf 7822320312737077985344) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8191291231262545068174) (lf 765703206855852070) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175194347)) (node (node (lf 5033517067) (lf 864785690750451747) (lf 5033517067) (lf 5033517067)) (node (lf 1071953479747289230) (lf 950350790370050062) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1826967) (lf 846770199440212004) (lf 1826967) (lf 1826967)) (lf 974963)) (node (node (lf 5704458261) (lf 7379409281792660979736) (lf 5704458261) (lf 5704458261)) (node (lf 4228276267) (lf 116011631607876) (lf 4228276267) (lf 4228276267)) (node (lf 876645) (lf 1044949475376562256) (lf 876645) (lf 876645)) (lf 3178765)) (node (node (lf 12953329817) (lf 9298023791147809767454) (lf 12953329817) (lf 12953329817)) (node (lf 6912811079) (lf 738678309214519308) (lf 6912811079) (lf 6912811079)) (lf 13282160193960349040680) (lf 3227973))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 9371954901322555981888) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 1062942981286101034) (lf 15101206735) (lf 15101206735)) (lf 62129856913457)) (node (node (lf 1417357) (lf 927848738507571264) (lf 1417357) (lf 1417357)) (node (lf 12953460909) (lf 14161182740) (lf 12953460909) (lf 12953460909)) (node (lf 15101272265) (lf 846770199574429734) (lf 15101272265) (lf 15101272265)) (lf 8523849851)) (node (node (lf 10268893331) (lf 7822194189957278826520) (lf 10268893331) (lf 10268893331)) (node (lf 8523358271) (lf 15570985064) (lf 8523358271) (lf 8523358271)) (lf 1990891) (lf 3522841)) (node (node (lf 10773348923201055662114) (lf 9372080983420424912926) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 99135754527527676485877828) (lf 846773496364531724) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16175145129) (lf 3490133))) (node (node (node (lf 11208351879) (lf 1080971123154092056) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511117) (lf 9298167932724164952142) (lf 103915728511117) (lf 103915728511117)) (node (lf 1990867) (lf 1098976176351641650) (lf 1990867) (lf 1990867)) (lf 1085498367919587504)) (node (node (lf 9597722761) (lf 954873085252239432) (lf 9597722761) (lf 9597722761)) (node (lf 16174817457) (lf 950357389050527782) (lf 16174817457) (lf 16174817457)) (node (lf 1728715) (lf 882808892466692138) (lf 1728715) (lf 1728715)) (lf 1139548161054703836)) (node (node (lf 720660063086346376) (lf 7822347312344609701912) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 175926223028272) (lf 801728703729385480) (lf 175926223028272) (lf 175926223028272)) (lf 7852564517) (lf 3162407)) (node (node (lf 1384489) (lf 8855364989270316662824) (lf 1384489) (lf 1384489)) (node (lf 12175328513094792527882) (lf 846770197963816974) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16040943787) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 9371846803936382615596) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472298741900) (lf 9932570644) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16175177901)) (node (node (lf 13490004101) (lf 1135014319085289502) (lf 13490004101) (lf 13490004101)) (node (lf 12819194023) (lf 116007603994632) (lf 12819194023) (lf 12819194023)) (node (lf 581655) (lf 13959954512) (lf 581655) (lf 581655)) (lf 2007283)) (node (node (lf 936836692953890952) (lf 1080987068958376032) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 3825623079) (lf 1071972721737187378) (lf 3825623079) (lf 3825623079)) (node (lf 1826975) (lf 12617924658) (lf 1826975) (lf 1826975)) (lf 3227907)) (node (node (lf 105014166282391) (lf 9371702681051725103134) (lf 105014166282391) (lf 105014166282391)) (node (lf 11953940559313576148996) (lf 9127264264) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16577798375) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 9371846814931498893376) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 103365234393126) (lf 1712209) (lf 1712209)) (lf 17114734831)) (node (node (lf 10403045515) (lf 954870334929666092) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 1071972719321268238) (lf 1450033) (lf 1450033)) (node (lf 9076798002143725928598) (lf 96768029491236) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2023667)) (node (node (lf 117108257235091) (lf 8855148807692109463576) (lf 117108257235091) (lf 117108257235091)) (node (lf 172631513251882) (lf 134154580099188) (lf 172631513251882) (lf 172631513251882)) (node (lf 843843) (lf 1062977068025610344) (lf 843843) (lf 843843)) (lf 3162383)) (node (node (lf 1008911880453079192) (lf 9371846796239801221150) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893181639) (lf 801728703997820940) (lf 13893181639) (lf 13893181639)) (lf 13282160193960214593576) (lf 3424585))) (node (node (node (lf 13221798021) (lf 774708756306296856) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 7822347338732888768584) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712329) (lf 96767761121328) (lf 1712329) (lf 1712329)) (lf 62129722499121)) (node (node (lf 1216014781350232070) (lf 954870336271843392) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1450153) (lf 14966816928) (lf 1450153) (lf 1450153)) (node (lf 14564270233) (lf 96768163708966) (lf 14564270233) (lf 14564270233)) (lf 16980599027)) (node (node (lf 10671546503) (lf 9371720692151699734552) (lf 10671546503) (lf 10671546503)) (node (lf 8523341855) (lf 15973638254) (lf 8523341855) (lf 8523341855)) (lf 1990819) (lf 3490077)) (node (node (lf 11611218085) (lf 8264916056523206393896) (lf 11611218085) (lf 11611218085)) (node (lf 128107132035269) (lf 1044938477039058956) (lf 128107132035269) (lf 128107132035269)) (lf 1925227) (lf 3473751))) (node (node (node (lf 1122313) (lf 1144021517937393688) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 9298167936022699835476) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610133) (lf 114359947362360) (lf 64327403610133) (lf 64327403610133)) (lf 1085497268139327664)) (node (node (lf 10805698697) (lf 954876381639639118) (lf 10805698697) (lf 10805698697)) (node (lf 133052920774802) (lf 950367284655325222) (lf 133052920774802) (lf 133052920774802)) (node (lf 1663131) (lf 1071960076816597034) (lf 1663131) (lf 1663131)) (lf 9335178535360133824700)) (node (node (lf 972865490711117960) (lf 8855392002071987912728) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115691421857) (lf 1044923083607834632) (lf 106115691421857) (lf 106115691421857)) (lf 15638241477) (lf 3326247)) (node (node (lf 57727112241189) (lf 9371900844932887904296) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197963) (lf 1062952875682791438) (lf 13893197963) (lf 13893197963)) (lf 1941613) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 97318121824393) (lf 9298113870836938735660) (lf 97318121824393) (lf 97318121824393)) (node (lf 61028331806791) (lf 765702107344224292) (lf 61028331806791) (lf 61028331806791)) (lf 9298240007368016167084)) (node (node (lf 13490266249) (lf 878296496611885096) (lf 13490266249) (lf 13490266249)) (node (lf 16040583339) (lf 1044951121154342920) (lf 16040583339) (lf 16040583339)) (node (lf 1827033) (lf 15839002732) (lf 1827033) (lf 1827033)) (lf 16980549845)) (node (node (lf 936845490254872712) (lf 1144037463741677664) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 4228276247) (lf 116011227922488) (lf 4228276247) (lf 4228276247)) (node (lf 193520556818520) (lf 15570108472) (lf 193520556818520) (lf 193520556818520)) (lf 3350935)) (node (node (lf 8191210140627843072142) (lf 8855211861385427648542) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15369576645) (lf 1044938476770623496) (lf 15369576645) (lf 15369576645)) (lf 16040911015) (lf 3375425))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 11611234443) (lf 9298086860234290741312) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192777) (lf 1098969579281874982) (lf 62128917192777) (lf 62128917192777)) (lf 16040911055)) (node (node (lf 7453250302387237781643) (lf 1080971124496269356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446953) (lf 950357387842568212) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973385241) (lf 882808892064038948) (lf 5973385241) (lf 5973385241)) (lf 17114783975)) (node (node (lf 14295441557) (lf 7084306412609045069848) (lf 14295441557) (lf 14295441557)) (node (lf 139101174472877) (lf 1827004) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925349) (lf 15839232108) (lf 1925349) (lf 1925349)) (lf 3326223)) (node (node (lf 417827) (lf 8855392005370522796062) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 1062937482385784844) (lf 13893165191) (lf 13893165191)) (lf 15638257833) (lf 3359055))) (node (node (node (lf 2617319431) (lf 864774695835664408) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292621) (lf 8855446071655795523656) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206729) (lf 1044931881311469616) (lf 15101206729) (lf 15101206729)) (lf 13577312604388730732592)) (node (node (lf 13892706443) (lf 1008913531800387648) (lf 13892706443) (lf 13892706443)) (node (lf 1974449) (lf 116011094540324) (lf 1974449) (lf 1974449)) (node (lf 1007691) (lf 882808892198256678) (lf 1007691) (lf 1007691)) (lf 1144052860663513322)) (node (node (lf 48932092846089) (lf 8265006119719660945432) (lf 48932092846089) (lf 48932092846089)) (node (lf 140200686117023) (lf 7231754255613330292744) (lf 140200686117023) (lf 140200686117023)) (lf 7315726437) (lf 3440927)) (node (node (lf 15369347237) (lf 7379562412976084877352) (lf 15369347237) (lf 15369347237)) (node (lf 7969930299079227113608) (lf 104463000387596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449960491) (lf 3440987))) (node (node (node (lf 9740205143286557491204) (lf 878296495940796446) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488486540) (lf 9372081013107238862932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544308436063486623764) (lf 107764757299268) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16443662515)) (node (node (lf 14027202703) (lf 1135020368882270286) (lf 14027202703) (lf 14027202703)) (node (lf 12013838485) (lf 1071972720931880998) (lf 12013838485) (lf 12013838485)) (node (lf 1843421) (lf 1062946276330897456) (lf 1843421) (lf 1843421)) (lf 14093884496544902398014)) (node (node (lf 19059081228) (lf 9298167903037351002136) (lf 19059081228) (lf 19059081228)) (node (lf 106115624304816) (lf 7231862342004387381256) (lf 106115624304816) (lf 106115624304816)) (lf 15906676901) (lf 3309867)) (node (node (lf 31338833174537) (lf 9372026945722454507560) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906513093) (lf 765699907515662356) (lf 15906513093) (lf 15906513093)) (lf 13429734148749317144620) (lf 3457383)))) (node (node (node (node (lf 1597579) (lf 3178869) (lf 1597579) (lf 1597579)) (node (lf 128104984289445) (lf 9371954890327439704108) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929465414) (lf 1044925284241702948) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13503521126143666995278)) (node (node (lf 2885787659) (lf 954870334661230632) (lf 2885787659) (lf 2885787659)) (node (lf 16040386703) (lf 14161084424) (lf 16040386703) (lf 16040386703)) (node (lf 1728711) (lf 747687701855387684) (lf 1728711) (lf 1728711)) (lf 2007253)) (node (node (lf 12013707411) (lf 1144052856904466556) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 134154579509304) (lf 4362543129) (lf 4362543129)) (node (lf 1013431976714764448) (lf 12752224318) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3211529)) (node (node (lf 123705863954585) (lf 7600923336363444011038) (lf 123705863954585) (lf 123705863954585)) (node (lf 14295801989) (lf 114358336749576) (lf 14295801989) (lf 14295801989)) (lf 1908841) (lf 3522881))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 9298113881832055013440) (lf 1417261) (lf 1417261)) (node (lf 15101206735) (lf 93469226237994) (lf 15101206735) (lf 15101206735)) (lf 62129856946281)) (node (node (lf 1155211) (lf 1144021519279570988) (lf 1155211) (lf 1155211)) (node (lf 1369155863667154988) (lf 950367283447365652) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 15101272277) (lf 1071960076413943844) (lf 15101272277) (lf 15101272277)) (lf 135256306680024)) (node (node (lf 2080579607) (lf 9297915701458217795608) (lf 2080579607) (lf 2080579607)) (node (lf 532543) (lf 1044951125180874820) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 129756331606096) (lf 1925351) (lf 1925351)) (lf 3326229)) (node (node (lf 1466531) (lf 9298167906335885885470) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 7231862344203410636812) (lf 57729796874309) (lf 57729796874309)) (lf 15638241481) (lf 3342673))) (node (node (node (lf 9597689991) (lf 954852741401444376) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884139) (lf 8855392031758801862734) (lf 130304812884139) (lf 130304812884139)) (node (lf 696403) (lf 97867272749106) (lf 696403) (lf 696403)) (lf 132507057856721)) (node (node (lf 1302671) (lf 1135014321366990912) (lf 1302671) (lf 1302671)) (node (lf 132504104607917) (lf 1062965521542905892) (lf 132504104607917) (lf 132504104607917)) (node (lf 2056413) (lf 12617826342) (lf 2056413) (lf 2056413)) (lf 208915598884972)) (node (node (lf 10330573028832560988168) (lf 7822320290746845429784) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356228145) (lf 738678308946083848) (lf 35738356228145) (lf 35738356228145)) (lf 7852630117) (lf 3195173)) (node (node (lf 10847144904496058220550) (lf 8855301938875533361192) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443753096) (lf 792721504877281294) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726091) (lf 3375457))) (node (node (node (lf 9740205152083657170948) (lf 878307491057238046) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879669903) (lf 9372081028500401651824) (lf 11879669903) (lf 11879669903)) (node (lf 9002984002601856041108) (lf 134153036365940) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727329415253)) (node (node (lf 11879587981) (lf 1080980469741125716) (lf 11879587981) (lf 11879587981)) (node (lf 16443220117) (lf 116011094638640) (lf 16443220117) (lf 16443220117)) (node (lf 2072797) (lf 1062952877964492848) (lf 2072797) (lf 2072797)) (lf 1148555360443678942)) (node (node (lf 19059081228) (lf 9372080980121890029592) (lf 19059081228) (lf 19059081228)) (node (lf 1597507) (lf 8560036922513145774088) (lf 1597507) (lf 1597507)) (lf 1892455) (lf 3211569)) (node (node (lf 26940786647049) (lf 7822284272944942678060) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832672909) (lf 103364831641620) (lf 14832672909) (lf 14832672909)) (lf 132507057873069) (lf 3260777))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 31339370061833) (lf 8265042159511796252716) (lf 31339370061833) (lf 31339370061833)) (node (lf 1062963874826322060) (lf 846767999343181844) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 132507057823917)) (node (node (lf 110512261111943) (lf 1008913529518686238) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819243151) (lf 950349690455752712) (lf 12819243151) (lf 12819243151)) (node (lf 729111) (lf 1062957274937262148) (lf 729111) (lf 729111)) (lf 1675407238955302996)) (node (node (lf 14027202697) (lf 1144030866671910996) (lf 14027202697) (lf 14027202697)) (node (lf 134152365310100) (lf 950363986925699122) (lf 134152365310100) (lf 134152365310100)) (node (lf 1843423) (lf 114361021104176) (lf 1843423) (lf 1843423)) (lf 3162371)) (node (node (lf 88521357615255) (lf 8264898036627138740254) (lf 88521357615255) (lf 88521357615255)) (node (lf 1663171) (lf 96766150443016) (lf 1663171) (lf 1663171)) (lf 6912794663) (lf 3227961))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 8560081976655523119240) (lf 8265042170506912530496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8781650092566125297806) (lf 792724804620124198) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203907735783)) (node (node (lf 10403029131) (lf 864785697394393132) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176731369614) (lf 950357387439915022) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 2023623) (lf 792723698129174564) (lf 2023623) (lf 2023623)) (lf 8523800679)) (node (node (lf 5704425477) (lf 7600770210677578252312) (lf 5704425477) (lf 5704425477)) (node (lf 8254808107) (lf 127557510332520) (lf 8254808107) (lf 8254808107)) (node (lf 827459) (lf 1062963873886077008) (lf 827459) (lf 827459)) (lf 3195149)) (node (node (lf 15100813465) (lf 9371810767442782191646) (lf 15100813465) (lf 15100813465)) (node (lf 6912860231) (lf 747685508469276684) (lf 6912860231) (lf 6912860231)) (lf 108807456308923179341512744) (lf 3260741))) (node (node (node (lf 13221601413) (lf 734173610880778264) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964965) (lf 9298239982621621616704) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174948559) (lf 1098971778305130538) (lf 16174948559) (lf 16174948559)) (lf 62129856716849)) (node (node (lf 11610988677) (lf 954868679756480547) (lf 11610988677) (lf 11610988677)) (node (lf 1450157) (lf 96767761342512) (lf 1450157) (lf 1450157)) (node (lf 1843417) (lf 792724797640802342) (lf 1843417) (lf 1843417)) (lf 1024123)) (node (node (lf 10671562903) (lf 8264916047727113371672) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956063) (lf 1071986467847127148) (lf 69823350956063) (lf 69823350956063)) (lf 1925315) (lf 3375389)) (node (node (lf 88255274378863047984037892) (lf 7084324435803647606824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135164195684672269221896) (lf 103363488710668) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132506789159081) (lf 3359063))) (node (node (node (lf 11208417415) (lf 1134996726496591896) (lf 11208417415) (lf 11208417415)) (node (lf 130304812916909) (lf 9298239990318203011150) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728659) (lf 11946688562) (lf 1728659) (lf 1728659)) (lf 8892402629997261095088)) (node (node (lf 10805698701) (lf 1008916280780783688) (lf 10805698701) (lf 10805698701)) (node (lf 1466419) (lf 116009617260582) (lf 1466419) (lf 1466419)) (node (lf 2056403) (lf 936852087995236394) (lf 2056403) (lf 2056403)) (lf 1139548161054703804)) (node (node (lf 972865490711134356) (lf 9298086838244058185752) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1441187619047669808) (lf 87970057486344) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 6778560549) (lf 3211559)) (node (node (lf 26940786663461) (lf 8265096200508301541416) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695947) (lf 855787292823371790) (lf 1695947) (lf 1695947)) (lf 16846250155) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 9371873825534146887724) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 12617678868) (lf 1695823) (lf 1695823)) (lf 16980484325)) (node (node (lf 92919001325701) (lf 1144003926154002462) (lf 92919001325701) (lf 92919001325701)) (node (lf 11476983951) (lf 116011094310920) (lf 11476983951) (lf 11476983951)) (node (lf 974871) (lf 1062977066146562152) (lf 974871) (lf 974871)) (lf 16980549875)) (node (node (lf 936845489046913160) (lf 1135030262339436640) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 7986421811) (lf 1098994319501459506) (lf 7986421811) (lf 7986421811)) (node (lf 1843297) (lf 127555295051826) (lf 1843297) (lf 1843297)) (lf 3252619)) (node (node (lf 8191075032088930599054) (lf 7084324430306089467934) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115941660810297348) (lf 855787292420718600) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257863) (lf 3391803))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 3020251147) (lf 7822347334334842257472) (lf 3020251147) (lf 3020251147)) (node (lf 53331750412361) (lf 936839992696242214) (lf 53331750412361) (lf 53331750412361)) (lf 16175194319)) (node (node (lf 11476787339) (lf 1008900885470511148) (lf 11476787339) (lf 11476787339)) (node (lf 35737416605737) (lf 14161133582) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777753) (lf 103365099323428) (lf 1777753) (lf 1777753)) (lf 2089207)) (node (node (lf 14295408787) (lf 9297870665461944008728) (lf 14295408787) (lf 14295408787)) (node (lf 1414197357364789290) (lf 1540179) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 876611) (lf 1071984267280367720) (lf 876611) (lf 876611)) (lf 3211535)) (node (node (lf 303139) (lf 7822347315643144585246) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 87970325921804) (lf 15503794375) (lf 15503794375)) (lf 16175145191) (lf 3457353))) (node (node (node (lf 7231862348606289805445) (lf 878296495538143256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 8855392028460266979400) (lf 59926672416781) (lf 59926672416781)) (node (lf 16175079633) (lf 103365905481776) (lf 16175079633) (lf 16175079633)) (lf 62129454063665)) (node (node (lf 1216014782356905990) (lf 1008911876090232867) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 16174686377) (lf 950350791846445092) (lf 16174686377) (lf 16174686377)) (node (lf 1777817) (lf 103365233541158) (lf 1777817) (lf 1777817)) (lf 16980599019)) (node (node (lf 711652314142883974) (lf 7379562404179991855128) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523341855) (lf 16376291444) (lf 8523341855) (lf 8523341855)) (lf 1597603) (lf 3522845)) (node (node (lf 11342749829) (lf 8855211866882985787432) (lf 11342749829) (lf 11342749829)) (node (lf 128106595131529) (lf 1062952875548573708) (lf 128106595131529) (lf 128106595131529)) (lf 7449976939) (lf 3490135))) (node (node (node (lf 22541666164743) (lf 756694358199435294) (lf 22541666164743) (lf 22541666164743)) (node (lf 6936768500368374268044) (lf 9371954912317672259668) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 64327135043605) (lf 127554087092280) (lf 64327135043605) (lf 64327135043605)) (lf 1990771)) (node (node (lf 14026924169) (lf 954876383787122766) (lf 14026924169) (lf 14026924169)) (node (lf 12685041829) (lf 950373881725190182) (lf 12685041829) (lf 12685041829)) (node (lf 2056347) (lf 12617859114) (lf 2056347) (lf 2056347)) (lf 1139544861982818492)) (node (node (lf 10671579283) (lf 9298113859841822457880) (lf 10671579283) (lf 10671579283)) (node (lf 106115691323553) (lf 1098966279136378888) (lf 106115691323553) (lf 106115691323553)) (lf 15638241445) (lf 3162411)) (node (node (lf 31339370061863) (lf 8855446054063609479208) (lf 31339370061863) (lf 31339370061863)) (node (lf 15906463941) (lf 12617629710) (lf 15906463941) (lf 15906463941)) (lf 68727060930667) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 9371900847131911159852) (lf 128104984289447) (lf 128104984289447)) (node (lf 61028331806735) (lf 792723705108496420) (lf 61028331806735) (lf 61028331806735)) (lf 1957999)) (node (node (lf 110512261243017) (lf 864783498371137576) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040419471) (lf 1062965519663857672) (lf 16040419471) (lf 16040419471)) (node (lf 1777863) (lf 15973220462) (lf 1777863) (lf 1777863)) (lf 2072821)) (node (node (lf 3422724115) (lf 1144046257687216240) (lf 3422724115) (lf 3422724115)) (node (lf 7986470963) (lf 116011630624824) (lf 7986470963) (lf 7986470963)) (node (lf 193520556818512) (lf 882809993186279486) (lf 193520556818512) (lf 193520556818512)) (lf 3514795)) (node (node (lf 8191210140077751713934) (lf 9297933719155262193694) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13490495621) (lf 1071960074534895624) (lf 13490495621) (lf 13490495621)) (lf 16577781927) (lf 3408193))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 9371873836529263165504) (lf 15772000427) (lf 15772000427)) (node (lf 1513262256791076936) (lf 11141382182) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 17114718415)) (node (node (lf 1155085) (lf 1135001675037114412) (lf 1155085) (lf 1155085)) (node (lf 1369129474381414440) (lf 116008409301012) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6510288969) (lf 936852087592583204) (lf 6510288969) (lf 6510288969)) (lf 135256306680024)) (node (node (lf 14295408773) (lf 7822176175558769311768) (lf 14295408773) (lf 14295408773)) (node (lf 16980091053) (lf 1071972722542493758) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 15973449838) (lf 1990885) (lf 1990885)) (lf 3391763)) (node (node (lf 1351843) (lf 9298113863140357341214) (lf 1351843) (lf 1351843)) (node (lf 8486430125394151096454) (lf 1098966279404814348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 128108608430249) (lf 3457359))) (node (node (node (lf 4764803079) (lf 878307490654584856) (lf 4764803079) (lf 4764803079)) (node (lf 103915460059301) (lf 9298167929425630068808) (lf 103915460059301) (lf 103915460059301)) (node (lf 16174948553) (lf 1062946279820984368) (lf 16174948553) (lf 16174948553)) (lf 132507192107241)) (node (node (lf 10671480967) (lf 1080969474624847936) (lf 10671480967) (lf 10671480967)) (node (lf 11879686313) (lf 950363985986175012) (lf 11879686313) (lf 11879686313)) (node (lf 1558312547588390986) (lf 936852087726800934) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 2072701)) (node (node (lf 10330428896601853558792) (lf 8855301930079440338968) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325151) (lf 720654014831771656) (lf 17114325151) (lf 17114325151)) (lf 7852597349) (lf 3490079)) (node (node (lf 15369281669) (lf 7600923341861002149928) (lf 15369281669) (lf 15369281669)) (node (lf 8560226109437932765320) (lf 114358605185036) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7181262891) (lf 3490139))) (node (node (node (lf 9740205152082650513412) (lf 864777994168983582) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707709974640019669132) (lf 9298240000213807661152) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406084) (lf 114361827065936) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577880243)) (node (node (lf 10805682313) (lf 1144027568137027662) (lf 10805682313) (lf 10805682313)) (node (lf 16443138213) (lf 1098994318696153126) (lf 16443138213) (lf 16443138213)) (node (lf 16980386013) (lf 11811618864) (lf 16980386013) (lf 16980386013)) (lf 14093884496544365527102)) (node (node (lf 19059081228) (lf 9371954879332323426328) (lf 19059081228) (lf 19059081228)) (node (lf 869299194305052832) (lf 90169080578056) (lf 869299194305052832) (lf 869299194305052832)) (lf 16443547845) (lf 3326251)) (node (node (lf 57728185999399) (lf 9372080988917983051816) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027366541) (lf 792721505279934484) (lf 14027366541) (lf 14027366541)) (lf 13429788191944845590572) (lf 3178857)))) (node (node (node (node (lf 1335443) (lf 3195253) (lf 1335443) (lf 1335443)) (node (lf 128104447385737) (lf 9372026947921477763116) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929432590) (lf 1062939682751217700) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13503584176538450182222)) (node (node (lf 5033271307) (lf 1008898686447255592) (lf 5033271307) (lf 5033271307)) (node (lf 16040583311) (lf 116011094343692) (lf 16040583311) (lf 16040583311)) (node (lf 2023635) (lf 846768000416923684) (lf 2023635) (lf 2023635)) (lf 16980549845)) (node (node (lf 12013756563) (lf 6198817661073102192664) (lf 12013756563) (lf 12013756563)) (node (lf 3825541145) (lf 1728568) (lf 3825541145) (lf 3825541145)) (node (lf 1013431976714698912) (lf 936856487249707076) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227913)) (node (node (lf 12953329823) (lf 7822284265248361283614) (lf 12953329823) (lf 12953329823)) (node (lf 8412670170696942895236) (lf 846754804666581004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129454243881) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 9371900858127027437632) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948559) (lf 103365502828586) (lf 16174948559) (lf 16174948559)) (lf 62129856946257)) (node (node (lf 11610988683) (lf 900827140743299136) (lf 11610988683) (lf 11610988683)) (node (lf 1369155863667154984) (lf 1044951121959649300) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14564368585) (lf 12617809956) (lf 14564368585) (lf 14564368585)) (lf 16510681304)) (node (node (lf 204823) (lf 9371702677753190219800) (lf 204823) (lf 204823)) (node (lf 4362592287) (lf 14161576004) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 130855843250256) (lf 1990887) (lf 1990887)) (lf 3375385)) (node (node (lf 1351717) (lf 9371954882630858309662) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 846767998806310924) (lf 44535120437257) (lf 44535120437257)) (lf 15638241449) (lf 3375445))) (node (node (node (lf 10134560903) (lf 954870333587488792) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 9298113889528636407886) (lf 130303739125901) (lf 130303739125901)) (node (lf 679955) (lf 103366039699506) (lf 679955) (lf 679955)) (lf 132507057856689)) (node (node (lf 13892837519) (lf 1144019869408149568) (lf 13892837519) (lf 13892837519)) (node (lf 16174686381) (lf 1071972720797663268) (lf 16174686381) (lf 16174686381)) (node (lf 1810587) (lf 127554489745446) (lf 1810587) (lf 1810587)) (lf 1711436586065756268)) (node (node (lf 10330573028832560971784) (lf 8265042148516679974936) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047669808) (lf 747685508200841224) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7315693637) (lf 3227941)) (node (node (lf 11342766215) (lf 9298023796645367906344) (lf 11342766215) (lf 11342766215)) (node (lf 1663051) (lf 103364831592462) (lf 1663051) (lf 1663051)) (lf 15906726059) (lf 3408225))) (node (node (node (lf 10268778631) (lf 900827138461597726) (lf 10268778631) (lf 10268778631)) (node (lf 16040468651) (lf 116009617580070) (lf 16040468651) (lf 16040468651)) (node (lf 9003002017000365523092) (lf 1540256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727329300565)) (node (node (lf 14027071629) (lf 1080980471888609364) (lf 14027071629) (lf 14027071629)) (node (lf 16443023509) (lf 855780691794182192) (lf 16443023509) (lf 16443023509)) (node (lf 794719) (lf 1071960077219250224) (lf 794719) (lf 794719)) (lf 1148555360443547838)) (node (node (lf 1302559) (lf 6346436652957855711262) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 846770197561163784) (lf 565315) (lf 565315)) (lf 7449944167) (lf 3244337)) (node (node (lf 57727649128485) (lf 8265006130714777223212) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906414733) (lf 855771900063236116) (lf 15906414733) (lf 15906414733)) (lf 16980484331) (lf 3309929))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728186064937) (lf 8855337969871575646252) (lf 57728186064937) (lf 57728186064937)) (node (lf 1062970472298791052) (lf 846770198366470164) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 16980517101)) (node (node (lf 10268778629) (lf 1080971123556745246) (lf 10268778629) (lf 10268778629)) (node (lf 16040583345) (lf 950350789967396872) (lf 16040583345) (lf 16040583345)) (node (lf 680007) (lf 13154648132) (lf 680007) (lf 680007)) (lf 16980549875)) (node (node (lf 14027202721) (lf 1080987063388209187) (lf 14027202721) (lf 14027202721)) (node (lf 134153036398740) (lf 950367285460631602) (lf 134153036398740) (lf 134153036398740)) (node (lf 1827023) (lf 127555160834096) (lf 1827023) (lf 1827023)) (lf 3187075)) (node (node (lf 88521357615247) (lf 8855193846986918133790) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 103363220275208) (lf 1613893) (lf 1613893)) (lf 108203214782563847118569510) (lf 3277113))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 1044931881915957384) (lf 8855337980866691924032) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8781650092566125265038) (lf 801732003874881574) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16175194343)) (node (node (lf 11476770955) (lf 878307491996762156) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176731336846) (lf 116011094360078) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1630359) (lf 846773497975144484) (lf 1630359) (lf 1630359)) (lf 1040503)) (node (node (lf 10182981044251920580612) (lf 7822131139562495524888) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 172631513350194) (lf 129756533588076) (lf 172631513350194) (lf 172631513350194)) (node (lf 876647) (lf 1071971073140834384) (lf 876647) (lf 876647)) (lf 3244301)) (node (node (lf 123708011454617) (lf 7822320294045380313118) (lf 123708011454617) (lf 123708011454617)) (node (lf 5302181895) (lf 765699906978791436) (lf 5302181895) (lf 5302181895)) (lf 13282128667113555558440) (lf 3293509))) (node (node (node (lf 11074183301) (lf 878288798956634136) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 9372026958916594040896) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206729) (lf 11409817642) (lf 15101206729) (lf 15101206729)) (lf 62129722695761)) (node (node (lf 1171471) (lf 954868685058244672) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 116010423418930) (lf 16174686381) (lf 16174686381)) (node (lf 15101272217) (lf 846773498109362214) (lf 15101272217) (lf 15101272217)) (lf 1040507)) (node (node (lf 10268893319) (lf 8855211858086892765208) (lf 10268893319) (lf 10268893319)) (node (lf 516127) (lf 15839420524) (lf 516127) (lf 516127)) (lf 1925283) (lf 3391773)) (node (node (lf 10773348921001831055364) (lf 7379472340983537303592) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135754527527676485877768) (lf 882808890453426188) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638012073) (lf 3408215))) (node (node (node (lf 13356032135) (lf 1135014318682636312) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 9372081009808703979598) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 12617777208) (lf 1744981) (lf 1744981)) (lf 1085498367919390896)) (node (node (lf 11879440525) (lf 1135017070347386952) (lf 11879440525) (lf 11879440525)) (node (lf 417811) (lf 116011094556710) (lf 417811) (lf 417811)) (node (lf 1728667) (lf 1044938479052324906) (lf 1728667) (lf 1728667)) (lf 1139548161054572732)) (node (node (lf 972861642219094152) (lf 9371873814539030609944) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926222979120) (lf 103364831543304) (lf 175926222979120) (lf 175926222979120)) (lf 15906709733) (lf 3227943)) (node (node (lf 31338833174565) (lf 8855392010868080934952) (lf 31338833174565) (lf 31338833174565)) (node (lf 1925323) (lf 882808890587643918) (lf 1925323) (lf 1925323)) (lf 15772246187) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 8265096202707324796972) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028331806795) (lf 104463537258516) (lf 61028331806795) (lf 61028331806795)) (lf 15906676909)) (node (node (lf 11342651529) (lf 1144021518340046878) (lf 11342651529) (lf 11342651529)) (node (lf 16040419495) (lf 950363984107126792) (lf 16040419495) (lf 16040419495)) (node (lf 103367511432038938879508502) (lf 1099005863165591656) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16443662549)) (node (node (lf 936845490254889100) (lf 1135030264486920288) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 4228325415) (lf 14161428530) (lf 4228325415) (lf 4228325415)) (node (lf 1585320401457315920) (lf 127555966140472) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3285391)) (node (node (lf 8191210140627843104918) (lf 7822194193255813709854) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940565910645915652) (lf 882808890184990728) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15638257831) (lf 3506491))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 7181017131) (lf 8265069192104676802624) (lf 7181017131) (lf 7181017131)) (node (lf 62127843434569) (lf 1044926383753330726) (lf 62127843434569) (lf 62127843434569)) (lf 17114718443)) (node (node (lf 11476885643) (lf 1008913530458210348) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672361) (lf 950349691261059092) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510288981) (lf 1044925280483213348) (lf 6510288981) (lf 6510288981)) (lf 2023655)) (node (node (lf 10268876933) (lf 9371657641756916432920) (lf 10268876933) (lf 10268876933)) (node (lf 12953559213) (lf 1728700) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 15570796648) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244303)) (node (node (lf 319523) (lf 9371873817837565493278) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 103364831576076) (lf 13490512007) (lf 13490512007)) (lf 132506789404841) (lf 3539273))) (node (node (node (lf 1105927) (lf 864774695634100248) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 9298113886230101524552) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843409) (lf 882802294725836848) (lf 1843409) (lf 1843409)) (lf 13577312605488510992464)) (node (node (lf 10671480971) (lf 1008911880586788928) (lf 10671480971) (lf 10671480971)) (node (lf 1581233) (lf 950357388916310052) (lf 1581233) (lf 1581233)) (node (lf 680011) (lf 1044926379994841126) (lf 680011) (lf 680011)) (lf 17114816755)) (node (node (lf 1253401) (lf 7600923333064909127704) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 720652915320127496) (lf 12953575583) (lf 12953575583)) (lf 8929278100447367282850) (lf 3359007)) (node (node (lf 15369314469) (lf 9297933724652820332584) (lf 15369314469) (lf 15369314469)) (node (lf 128107132035209) (lf 1071960074803331084) (lf 128107132035209) (lf 128107132035209)) (lf 7315742795) (lf 3359067))) (node (node (node (lf 40134926082057) (lf 878294296917508126) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709976289488486564) (lf 9298239993616737894484) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544308436063486623812) (lf 134151156957240) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7852679219)) (node (node (lf 11879587983) (lf 1008919579315667022) (lf 11879587983) (lf 11879587983)) (node (lf 12685041813) (lf 1044951123167608870) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956932425629850) (lf 103365904629808) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089087)) (node (node (lf 10671579275) (lf 9371900836136794882072) (lf 10671579275) (lf 10671579275)) (node (lf 106115557105825) (lf 10738532360) (lf 106115557105825) (lf 106115557105825)) (lf 16443613413) (lf 3195179)) (node (node (lf 26940786663433) (lf 9298167911833444024360) (lf 26940786663433) (lf 26940786663433)) (node (lf 13624713357) (lf 104463134605326) (lf 13624713357) (lf 13624713357)) (lf 68727060930661) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 8855446056262632734764) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556295) (lf 90170691354660) (lf 61028197556295) (lf 61028197556295)) (lf 62129856897103)) (node (node (lf 7379454317793297612932) (lf 878307491728326696) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819161231) (lf 1071972718918615048) (lf 12819161231) (lf 12819161231)) (node (lf 2023641) (lf 16375873652) (lf 2023641) (lf 2023641)) (lf 16443547861)) (node (node (lf 10109185075051545919507) (lf 1144046259834699888) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 11437512784544570589206) (lf 127557509644344) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1013431976714764496) (lf 936853188714823742) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3547567)) (node (node (lf 10805829785) (lf 9371720695450234617886) (lf 10805829785) (lf 10805829785)) (node (lf 117111478853765) (lf 12617580552) (lf 117111478853765) (lf 117111478853765)) (lf 15503777959) (lf 3440961))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 15771984011) (lf 8265096213702441074752) (lf 15771984011) (lf 15771984011)) (node (lf 1513271052884099144) (lf 792727003643379754) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 9372026984762366017742)) (node (node (lf 1206988890263601156) (lf 1135014320024813612) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11216124835161333661736) (lf 116011094409236) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510288921) (lf 1044938478649671716) (lf 6510288921) (lf 6510288921)) (lf 16510779624)) (node (node (lf 954846693886673028) (lf 8264898033328603856920) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138551351550124) (lf 14161526846) (lf 138551351550124) (lf 138551351550124)) (node (lf 1876163) (lf 16376103028) (lf 1876163) (lf 1876163)) (lf 3227925)) (node (node (lf 1368227) (lf 9371900839435329765406) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 10738565132) (lf 1646665) (lf 1646665)) (lf 16175145189) (lf 3490127))) (node (node (node (lf 2617368583) (lf 900827138058944536) (lf 2617368583) (lf 2617368583)) (node (lf 95119232770189) (lf 9371954905720602493000) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 1098975076840013872) (lf 16175079633) (lf 16175079633)) (lf 132507192107217)) (node (node (lf 1171591) (lf 1080971125838446656) (lf 1171591) (lf 1171591)) (node (lf 132503030833321) (lf 950367284521107492) (lf 132503030833321) (lf 132503030833321)) (node (lf 1810643) (lf 1044938478783889446) (lf 1810643) (lf 1810643)) (lf 68727732084845)) (node (node (lf 10330573011789929414664) (lf 9298023787849274884120) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 139650863194270) (lf 846754804398145544) (lf 139650863194270) (lf 139650863194270)) (lf 7047258181) (lf 3522847)) (node (node (lf 8412490009117514285188) (lf 7822284270745919422504) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262138234951729288) (lf 127552744914956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040960235) (lf 3539291))) (node (node (node (lf 79791760605869319544422404) (lf 864780749256523806) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707709976289488437388) (lf 9372026976508780085344) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117540287063797563540) (lf 127555966599272) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9224480056519836713138)) (node (node (lf 11879424137) (lf 1008922875703066708) (lf 11879424137) (lf 11879424137)) (node (lf 12684927125) (lf 14161330214) (lf 12684927125) (lf 12684927125)) (node (lf 1810645) (lf 936852088397889584) (lf 1810645) (lf 1810645)) (lf 14093884494345342271550)) (node (node (lf 2326548) (lf 9298239960631389061144) (lf 2326548) (lf 2326548)) (node (lf 106115624206496) (lf 6494001586253917896712) (lf 106115624206496) (lf 106115624206496)) (lf 16443547813) (lf 3391789)) (node (node (lf 57727112241161) (lf 7379562415175108132908) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906513037) (lf 801728704534691860) (lf 15906513037) (lf 15906513037)) (lf 139104396091627) (lf 3211625)))) (node (node (node (node (lf 1597587) (lf 3228021) (lf 1597587) (lf 1597587)) (node (lf 128104984289417) (lf 9372080991117006307372) (lf 128104984289417) (lf 128104984289417)) (node (lf 131405666967695) (lf 1071946882005975076) (lf 131405666967695) (lf 131405666967695)) (lf 140203907735787)) (node (node (lf 2885804043) (lf 1008913530189774888) (lf 2885804043) (lf 2885804043)) (node (lf 855780697633505422) (lf 950340894765252622) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1728663) (lf 8560036937906308562980) (lf 1728663) (lf 1728663)) (lf 16443547861)) (node (node (lf 1220629) (lf 6346391613663047041048) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 104466221785150) (lf 35737953443865) (lf 35737953443865)) (node (lf 1013431976446263456) (lf 1044942878306795588) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293449)) (node (node (lf 15100813471) (lf 8265006123018195828766) (lf 15100813471) (lf 15100813471)) (node (lf 1630279) (lf 720657313635139596) (lf 1630279) (lf 1630279)) (lf 62129453998121) (lf 3178821))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 8855446067257749012544) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712335) (lf 882798996190953514) (lf 1712335) (lf 1712335)) (lf 62129856946225)) (node (node (lf 11610988677) (lf 927847081589604387) (lf 11610988677) (lf 11610988677)) (node (lf 11216124835161333661736) (lf 1062965520469164052) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1777877) (lf 104464611000356) (lf 1777877) (lf 1777877)) (lf 16376463576)) (node (node (lf 253975) (lf 7084324427007554584600) (lf 253975) (lf 253975)) (node (lf 8523358271) (lf 1071984268823871592) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 130857453863016) (lf 1892547) (lf 1892547)) (lf 3408153)) (node (node (lf 55528357437477) (lf 9298239963929923944478) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259970569) (lf 91268860657676) (lf 57729259970569) (lf 57729259970569)) (lf 128108474212521) (lf 3391829))) (node (node (node (lf 11208302727) (lf 1008895936929988632) (lf 11208302727) (lf 11208302727)) (node (lf 97318390243469) (lf 9371900865823608832078) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 936846589766008882) (lf 1745107) (lf 1745107)) (lf 132507057660081)) (node (node (lf 1695887) (lf 1144021520621748288) (lf 1695887) (lf 1695887)) (node (lf 12953460905) (lf 1098994318561935396) (lf 12953460905) (lf 12953460905)) (node (lf 2056415) (lf 846773498377797674) (lf 2056415) (lf 2056415)) (lf 139105067245805)) (node (node (lf 88520954929289) (lf 9298059816646293913624) (lf 88520954929289) (lf 88520954929289)) (node (lf 1441187619047669808) (lf 765699906710355976) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7315693605) (lf 3309861)) (node (node (lf 15503532199) (lf 9371810772940340330536) (lf 15503532199) (lf 15503532199)) (node (lf 7181295691) (lf 846766899428884494) (lf 7181295691) (lf 7181295691)) (lf 16846282987) (lf 3440993))) (node (node (node (lf 11342520455) (lf 927848736225869854) (lf 11342520455) (lf 11342520455)) (node (lf 12819243175) (lf 950337595827666952) (lf 12819243175) (lf 12819243175)) (node (lf 729171) (lf 1062953976402378814) (lf 729171) (lf 729171)) (lf 1675407238955417700)) (node (node (lf 14027202701) (lf 1135023665269669972) (lf 14027202701) (lf 14027202701)) (node (lf 103366039732372) (lf 14161412144) (lf 103366039732372) (lf 103366039732372)) (node (lf 778319) (lf 12617908272) (lf 778319) (lf 778319)) (lf 1148555359906676926)) (node (node (lf 1288081172555022350) (lf 7084306415907579953182) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 614467) (lf 792708304966385672) (lf 614467) (lf 614467)) (lf 7047274535) (lf 3309873)) (node (node (lf 31338833158153) (lf 8855301941074556616748) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906611341) (lf 1044923084413141012) (lf 15906611341) (lf 15906611341)) (lf 15906726061) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p26648 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x381e31786310a9d128e71684b308b619e4251812308e5128e25189cf0f861f944198e5a894737cc4e88e071396131435685090946224444986c909ea1ba437d85d70d22162435e4e07896e13f428987dd106220bc7038e5b8cf2394272cc68b0d32153a72bc62b0df5395636086d89beb38b46f989d11c9e19e40d489cb095e37fc08f812312621a543458699139e1b146fa4e53824637fe22d8dfe9ca31b1436c4e4f894631f2726c61f0c4a153a725c4fd1a861f6c41c874f1a81392626681649c1314047044e4790721f6a704c5130fb620e43a788371c1138862808e209be738b46f989311c8b19e4700c45b1c01382e2828e269bf305bc067818c9be71b1c28086790d2a1a6c4e789c91c1627146fc8df31395382e34d89c908b61a544e78699099a1b1c251867911220cfc7058dcf1c2225f441688330906051441c87e50f161f0c193847305ca047c0b382ff007a075a706c4b308b63832721cd431c830d8471fc7e30fca1e6271ec4c90b821af271dc7db1c7320e441b4e378b8219aa71ac6c31a861f6c41c88371c5d37e62828df89c671b0c718c5010d4e0d0c3794e2f8a021a9c1a686f28947128c716c69b139138ae25b85129c530e444e34e27897e13c428d4e258de6388e41b88390f260d82710cdcf1c2220bc24188310fba144a70fc6a70686384270ec5051c093866418882e9c27140c19e8180894719e470984a31c32272c6fcce1d098a116c6fc84730962356c4e34e1d898a048c49881a71c3713cc28d4e198cf21a544e78e178d8a385636c8e038f6e350a6fec11f024624c459cc4cd1bf9128e22d86790a0a272c25784a31bfd1f0641387c08947142c4be84a30926384c70189d1023e048c498816506d60d2c59c4e13938a380c4e883431c25382e1a28e0a9acf116c6b34e138cf21a9c7088e069acf12bc2398d671a85384628086c31b9e1bcc707c82f106220ea706c47302b21efe3df88310e7d382e33c8e070a021b0c6e7882f10621d4441d8e09830212343794e039c06381e34a89ce9c0b13146f14e0388b619e436a86c5066e0bec34586991bea24c4700c4b3024637fe2398df98f82209c3a481769beb1ab44488893099a1af46f78df9139637d44be8dfd833237ee0a281649bf314240d3851f0a36058c1e784db0b9237de2c486fa9beb140c6f9c4af1be31b6428987b78f6e20ba6f7c6ad0a1216b42a786d10c3e1bea6f6c45f0d2e177c2a746918d0e1a442a74deb8fca1d526efcdeb1bbe25f26f5c4cd0a1605140b2811f026627246f189cb1bd3350c6f3cd6102ed379641887469bc713d428d4ddf938a376418d89311bb6377c6f0c11f1b99377e26681651bbb12a435c4ddb8d2a0cda6ecc3411baf35241b08dd58e9e374e41c87929ba3142435686fc9b9f1b0c36c4dcd9a92372e0bb8dc98e9e371e41c87449af314146bc4dc58d5a370e34d81c5897e1ae201bc03703891d8e27b839108ed165e03a876310521c622cac5970b2a12aa389c1b70b2e1c4a6e0c2350a9d36fe1ac83369b7b1774053825d0471202615a88090eb51dbe2e98dba8387015c0d6876f03b6148429381c31b6e36ea3b7c1ad0ec61d94414882b0eb21dbc0e185231b77027c1184db98992171c35d438f86fa0e3a6dbcd810eb11e9e3ec87a69b6b1d9c3ac425384a608e26d9c3af004136c61be846d0719208e32a85c88e27019c0f046bf8e26208a35bc6b7092e1afa3fcc8250ff136be2eb86128e4b20ac3924dad89f61b9a6d5c7710e1a35da382c705000d36a63b188291b4f1de415a47098e12001a6d2c5730c25368e2be8da18c86168a40fc81f104a20126cfcd8b057936761be856108da0e3a393c737104a1c9a6cdc4bd08f11d0e1fc83ed09dd1c5e0ad87170e851bb627484068dcb1b9426d86ec9b3316242e4468386fa0e3c3418d978f4a208640788209b2b20244014d938cde1c3e3d2870f10421a02383c5d103621c1a6c8c76d10521e7a6c7c725101320ac3bd4707813617cc40087070eda08c23f8c71310111d9e41487628e1b1c343b345db8a5e1c4c3f845d98bb2176c2774d8d856e362e3b188290ef136263b28d8790561dba391cd810e4536161c0804b0af20e726c1c4bf08f53606414876c8817013c0f04405881613642024d7f87d2101a394c7d90e511e8e41287a29afb06d4025857903ad1d7640285e7904a1d72019c55f00660722058c5e7016208e23f6c70d0fda14ba6bdc5f30eda20a44004d7989e212ec28c4d778362015c0ed4d7590721d3a6b9c48f0ea6209c3e44d7180a615fc0ed47ad902e1eb26b7c505098a146a21dc50508760f942114d5d8a0e35726b6c5df0c6d17866a6819507b705bc01043d587b612541ea45df8bc2177c2774d6b8996059a6b4c4cb02d1359e3ee85ab90621efa2d4c5ab0a4216a26b2c16f0165358e0ba85111ac31d1c3dbc8310fb91c5638a87b69abf141c1d583e50872108a6aec3ab084d356e282844709e6145a6acc3e508012dde5bb8b7f03ea2e0a6abc74f10721cf26aac4cd02d1354e379816b8eaa1f94420416382d612640b14d51815e08e26a7c57d0ba6186a6a6c14902da06526a5c5fd0c1a153a6a4c5031a8f0d046a04d458c8218f46954d4389fa12bc2894d41827e06025ddc4b70a1d02a605280a909dd2dce0d681c496a72dcc017802916a52dce5dd802516e5) (q (ReplayFast.packedGroup 6 0x3cac4ff8f31097e13244fd89f7024601bc219859f17761f7c41387ab0e823a7a798cf0b1e62280c3568f338d2a1ae2798c93f1e5f13f47928e2a9e573cac5018f2d8d9214243568e569e571b1c49f84b709fa0d2418e86a7027a3b4c39e87411072209c41b87df0df22eec30a82d31de53c2e7858f298d5a3c9e34a8f15899a1ae2785ca031e1627f4702c505034a3812785cf151e1627fa792c7db1e3f20e441b8f1d8d8e14041a48f1c9e173c8c4c681450d8e13340cb8f0b1e3e27dc04881689e471b1c790c34b1c13382424284831aa53c7e280850f0fb620e441b8f1d8d4e1bca78dc5c11e331a5435b4f178c0e1b9278ac4cd114a229c34a8ed90d721adc35584fb0bed3c4e0cb81450a160b4c06d8111031a01f4043816d07b539f628583ab088239f223cc4c108f13c461aa86fe9e1f0304010447188b611c2786c50b09ea131c0cd851a9e1705140cb850b0672036c0c94e0d824638321afc34106bd3c2627a844d8a0a11321afce7f06bd3c1e0bb8f059bca1e52781c3a1078d3c0608f8eff897e38a277ec34113890d9618c82b306c93bee0da83009df31af42c684aa9def1ab435c4d418a063b9c6a08a030672374277ac433086227dc6af89f89dc30c0477083029de710ac30386669de302440884711800e1f643884eef86320d924e2c503138911e634e84789ddb159c2a74eeb812211540884ee99cfe1f6a773c503069a3502772c45b023e11ca771c8310e8e05e2770c04703ad3b7e08f87c3816a05d23d9c7e50f85057641c87b282ab057424281549dbb142476e4e2988be38a273bc45f1ced1d8e22f87629dbb18ac37f4815902e20526eec4991bb93b6e27d86070dc53b6635785ad0d693b5e09e8e969dab13ec3714ed382b2056c08f812300de27ec4fb8d9b88be13e434e8d9a9c531a4c7144ea589663a9223cc45f09f211e2767c1450a16065c0c6816902ca033c7674b779992082c5bb4ed189f61ba2767c1291d6d3b363f187e50f320d9a765c45f08f13b2619e813b1d8f0d846ea8e129d8b38643ca4e258d8e0d2c6a9c5011aa51a7e2808e248d1f1a3c34f854e9d8704d409680209d8313e43754ebf89d6102275ec12f00413a8627e86c31d41354e6a981809d4f14247534ebb9baa0d926e9cdd306c53ae60488d689d6f021c03e80209d6b0b8c1bc4eb390621e323c0c8390f013ac63178eac9d5f0e843e2c8390f8a123a756c6b10d66153a3cdc79d0f353aae41f87b5902e1ed2754c60708a2101a753c6c90df93a9609181589d1b140c1a68e8c9d470cc41bc4ea18de638ec2894e6586760d8223cc13308f1143e25a84330a1d38b606e8d5e93a3163c2e449cb8d961b9a4bec445084d24c63618e2e894713cc226c44d0a2d11d673289d10a02128c23a8931139606844be834d1a821d543f288410d8e38ba2fbc5b70bee153a4e4c13d02ad24c671689311cca27442808ea112fa38ac7168931027639944e8850113913a7e1e3848b02ad128e25189cb1c4f14142628e1a894738b449884a312fa04ec73289d11bfb140471589c98fb620e43a7834d0301128e23a84a30a163a844e584c51c4e1ae44e48dfd02ee1d1c418883b1d3d3a8623a8e2d126239944e885011c561f6c41c88371d3e1f74418874709461ae425f89c91bfa05da74fce6513a2140435086c706921bca2fbc5f70d9a1b8a6e3c1771b8e20da746c6c31d1a3502716c475034639944e885011c5a25f425184cd0d720d346a0874f10721d142548e9d82ca3a3e08f81769c5b11d473289d103320d241a78c829c5313e423c4ddf81be357a4e7c839106e38c24e6c7930f3220e43f2874f0fc638b40c049c59c5604ec3f381810eaf1e743ab4475938a11d4498831b1d3911d623a89cb1bbe271473289d103363a3c4be4475938a39944e884751262271e18d8e8688eb271425186b71cca2744280834308ea273c3618e31106e20e43ed8e730a26273425a89c688eb128c26686b9093a271473289d10a023a7c4be8d490e9e20e43ed8d430a26272425a84f91c5211d274fc1971bbd3a7673289d11d0e27126efcddf066e31f26efc9c518e2377c18d89309bbf377c63e4e9b89da1b9a74cc8270f053a5e25b8e2b02b23a563ef8e93904e1d02748c6af0d56153a747c6c71a923a360b58e2e9d1720c441786da9d131b0c7114e878d8e388e1a18e231c61374e6e9883686bf1e4c1af4e6b8a0239aa742c50906a6063c27686fc938f17044e34e479c8e1d3a72ec4b709fa39740c04e838da21b3c2a74e8188c61b3c33b4d8388be360a73fc8390e9e352273ec0dd084539ee22f84f708f139e622f84789cef0e4423a4e75887e0f942014e7389fa1e4c3ed882d06c6145432586da9ce3159c3094e6f88be11d2736c7e50fc5399625186ad1cca1ae2735c4b71c82144a734c56b0a9d399e09e81589ccb133425f84c51262272472a89ca9cc705dc730cde50e7d397e09d8dcb030139766ab81589cab350c3ee88310e8e37d2727c13b1c2537d609181769be714241aa862b0e0137be0a583af0955224e2db8dee91231d3c41c879306c5208e2c485671045128e449897d0a0637cc4e888910d92273c25189311bea27147278679034a272c72a882f10621d443ee8e131c5b12142894893894624c40cb8e4e912337cc4e886ad0a121bec6f989d11122224c31786311cb1) (ReplayFast.packedGroup 6 0x1be628086f8883b13fc20e441b89fe106a0e3c1ad038d07060d681c08f971f943e547358fca1cd23a5c7e50e95001e41280068e6f209439b471d904a1c723c2c8250f091f3e41587ce8e1320ac38447d9905620723d0c82b0f411d6e415875a8faf20ac4014587902e161a3d8c8270f611f1e41887c6822f20c408b477790621dda3e4c8390f911e2e41c878a8f231e4440847d58f221ffa3ddc7910f751ea63c887a88e631f64398471f8fb21c7a3c3c80f0f0d1ce640787388a5f20a4297470590521c123e9c82910151cae414872a8b0f1fcc2c3452f8fd214ba3e8c7ef0a5d1f3e3f5852e89ab1f5c26a47cd8fa613523e5c7d509a91f263e784d48f8f1f4426a448f8f96123a3d8c7c9091d1cd63e6848e8e171f1c24743e38f620f8a08bc735022d001e38580068a1f13f42874e2b827e060628181809c5312dc288c4fd0a21386e25e84f71ced37e60a2818e8def140437b4a118a1228426cec0351b391dbe0d8876e873b0e041ce467788c619da6a8c1b91aa1075e0da81d683c306dc0f0451d8a0a147228dc5050a35146628285188a2f141428b447d88be11f223bc45f08ed11ee22f847a8847141c211451f8a0a147a1dac383076908e60dc8238884b141c21244218a0e1082213c507084d10a628384288e07142438146fb8a121bea37fc5090dfd0bae0dd82ea8327142c0c9418d8a1606320c7c50b031d064628581908dfb142437e47018a121c02223c4c3088d37463648dd09bef1ac47404dbd837236f2058c1b9016135362858d4c9a8f351c4ff4df1807e025a6f1c59b0d6d376e35c86b71db21aac2fb41958a1606526adc3ab08820f626a3c4311dea037c4fc4bbb827a12dc27e815b1d2a2eea50ec3e5080d1ad626485c10d6928463598df6941b12fc34d81331cf5282e75987508a27142c6fc44478a0a13cc223851882ab055428989cf8992356a289c9fb08ea27f4289893f02461d3e27e831d1dad144e4fd815513fa12bc27e85130fb620e43a789cf023e281c0cb898d012235ac09c8347030120be3ee8831105e3942503c09102c5273e6f489fc8b9f13f46f3851282ab27ec23a89f70b9e1334262893f13fa048c03784fd02a9173e4fd85cf0f5713cc282844f0a2d1d1e3d988328e83141470d44a38a0a128a0aace2b0fbe209c3a0831d02a9173e4fe89f709620a8450084750b9e27fc2cf878d08661f743ef8831104e1d1c41787ab066e1b140bb86d9023e11b433c83c307420c1c4fc8d7d087e3472451c3a102ee11b41e1476d8ada17222e7c9fd09fa27dc258845b0542280445186390a261f6c3ee883910621e2c3e78747105e0cdc36284d502ee1b6436d8179023e19e433e85cf013a17cc400830310520b943b682310655264e27e8df091671ab4458c6b90d7a1a2c44947e38cf21ae206ac4fd1c55033e06780d500411e3627e8512892720c441786d8854311d439e878d0542124c25f84c50992273a1afc50302760602150c78d06be1b24150873d08ea374419c87e3095a12fc264831909fa22c4159835d1c7e144a458c94714223cd450347e38d92374419c84fd063222c41ae87950f3220c43f287470fc605dc08f8e291c56350c4a148b186321b246e883390566251c1aa89930276397408f81231c5228423cec42d1e051e36266849386be1b246e885090d5a1bec143873d08ea1e3424982b319fd124e150835f116222cc36485090d5a1bec31786310d221ae21afc73d08ea0d7c24984ad097e1314264879d139d124e23a873d06321cf41af84750542124c7438a1d14360acc505833b06b9282e6f1879310721d3c6a4819f132d124e18c84fd0f0628744a582b31d9a38aa1afc73d08ea0c6439e82a1092611d45058a1d14360acc786835f132d282e743873c8927133439e84750632124a3aac6cd0d96153a249c73d054211d43c18a1d05660d9c3ca879910621f943a387e302ee350c08f875485431cf423a82a10926125c25684cd097e131426489cf0f3a1b2472b4a05904e1eaa4e7ca05141e2514037831f1e611e763ce831f139e252a3cec7831e6d0a8679682a08f1b376c35c42a19e360a823aace2914290a8639e847505420c643c687550e7a11d4784879c917320c408f874702ed1e7619f8319140a25140378f31141e38a408f81550e82209c3cb83608f1b1e0c505894b1e6e01bc714811f1e551e0e19f879c85431cf423a831908ea1cf445c82a10eab3c2450d42a188ea1cf445c8a0d1e120cfc28089910542351c1558eba8543264419f86c70a020d5c3538d47027e1d443a987551062209c3f2878d0f06210419483170df208ac0ec86150541283639e847511723c3445688af1d3d22e618c833b09fa22e43ce8a0b132e12d41698a0d1de63ce2506c4b509fa18b4506842d1e733ba428848b99e7212d44e788bb11723a7a79cca0b0f3b1b1c4e784830d3d1d363ce874c9e6f252c5058a151e6b01bc798c1231e57398c0aa4f138d923c2a788c6c91e2120de41c8501106e1bca6f1c5051bc53c46284862b1e213c2e2848e569d3f114478949cf89fa1b1c28989cf0fb51cf674f89fd098a356c7958e9f13fa141426284f50e7a1b2435686fb0d2a1b8c35a85671b311cf623a89f71e161cf45014ed39d26055239ec93f09720c7409e8ed31e3e1cf2795ce9f13fa13147844e9f9e1624fc23a84fd096e))) (q (q (ReplayFast.packedGroup 6 0x5fe1d884cd1aea27ec2578155011e05a40b18139023e05fc405843f13f105fe1d8808f1aea05fa7a2c50b094a126c7a24df193f60f5c4fb89fd095e27fc21985110fba22e41d88155011e37c27a2c703031213ba7a1c6a71cad37c61d889fb13fa12bc0cb898d13fe0f5c4fb84330a221f6c6ba8d47027237c27a0c5bd0a9d351e266816694071ab46a3834d14053cfe25481689e7b05140b443d793fa27ec1eb8154839b073401043d78762025425785c70f1a1f742d583d7023e11cc2388679070e1cf279dc3b1028a263479cc3471c550f5e1eb8d6a9e6f18c431786909e6b12942144f3186960d7a378c501027a1a9c39a88410de13aae20d8eab0de13c6e33c8e358b861ada310ce3514050f1650283c487af132425384a907ae188435d4f0d8d2639ba784c4e90811394e35687e31ca53b9633c8ee49deb129435e4ef387ce153a76ccd751dcd123e24787ad078d3b5e2f987d70fed3aee1c384049d2f0eac2114e818eaa1b9a6a3c6a10d5a3a8450146218cf2188249fc3e908051f3e3e787f68d1f15bc3094621870e11ba1e1c4f50c410ec61d884f3078610ac310c4c50a2d123606f84248793037c08843b18792351c17089fd078610ac49f8e8113ee10b44fc83e51d2e3aec03583b11402181c27d840701c63a1a1d8c3e5096e2294453848d0f1a047c09187db13f635d476b8423084a12541d886210d1e39ea76bc0c701ba2634766c13b0fc93aee25b8111018e03744c6813b1aad3a5e1e189fd1d0227dc21689f907ca351c21581ab01ba3a1e31684249d030f246a389fd078610ac49f80930b8a0f541c3839113f612dc6a187dd0b5639de09184709aaf1e343ed8d750fc9351e4fe8d470785123625b848d018e03744c6813b02ae355c3f24d5b8126356a246c4250c2a18a450186c30f1a1f6c3ef8e391d261bc424681569c7738ec3c64d5b8992171c6ad4d6388e220662d587dd0f191c5620d864f0e2a20621e1c3c3089e358a72fc1490041395e36186f29ac727f472b8d629cbb036c0844d639ac624fa4bec3551ba105fe4be817f018e0b2c084473d8992171c39e83d69caf24fc091882b13f538fe03583c49be30d1c0c04de38f6220f437c4bbb8b361aea1e1c3c31915202e40587e5016a031c085451f898a147a5cdc7110fa127363bf82b49063178c11c448b8d921bea1e1c9cd09160f0c418893f096e38a43ef8e9310562eea4e6c831097e27341e1893f096e38a43ef8e9317362eee6f18156973724fc4188e290fbe281425b83c3097e0f2408f8bbb09b21a6c23d83871be227dc1e2839f07422e6c4fc80eb084537c604985c707b21cf625286ba87871cf41e1848a9a83350477386c91405378e09e893e878720c439e893f096e38a43ef8a05097e13dc225843f13ee27e41d0869b1cde0e1c6f183c29bdf1aec1c3859b078520ae27b8bba8e7b20c403583c9127e20ac4fb84b9106212fc4e6806b079220c428681ab09ee2eec4be873c90570e444154bbb897e047c4e4c69b1cf120c65dd8831127e27ec09184b3089e27244fe4bbb977620c449f89fb024612cc4e4ce290fbe3a4c4e44831927e27ec418844f13fa37b60918d639bce38a2418c831177727f426284f30a2d20c649f89fb024612cc418897d816a202a418c93f024612cc71487dd0b5611c41e4806b070e20ac4fb83bf080a17ac418473d81b61cf2418c93f1c521f8440a850d03560f2406d810d05560b8432989fe9057171c1ea473d8596043221dc4bf10550f261e48155097e10ec4fe84f10a3510ee49f847512fa27dc037843b08561cf221dc15509ee358c1e481551af227f44be89f7087610b44fc83e508ea24fc037839b16de025c02d80610845209e08f8e7a88770f240aa8d7913fa11d449f897d13ee01bc39e43c9927e25f44fb847500de10ec21583c908ae27f439ec31d17750f2621d893f12fa27dc25c847500de05544ff859f07920e1c6dd43c988560f2450287df0a22122e22789fc887724fc4be89f702aa12fc39e8a010876122c41589fd035610b44fc80dd07ca109430a862914061b0c06a87db1c72209a245c43b127e25f44fb84b908ea01bc0aa84bf091603ac080882b13fa38a43ef8a051062166c1e383c9073e0e841c389f91ac61364211483193ee12e4037866b106236ee27b8d63897e1a6c737483193ee0e1c1e2839f07420fb421189f8891701bc5cd443b88ea24fc4be89f700de05544ff8d6301d603d4245842f086627e44fe843b09ee0f940308df10805122e4be8475127e27dc03789ff0b3e12e40aa84bf105627f471487df140a3a4c1e383c909160e1c0ab869b106135c601d803f08ed358e4fb89ff02aa12fc5cd8433139b20ac4fe4399873239ba4bec15510731a6c70d4831823e11ea415c4f10a2d20a62f586da904f1a9c37845f78b5a17da412c6891bd905fe27f817e903b1334459481789fa3a5a408c5031cbd203e27e89cc8d071584341440b836e102a2f0c50b0bc1202e27e8d629007091c38347ff8a0e25f201bc565006d1fce2858dee84a706e412947ef835e36ea3f5c55d071d1fa60fb8d70806706b401941db835e076a118c1b104610e2e1be838a871b0df41c6438986fa0e220e4c1ad039111ce22d847288df116c237451589fa1452379c5010de51f96281817e8307140c0c146f58a021bd2378c5010de1) (ReplayFast.packedGroup 6 0x1a9c2578ea0a0431f543b5501f813e404680882b4a03b00bc0e0451b898e146a80dc4cd0d79406611e901780522dca3aec75d0be5404e04d9012a02b00bc5b950138ba60ae4808cd870461403e02b900e9b1f0ae46c780b6a01f15fc6c5c2b91b16076a806c5210a4e17ca805c07520131ea43905007813608c27dac34f1f69401636283471c561d446f28eb31c3205e419482470db9400e26381a50e813ed60ce8fb4a00312a437d82990df93c3625f84f91e190f361e6856b007e0e727ffc4b5085a1442055c119015600827fec4b50a213fee70d894c9ff320fc42087b51cda106c24085109fef39043c64ff5896a10cc41b4ff39786329c1278cfa9fe316f435d45758ae215d43724fef99fe32f41248bd09fc73f8c65e4bc9996a090c5e44fed860e3fae08d82ea9fbf3fac7ef8bc1048a2ee27efc2471fbd3fae5e68cb9048633a27f4c57303ad3f9e79c88809fcb12bc4ff4fe397a2090c6764fe1996a2f241248cf69fbf093c6514fdd8646311a6a8cd5109dd3f6e37f87010d663a0a7ecc353031d3f5e33c8e1a9fab011c02584769fa73b643c64fd1885a38a27b5c34d1ed63b9a7e7c1df0b3137ae6f58ee6876735347e781950bc213ac1d984229f9f129c0a5842307d600823b1c4bd0ec53f36020804508ed063e0c780cf07b7063c0c9819102960f6a7e5cead0e013f2606880d700413f1e044807f00413f167418eb18dfa3ac437f4fc3886220da7d8c19d1f613f0627484008e5b0e2c3d0872c81b30ecc06c84229f53024c7d44fbf9e3a26da7dec6a71d41063e0b68149031d3eee38f87fc9f7305b42774fb789d21bfa72fc14b1cbd3ed606d81909f6720ec78e4fb1869e3ebe06d81929f5b0d4c37e4eaf89fe3aba247c4ff0742123a706c13d1c193eae1a887009f53171422a83d49f473e8c7d58fa919bd3eae11e824917813ea61218bc29f47329c7d18ca29f4f08f41258ce89f4b091467d4fa3847e2ee26f1c3a11bc516362c6858b09553e8631b82a292bb12bc25984b112b918ce31984249f0715a47c14f9f8d4e20de41b85108e8f1d1c6e74f9d9cda14427cdc3bf190d3e6678f882c9b0f361c3bd4df38d5a37ca7cbcd8104613e56361834b1ca2383c3794f939cc6055a41bc8370fb53e4627d86070801205e09188169f1f1adc2d685b70eaa3b6a7c6c4c90b820f427c5c8930d6d3e26228810c9f0f39447c0ce190ea10ec60aa81a907613df63e487449ca7048c7c0487182460d3440844938d8a19e4249484b898a12cc72943b182aa212c4388a0f07621e343ed8e391efa3c7450a4f7d8d2a3df27c2c7ed07c53e0e2b386e49efb37441b58ea78d9236b2438c15510960ec44388f7d128a048c7538a1b1f03371c78e4f7d9a861f6c71c8ea71caa3c744a54ea786a63742438c8711cd325147bc899090e7372c79c48719a861f742d58e69123e21c443981230e9e11cc23a86790d6e16f42d983310eaa36b2734cd430fb639546ba8ee71d4e1ab44a5484b9efa0554425819d131d212e7be81551f0225144a4891f1a861f7470c8de50fb638e427e884d1096116c3628f1d1ca205e436d87c9129619e405a85eb07ba1ab41a987010dfa136c36886cf0d6e10242c48e688f9f1f3c2d34f819efa055472a819d132136962ee8da49efb3df44a18a0f1eff0d1c4e24f7d9ef23d6c4a24f7b9ac203527bcc123068e2042251c4c509453c5e19886951e2d3dde6a18ed99db21f6a7bac38509dd3dce35383491d413dc631587009edf3d643c64f6d8c5210827b5c16b0ded3da609d86a71c493d9e4ff8f389ecb0d4431a87009ec735d479c4f618b123a0a7afc6fd0e023bdc35e86d10d9e3d762c485690a9d3d6e6a18f59868e1f6c6ba8e2a9d4f3b9c4a58ea71eaf0ce471545bf839e088a2dac5b50b7e153a7aac1dd04413d4e33c8ef69ea315bc7a7c5d70a9d3d3616483729e97075c7a4c58f001207826a0c1fb19e90ec61d88943096e283a1d8c4b3095e25120aacd41076205547a3c4c70e813a1e09f8e24926304fc4988e478d4e35663d8883c9a8305540d283b08fcb04fc3f24a019ac21e324fece6d0f1927ee1d584208dc7352c3aa86e282ab0ec40aa813302aa0ec4260869b1cf527e6736851493ef12a40b2498d89d6101a458c5c31e3122962ba839c903313342e186bc8fc703640104621903211ca1ebc39d0ae2101a0bfc0cf0329055631088a50fc60f5c4fb89fd0762181c27d817f085610b44fc83e51162101c022839d0ad615e40aa808f05c20894332829b0221188650088a50fc60f5c4fb89fd13f60ec40bf842b085a27e40aa8621011e0b844c680dd022105fe452817f13f910f621e83e51d0d05fe4fd84af0a2205fc3ed48a58fc622944fe4a039e121baa458c43d1ab1229e35686bc914b27ec6a187db1aea0ec40cb898d0c42350450047ff8c5a1ffa310c3b1095e229445384cd140622c43104df183ba01a24ffce470a21202e04781628fc71f8c6f889fd07ae27dc4ff850f0fba3794747880a9e771b246fdc6ad0df5202e4ff850f0fb635d41d884cd1a8237ec4c647e393fe27f41eb89f70a1e1f746f28df1076213343f1898d028a3a723f1c9fd07ae27dc4ff8df1140227ec28787db0fba16ac25783b1099a35d4501880b023e1f8c239480b8762133479d816482ff0ec4266817f131a05540a2808f02d1)) (q (ReplayFast.packedGroup 6 0x429c0cf84d909ba108c253818ca29b18b489747658eca1e841c5514b804a154c87cc3bf0715374e1a18dd31c65428e1a0813f1121147e3cd8e6488af115c28f4ecf9d9e05b485148198d5a206234bc123102116ee2dd85b11d050f263ee8e1922490e6634b84bf0731021604283c8a14f067c85350b7895e11ba2e2c4550b892276047889c926314044984edda1f2100a756c6ad216d180e1a88edd0c560b447b886d10cce180c7564f359e6a1c028a4c66907e6198a417c82f0f19451e3498e1a9deb125477a4d53827e354a8a2c5b1075a0f428a1c4310a29450630a912e8d67167c3594bb9849a2ee289fc1df044d44f61c28381081144ee36186daa1df18d48974f3fa1de19fa144cd5f051210e2510ca211e7e289a510c43314413d561658f549bfb04ec6fe4d538d4e354a73dc4bf1cf544e62e083d493f327e442043ab88820eaa1f5c44107d544de1f480b2a26b250c86989349eeb11847ba51338c2a106a898c5e7202942c60dd90b0a25f037c896c43f084b0f94212512b8c221baa894c6c50f1a1ede3db86da8e731ce43d2512788ca118c17551258d8a448e2f886daa2430e6c23b511f894a01a288dc38b13f71e843fb443987ca10e44fd4ea989f63aa21e2c42d078a3ffa79fc433223528862188a2083071854151416b82d6060a24bc4971e7d44760918472a1a71844061833521ed2e6e19a90d2874f0e9c5cd511b885a28c288cc44b1449445e7838360a22b0b5462c511385620d8a888c80f06c5443e2bc839ca21b0a54332510b8f221daa4fec9fd0f31442627d80c30c223f32098c42d1fc9013626581310099441e7478e78a20b203c1b051039dd2350a880c1ef207542a675281231cc50eae1d590a89d831a7476047ff81be1ffa3d6c7ad0fc143fe26d86fc80c7018c0f050fd8ae215bc7374041808204da87dc2c502a943e62b88612a1ef072c16a8276a1b3136c78545c5894a125c2e290d89ef737c41364a5b9ef605e2526c53b0c25292e5258433085a296a525ca4d0862292a87ac0890211282e50583289e0b0d8c782817887af0f5c20150f382ee3c141b150f1811a04bc0b150ef8a5e206a876c2e5064d1c9e39380b6a1d711442024fd5847e363a3e5c451021d1e3e3e5878e9f9b0f9421f840686cf0ac41b34d718126044a026c3971ae23f347ea804c912322440c04519898e14621e2c3c50fbd43a622a866aa1cf0acc1b350e5839608a2530c62b0c6a2982871cf811e7136ce1c18db2a1c30b040aa50df888635e286ec23d1979436e33c83028b2f1fa40298596a1b3024c1ec50d7867a0d2c52150d58b26089a2a0c1b70a81422e2a48545070a422a196c7b10f9906ce0d881b30659434e0e583069fdb3fb418050d18bba08e2867c1b5037209b2866c1cb04d91b4e16483708ce319c436950cb8aee097c82f50c985860dc23f1c06b0221034e06987e2a18f0b8c1bb50c58ea63b9a861c3511a354306222862d091942fe05682a68d631ac47b850bd85b60dca85dc78b065142e62fd854ea16f0d447b850b586a20dca1f5c3ab07d542ce1618372a16306d417f4fa18aee1baa712c13b1c4916e615982b108e9151e2d785b91d0515062a081b90a8e3e82857c38308c212aa6f8c0b9017e00824fbc49713ed0f261d78df080f70b4c22283c880f301e4000807aa15b0c1c17f867305d53a5e2208e96a157064c0c8849909ba1462854c0df0c6a109a853c4430a32125424c842309d60632807c1f1201d406611f90069f4b07ec80c445d847a3e9208bc45d022d0f8e1bf83e2a14314248505073866242720d6c4c51ded00de0d680368fd700c43f544bb897641ca852c2e5065608ac13982ed04e1382636183451c111ace28784330fc2205432946b18d661ac47418e4d0dfd106e21683a10835428e0cb814502d2144c75b50a188c20e0c26686ad0955427e1a88dd0a13b1a54372509b896e12cc47c509989521aea84bc0df0851425604785c89f3b3e7441944f1897613c4737509385b20cbc1bc50918d5a406a847c35106ed4236225907ea1171b4c27750898432075a843c45520fd2f265e48ce486670ccc842c2d906f1420e2288f90a10310ac7c8c381070a3e4283fc3810706024426583d2a0fb11147b6c38507063db27c6c38107063e3283dc21b1dc141e610d90609fcb3f940c05077899a3bda129c0a704a541d60e5830087d7034c1f58422a0e713c423b4f418b663d02838c0950b8e08a276cced90a2941be1ce8400a0db277c1a6897e9eab01fc7aa506b8c4e188c2a750698436075a833c2790b31419614c82268bd317a42a74d8b80ae362a3f4c1af0fd1418e02083fd1e1a04da7f4c0431fd141862b6905f8086075a82ecdb72039416e17d86b8a0b30be435d489d913e227475b50578ada0874826c03d03ad085e10b904ca02708fc809505584660082829c59303c141462c781e0a09f0d241a389a490071574401504d8b1e412e02f81e0a093174411850478b9a17ca6a7c4151a9d41166c382baa0870144038504182d61be2743c6a71d0d36d66da9032a07f12d4511503d896a3f4a790c6c51e4140ee029902ea073027c11850378ba608c281ac6430afa1692819c057205d40c602b81daa05f16040ed502d8ba6407a815c5ff0a9d40a602b857f03b5409e3ed9022a04b1af435c85ad1cb1408e25785109d43) (ReplayFast.packedGroup 6 0x30545b0820f176630942bf8bd9a04235da2d3cc7d16be09048e085a70a5215fc5ec8c15184a083c17c8c4b16c22e9c62b4bd98b4e15fc2948c7d23822d745ec820d18520be45d38c3297b347042d3857f0afa2f622d3c55d2236078c2ae85a697b330441418c1e96bb2f645ae820d16b52f66109821918212ece5d480e317b52d565b08b4f01ce2d523b2c3bf00561d92342c0350aba2f64342870f0f4e17c429485a18ffa16825d3c55d0056082c1c587a50f4e20843fe867f0be216a25afcc3d16be30fc2ae8ba7076e47045d98c1297b300d46d84bb3988a0bdc01a8bf296bf4704609823b1afa30ec5ec8b5f041e2ecc6114bd998764704609823b1afa078c5d383b717b2308c1068211186e31043248c3d0b520bdc3fe8bf30e3e054403c4bd9a382304c5d9c30b18720bb461e4ba7a382304c5d98ba7041a308c61d8bd9187e43e40258579221e39ec1ce510f85ea0c2c61c4bd9976647046098ba7043631041068c230afe2f642a981e316be0efc2d387f70f423552622c2f705f22fcc622910f1b612e9e8e08c130bd608ec6be8c3f0aba2e9c620856d20c2075c63c804705f22fcc622910f1b392e9e8e08c13174e43e617b8c3c974f2f645af91c1182608ec6be8c3f077e00ac2ae8bb30bd62fcc87c8c79174e452c6be8c3f221f0be4622846d238943e66be8c3f0aba432c622846d1b62471461e4bb3a382304c61e82f7176536d68d98d55805643e25d9d1c1182617ac6aa8bb3008630f417c8c450ab62f645af8bf3004e46f461f910f08ce0bb461c8c3b022a19bc0a881271b6a1cea8ded1c1182630f417c8c450ab611b48de91c59b260bb461c51bda382304c61e82f91b3a31125ecd1c1182617ac11d90571882154c8de8d55186e2ecc3248c3d238a078c1078c230afe168c3fa87672062038c5ec51c584760be46228d7d187e0bb417b8c3917e611b46c98d9ca37b4704609823b20ae31042a985eb211215dc2bc8c45187e03dc63c8ba705da0bdc8de518b8afe015c8c549d1842a27428e1c57f00a6462a8e0c245188d31e663c8bae990f11b464351bf8afe462a8decbf3187211b46c987eaa11300f484451bb988e090c6105021a042169a8dcc719236f1d9c3f44c7998f2091c61e51b5a36a2e9c11e8ba2a36b092411f8c12a36727ec2d451b18ff21dc26aacd55049a091c61b4d55988608fc62a4bb397522ecc1208ba68f2f023c6aa436186c21e5c7498516a35f033c2f051ad9afa11ea8d5c123067a20428d4c63f0c922cfa8d3c2d9033a0dc28d2c2e52347072c1824fb79d1e468279acfb71e69468634d8e7aa1930cbc864519f824605d28cec5c707b1466e3568db89efb140422d8df50d8e3df2761cec31cf146660bb91978e8a379471c87dd0de6120c3c65195899a3b3a8c9c2cf06ed32be34d8caea3230cd4375518f85d60c127afc351099a3d7a87fc08f02cd0e5627584dd08960e540608402940713ec3088a0287b313241ec4d6f8d5a43fc6b750f98aae43e28c6c7671b0235dc29387eea317076c81085a296a700ac5a9518986aa038438184e909da10a425381949f4f050c0948e489c833e8c13681549aa3428446f4d45816217746a84d2d9c820352693c1eb038d32e665c8c14949b14c45264cb9986e090c5d44ca7897e0e72651cca31a8a348c31d8d249947349c69686471a6111766518fa708ba337a651cca7197209046515187897e13e42c5518582de063280ac55f049e40528c1c31d1a214606115827280b7016c0c946098d8a0c9a243c609090d27f64fe8362a2ff394408f82e522fb19e4182517b8d8645ba8bcc8930d9e37ea8bbce510cf206b28bacde51d1e39228b9c22b04e145c625b89fd127d3cde362867921c61b62245c6ad1e6e122a2c5c6e70d6e1ae42c58754a2df0c6c711516d9a6632f41228ceca2d71c443b943c5896a0e841e251698d32159c35b516781b606528b2c2b70efa1c348194dab9b561fba8b1c6ad0e0117a6230846309c613942f446858ac21a128b0c56b073940e62e890389b2f0ef41c5468588da36c46cb86848e1f11b43878db0886f18f420a8436a2bf14ec2e4515d8c1610126dac6bf0d01019638981e100ca12aa0e3cdb5038d456e31f9046a2b318f482350a7822a049a7eec00b0466075a733c76b0eea076c00282309b6731f4641836918b124fe18d8e648a2f0c6c733445388a6130e26185168a37069428d43d382da0632095c443214d013604884cb09ee0e443b1844b009a0f4c0958db3017624fa632cc831fba3192133c26720c11ce60938739071d1a0e236866f0d0545465cb83bf1a413a160da81b7044131a63ee8514940f068c5034c17a2a2305a62dd00907150e9e6348c3b0646316a1d2c3a5074d02ae0cc81450d5a3a1202dc4cd02d2059402d803b015534e6405808f05ee0882683c34f06ed341669c8d070c82341269cc6450c8634e28abc1451f6145560a28513031a04440b68eb6a2a7014485fc02500e93fce2a9857f0782191c2d247658aae1d943f44bb99fe62ee2765d0bf047132be2608eca834f069c1d845e58bca08e2652c099016d306e6528caf03e2326a60bcc15182e081c60d4ff3a2a63fcc1248bcca2a7093c1258bc2977332e45dc8ff2a2a345440fe81f918d9454662982011895453e3538316890f0cd484e4417890e105c3e350a781ba)))) (q (q (ReplayFast.packedGroup 6 0x35243a88e190d5a3ca44798c279cb63c52612c3431f7923b62668c2510fe142c0a290a1215e23d43508c2711da30a67928d42984f22a4461834307023c344798e110cf21302612c8a911860e041a08e4b11da2eae34d84c189822eaa611c505098a42ba454cc1310fe152400f82eb068e04fc45488f306621a541818c1f8302047c6e548a9982621fc1a38c1111da1a5c42c84cd0346424c4548c1f0e8223ba60fcc1310fe0d1c60888ed0d2e21642668f21200a3d4c47a4c159e3e1d12609c34f033a464a608c3811b7512ee1c0811f024612ec476479d896a1e725ffc0c10116044a5fcc60521710e9e2e683a697ef1ca439880b700020322148c29106e52fd62e890188c3b174c30e4bf3865e09ca241c32f06050e8e1d083a31f090cce3c684831cad0036198869520e60ccc1bc91690d6e2d7c16f800d17e33bec77045db835e16042ed4bdb8c16199a5ecc1b519792ed6685830b1a212ece1a788318a16036c7da8fb1059e20c4273816f093212a4032853b0b2608e4152483181b63ed4167829f054e05bc4184bb1859e06e40db80db069e0a7a5d3c1f91995287e6868d13061633723cbc1450f2d28660cf8e1c8877113c21d4a09889e0f0a4cac3570676320a21ec0e1087925260f38cf0927f447473b85611e7d22de2758400916b2e9c50c88b5132a28247bf8948916b28244a488b5033a055418d819f1432035428f87e6916b28244a488b7174e286406a87db0fce38e43cd88b5127e055245bc8b7026a4682509c69b08f522de5048949027a284c2598123174e286406a88170e9e1f6c3ef831b08ea38e4749815505be055c03588b50182397245ac8b7116a3f6450f41739ac205ca5d6c4c1026605925d5c13308f5287e78e8a1e94132eac4ca8f5914112eae5d5915702a928265d38a19116a350c3c68a13096a01345044bab916e22d48ca8995174e286419e8e871e72392c50f8d7514261e4c3ed8e650f1a0c6425a869b08ea1ab46dc8a08974f389c5d48155034a2e9a5d4c1a91c4d2e9e4a4831b18e2067c7648994974b12948ce4ba38c321a9c37b4457833e115a5cfc1b7036a088a5b6c31b1c192dae0bb8dc903012da62328fb896cb03048b04237846e0a8a2d6c6af0b5a1af25b1c2d11a0d00367f582eb060e00348344b61a0f60c025afc6cb1b592d761718b5b833a0dda5acc1a31d692d5618d813d21512d3e7308ea4829b005c00f814d215d16ee35684c90b761af23fecccf03fa33123fdc11f140d1f6622584068f9f1ab48b18f610df91e1e356917920351ce63568f5e8327064c0c884a909da3eb2342c01b003e05c47ba467f9d2a145a2d3c5670caa184a2d0c051077e01d47dd85a8871f4704610838f16be091c12086850b42313c5d8823b05f241e435b45a18d0a2d7c1238241238208ec6be82f705f20bb42d08ba91896315c5fa8c4907ea31442d38c53042219fa2d3c55b03c6191c2d38b61041e19fe1858c248b4f19bc1e081510b521fdc3fd87d90f0e19fc19086d51b7d168611d82ed1afa091c10685a10b4e0fd45d68bab06162e922d3cc6b18be0c2c61645a1847635f4106821b05da16846308c6d061630ba2d0c23b1afa08342bc908905da078c17b82470482191c2d08b5d17e2309c61483c10b5205443fd878706123c1419045a183c6169c5b285a116c5169e2d38ff28d0b0e3c5af82410bd608ec63c8c73189a319c2bc8d7d2112078c10d820d16ce31dc615805307ea31d41e08ff30ffa1c7c1858c5d05e62fec0a8802700ed169e8db87f4874f18f42c084150196186c3c88732871f470461083a7071e31f434282f705f2323c636802b17fe05442d382ed18c1169e236855d0b4d1a161d3802b18fa15745af824704820bdc39c8bad173e054417c82ed176a1a145d5473984760bdc015855d20c20be410d82ed18962fd462b8c4902a21a1623685a7822a1ce21d3c38f18fa2d7c123824104760e9c2d38b61169e41e45b545a78476415c17c8c8f05ee0bb45ff868518c10e9e8e08c20871f31f45af8247048247041d383bf07760e3c17b8c150b4e2e8a1c7c3a7077e2d7c1238241071e2d645cf80f717e916861858b5c871f47045af838f074e091c5d183bb077e09042d38c14871f0e9c1df8c7d16be091c12082f9071e315c5b680f717690e3e2368c7d05da00d41d383bb077e15745af82470b42169c1c78baa8d0b11b401a855d071d169e07b80ff16d1168623680350aba2d7c1208c49071f364c1c743a798fa2d7c12091c1074e305417c82f718ae1a145fa43a78b4e31f45af85d1036208ec2d08ba70086432c0eb82f705da14c41d3904b16aa1f3c631830b18dd1f3e2ae837d0d0a2fdc5fc866f0afe07d43e743a78b4231f42d38ba705da0bdc86583a716ca2d6c5b643a78b4231f42d38ba705ee432c1d3876516a90e9e2d385a1174e432c63e82ed04fe0e9c6408c63061231ba1d3c5a118fa0bdc1768b5b074d2e9e5af8c7d0b42091c17b82f9173e1a145da4b5b8d0a2d645fb866f174d2d565f88685186516868e08b5f048e2e8c5ad8c110aba0a0c60f85a116aa0e2a2d0c57d0c761e9c2d04b5ba3822ecc3b28b5a976747045af824701ee2e8a5aac02b17b1169e5af82472382169c0158bb316aa2e8c5ecc0f716b52d565d98b5d0afe078c2ae8247048208645ec8b549767078c2ae82470482) (q (ReplayFast.packedGroup 6 0xce420781710976062c0cd837b034613342408f3d02d2058c09c811f091e2dac447448f8346058c08f84cd1e7a12bc83b867905f611cc1bc87bd05c635d479c8886890312ec0c5817103360dec247840f0a7e14dc04780910b92120475688e88903123c2cd8480891f068c848891705c6406c35b8379090b0bec4fb4481885a01ac3ce8a050fbe408a207c1710976062c0cd837b0346242c84382e311ca0de41bb8339001a243c36284810d360bec47c8e4913ee058c22d84b10272406c035859b081e3ab4489440f8d4e103a240c1710976062c0cd81a306f6242c1718377001a243c3628339210e2394266838120ee1adc6ee86b90982244c2cd81690d4223e4035845b0962103c09f834f1109103e1d084ff091e1cd43d888410f9a103c37c437b89020dec0b884f11225120628287db228612ea1bdc505105a1f6c0b884bb0316066c4318f1d107e1ed421890230c3214442878ff9090a12041ef841d029e0dec2c3908d0702238c78688e68b0f3c7441d8eb306921b1c0d9883d1d3220fc3538e51224a182436d832905d217bc340881b0d7e360429787890fde453c2c3859d0641218e36381a31e3a0d2441d8eb3001a243c89286db065222bc2f5822b01860b645f944f18976062c0b8819b0c72423427845059e3e35d40b886390976062c0cd908d09e223a431c8549003e14fc29b801705d63ce4447879703c222842e4859f143d13c60d1853f0a6e42442e482df211d12b6167908e8337066c84688bc83370e040cd88db1e1a12b46ba8e3909e23ce443d44f1828a3c746a844ad91a610b481388ca8337234c84688bd096a10b40cd8f6710f5066e36281451aa20d247cf4171a00605c40c58ba9098a20e443d417182fa282427984c50a0a118400f801b02e2422c356814c831712b40cd84f10316400c2628505029a1ab4743886a909b0ac440fcde51d66386419487238d8a05e40bb86db005a026c05b8723209112b60c584ad10c2066c278881f1216152419e801f027e3ce47438dd905d622443a8891306320ac46f28e191e52227c457890f039605dc728811f22f9207e0cd84f1095a062c430908708a23e444878011070a3ce46e687510eae047c6f28843234205e471980b512260f5c35690d8833712b40c5833b103e21340cb8c2f0336244c48581451c92047c841890f1b8e38ca0cdc19b1e8d213643084a310c5207e256818b103e2184424c4c51073067c3a0481f8c7212b425d85450a7e30bc31b881f12263c74421879b06ca227c3cbc1970f2d207e0cd8e1d028a30bc40f891b0d8a392408f8177192a37943a68795106a0d8c31f86da903f066c30c8c9489e312b40c5884720062212256c4bb095a13c440f83811072222c78688811a861f6c71c8849110e2134794888e909b0cfc5d148499e5a3c744474839897612b4278881f07023c8c41c86ad214204e47098d750fb6350c61685151e1a3c4c4614839867a14341c0891b1e1a22a240fc839027e207a41cc84910723c944474849a14204e4356881f10721f7470c8c2690733ffc28a8c2310f9207e362833d1c2622443a88d751d6638643ed8e73064e0ca436d8e511a8619bc2e882410ab61a0440f85f289e312b40c584bb108e3ba47ff88390a2912b60c584ad185e13c44be886689e31b146178549003e0cec17584f11fee1e3418c87db0fba1f9c424878b1bca38643cd832902f205dc36c8363047e047c33c91a3109920e642b842b08623e3443144f1895e217425a883910ad12b60c5838109e222ec435833f1c4219e478e8fbd107612b42578de5186e217245dc6c50a92007c1758c330fb61f743f38e391bca38643cd86db0db23c7433c833b02f205dc7328363049a047c18c88bb060a072c4504c379d1e11ea619c6c50702350c0b287450e9a38e441a86d91e3a19e4260890482cb13340bb811f028a065c0b244f1831613c448d88671e3a21047368c2d89763ffc4738515184710ac83f44f183160e0478684f110d62174363833f095e3e7c44dc4bb0862131c43144f189760e047868c2309e21b1c78e8e2310820c64736889b0a2a22c44614c23828a350c3ee8de502ee047c0cb8e48898f12ec216842b21023e34473418b8316131a509c4551f1923d67cd8c9091e704f47238f1c918710c447e48a99226392c482484b86363b22263c4c716aa271c278c381120a3c3448d44c796aa1b14263917b22e2244a263c4c722de24120c5c359031622a4342888b09e21f7406a8885098e212c44044f18702379470c8df502ee394427888808d0b14240a783810022007c3648f0d0d0a220409b84f5024606ac60048a987020cf445488c3235627144878f0d11f1230e3568509029e13140a648a99c9e1d4470c9177067a271472787511c3237941c08df502ee394447c84f1823e19e46c1418b96aa371435684f118460c6c19d8e650f261e543c58de51c32062c48086c50c1205e472883290db60ba404d824710ff17442ad88598d023e5c40d418b9ba2062c70e44f19b8a45c447c44c787021a6c27844bb9152230c263885910fe12ec18d8f071cc923be091851691db12fc509487f91de131c42c88a922e2230a263c4c710fe30b474388f4898f30b447a88a911860d0c47688ef0336131c0a285051c3a23cc85786a11cae20ec6f28e9c985b30b4617c145214130b645488c310fe) (ReplayFast.packedGroup 6 0x6d4115846308c2153c2ff85e88af727e404d823f206e1dcc3b885d308ea35f410382050af6415c54682f90bb62a622bdc09b03622af45928b3b005a045417c857b168127e60f1821113f20be45928643202515ee337837d0ac21c443f6857b08152a0e1918b1305322c62296c52d04612826272849d0df523a650486ba839b06dc27384e308c211942c9829b03c202cc0e647eb805e07e40e0477595ce2bd417c8acc8bb719e424e84910d710c7e05a84d7070e138c204406d870e02d427184d708122be411f87eb0ac20df404d81b508be127c2488a0900da078c10881cb063e176c08f846d02ce250c0a88a8306360ec22edc21103c62be411f809b0bb60bdc5608a8111862ac22edc21103c62be411f809b1652174c81b877511d22a0454382f30bb619bc54448e9847e026c4618ae6863f2a2c58c88c315c901b60da8a0915f208fc3f5806d063e2c443f581b514122be4036823f063e23a423a803116ed23a61028a8c863f0bdc1348ab51502081423a406d847e00c41be809b08be127c248811f08da059c47482ed04d2250c23a806d040a0c7c1d88a8280db06c45458b01163201b408a916b206d23a608f8491093e059c22f8b11151a23a410289348fd72be40da905704762dbc3f58a0916f2026c6ce879f1b0240dc5944b798fd6415c5b7821d00622be45bbc09b036a282411d856106fa15b40d8846308c22adc59482f30ba62c0c118866f0ee21e8c3f6838b0af60edc5fc85c88fd72dbc82b823b15f21fac5888ab705e62c0c10b830b15cd1fae593846d01361fac3cf8d8120912dbe82b8387016a138c26b8269081127ee4fd85a496a7124450fc49d20b1273638f89cc942715dc35d4a098b12118c23085671e9d27fe028807493f3127424886ba93ef138c22f84d707ad252655c8151151d23a655b81511519239e885861a91cb33ec5e1824719bd238e124824d15b5230e2e9903b1b1208c21d3c05701320e9a43ec11b026d1ede3db8510891346d465c4345868a203a20bc489082d180e43e8602917b00948214621895e188245dc44b17fd22ae2598e76915315746cb48a1848240e244fc2591b49169e2eb85a6913701ac5a9489189664472443c25f20f122061358fe8873313dc1cc487d9eda0032433d07d0019218e7c38f3890af31c462c820510ae085c5b7485798b231c40f68c34907f04fc5b5481785f246b23fec55f16e51fbe27b91208e1f1584387420184021fbc5bb8207040a2dea3f7c20116f233141048cce840308043f781ef03e22e223f7c20116fe07dc678420183da07d40f98b8283d708040f58c1b03da07d465442018fde1ff40fc820119911fbe64d8c99040e327a0f5c1e503d625223e6c55f202d1ef65ea8d3b049e33023dac0db054d13ce70584f3088e41ba3c4c63523111afe0478d4681c30d5431a80e11e691a16061860b08a2056433283cd021912960cf844f21550f6625283d88cff072c11044779cde0bf423b4621824618820c9c145032516761a686a720823b9a2c3c3551add15160488d6a8a7f01ac1e245058b3e3c0a27fc1a306ed13c618d8816898f12dc33f4483823e19e424144bb9c1e1b6a1a9c197028a0d4a247c197028a3ae2241c1770e9a20d4728435386aa3eba0c9c1971f5d062e11f8bb682e333b467f82411a65056622880c322b9053630890728263047c33c8482802f3c94811400d801a05c425d848f002e21ac48981311c521f746f281770702047c09188ed120904c6216843111d2284c48b40179b8a12ec0b8800d0316004400f8137098e005c42e81930d5a14240a68847099204fc1a3813110ad005e0b8800d031612ec008801f026e131c00b812302b2064e1a9819d01b6064a0acc6ad0a1205347f384c91aea238c3ed8fd0802f0034008801f026e15241758c0902e200340c58011003e04dc84d801702ee04f43a287491aea3a4c7f3815906a606741848bfc802f05c40068011003e04dc84d854905d6005c0c586ad07020e142a2801b0a6e427c7568351059e1bf426d837306ee0cbc11c8613053e03c420040178a7e005c0f08dff0cf21adc1088304898f218447c8123098e302c1848351181d131e00f854905d630220c5c48f0316237c006818b10aa05c446984bb098e22f426480d50fba379470c84f111b6374419c89c506aa1a12278c38102ee394408f81230cf211ec46544c7870210b427f8e29097e1f746f284f0891f00340b8818b09760e04363848f11a6215425b86a706923f0c7de88d711b6131c78684ff9bda232a247c48f1e5e13fc0b88c13110913fe7b4848e89e31a6c61b448f8dde00340b885450a7e2184247863709823c8c42344c1833a2d8a247c00d059e151400d848f108e06741a780db054a432411c448f869200340b88861027e3a341c0886711363c347f2885c89030d44859440f8d5a3eaa1bdc9f91e39066e4ff8180801b12ec0c581710336068c8c984bb031605c40cd81a3070212041bd9093175600344558905120241dc0558679200a22021bdc481067205c425d818b03360dec0d184cd081e130404890871ad23cf40b18139183e221a207c4bb081e0ce435386c7096a123a260c3811756238a240c40f095e0ce40b884bb0316066c24086c70d4e13c40488f77069e1302278c6a7095e068c26684bb1e7a42347bb84c190fa123e21688368903))) (q (q (ReplayFast.packedGroup 6 0x116630580c3080d102e1a38c82876b449439143259eb2143a191c11f0ec509a613e8cec84b706ac63e42558d5a13140d685690d79073604d8d8e839316441da406d811e0b2c114405f86323762027c6c50f1e0ca2019cb2f0066017c0e681c904aa01b40278af908160c945a5826904b617740e0875b0ef611645a690d1015a2ab42b181c705722bdc32181df06462d0a22cc6e10d1d09a65a581c10ec21f5422c8269168511662d78322864b01b4019805f039a072412a81c10ec21fc4192440b8066017c0e681c904aa07043b087f100da013c57c847504b60c965a58b4705db157c8ad42698ab2368a12ac05f15c1072602f824915c1017e036804f15f2126c24e805f039209a4192825505d90c9613481c900be00cc036804f15f2126c24e8255064909a60e4805f006601b40278af904d211d412c8325964e2ca459291a90b9a15f42a98ed70b4509a624d849d04760bb46be8ab716522c942b98269164600b432181d70b3200f41468a8d0b422a9a176c24d164d09567e782688393124450f805f816a138c26b805f064a102202fc04f15f202d427184d704d2096402f85af0cb635f4201405f809e2be444f86d504b217742b681b908c6118422f8b2f05da0be4868800b03ae16d46c28ac3005a2cf45a68683161d00ce01981e503da2b4401981f103de07b40278af915162c4412a9057162d00ce57b81e300da013c57c81c900be1164146858f0646238c28f81f903f6085c54b8a7f152a0264019863f0eb21d6c395877b081603246ec82ba8a3f163c19188e3051a117c56e8aa10a3e201c56d863f0b9a149456b83cd150a081456845258aba17ca191c1b908c61184191451f813200b40dc846308c21ca43d3851f15ae367405b8adf11c615bc2ee854e8a3f1ca404c81b908c611842b5854f0bba238c05b445980be0c7e18f81f903fa2c5a18fcad9040e2b4202fc1e300be412c0278af900be09a40f18459151a09546be831f152111660278af900be09a40f18205162209546be831f16290c96271845f09ae36141e5840684d306e423184610bba15cc2a7405f8b1e017c1028209162d017e2c7805f1526081c545405f8a62078c0278af903721184232803d00be41540eb41c9809e2be40e481e304d22a041028ab484d306e405a84e308c2119426b803d00be00841198fdd1afa15cc20441c988be0734557824903fa07ec55e8a81051a0f3454f8abb0132159413481c88647177477642f183e240a2134c52d0ebd01b658e804f15f20a4c0278af900da09a4185830f16420bb45824269851e2bda036c465215a118c232918f009e2be4036829504b608ec2f181b905560bc4134832303d60c945508acd15b62b64324900e864b2be40dc85e304d20a543f587590ece0c9422c8ae320522c2222cc30b06120a4c5744325954a0c2c5514323809e0a3c57c406d809e2be42f181b90646449c182828f04d20aac03688e308c61184370856f20d61a3a191c04f15f2178c0dc82ab060e0a3c134806d04922b4a134c46308c23d72036c22303d611d2027c04f165e0bb40368ae1163a08fc3f587591b022fd45a341cd805e00b4557406d809e2cbc17881bb00da127424888e883870afc3be87f90b45013e0278b0e80db013c11f809b0386073403682ed16162b8c58085d30b0207b44618dab15122a940758ac680db013c58181cd03860bd411f809b0456117c5738b2916562c440f6826911862c94546806d079a2c8a0e6c1c3009e449c11f809b16162b8c567903703ca41720e1c04f047e026c0e18ab715662b0455a82ed206e0c9455741c3809e073411f809b03860c8c28f82f116922c6c22c8ade8a3f08fc04d8b2916222b4c22cd037064b36dc3f5432385ea0bb459541c3809e07340db822b08c6118419181c305da2c942c782110ada01b42f4854f164617fc6be41c3864600b411f809b064a40dc3b885e708b2070c5684459847e1fac5704325836e08fc04d846308c22c6456e8b3f0fd6163c3ac8d810462172c2e8854f0ace2d12191c679093a12445dd42698aaa2ca4588903723620c8a0e6c23f013608ac5858b03206e1dc42f387f916021fac56782f9161a09a4584857d0aaa0732134c2f9161a06dc2c782110ada01b42f48b0704d235f2191c57d039b081c6d041c38ac60722027c04f039a06f4172823f01362ad418287eb0eb2360481b8ac106162ac40db85930bb6412455f404f839a00bc11f809b036204542bd81c3206e1dc43b985e7038207240f181fd03ca1494388804f15ca414458b41c38af607343838b190646070c59b829d1559070e0e181e515c9070e192823f0136116480e81c30eb21d6c53e8d810ef608c415a85d50a3d1c1e2bd8a828a3f147c26a457b839a00bc11f87eb0ebe1ca42bd45db88c611847a8457b847e026c05b41cd963a07342bd830b159915ee0e68aaf06462b5414c8add005a08fc04d90370ee614b639480b6839b2c742bd85db06461c1c5a5823f013608ac0d880b5039a013c02f829915722a3c4a4802d022a081445e87191b0214b438247078af6176c191870705360a5c59a470786462aac14c8aa88bb72c742bd830b036a12742488af30eea19e42ed88e915e1176e11f822b08be156c383864b0c922bb4577806d15d60f2c6c2457b963a15ec1858af68af718542bd81d30bb6163c5a98b2e8bb7) (ReplayFast.packedGroup 6 0x37940bc80b508621f6c6ba8f39133a2324462813d0fbe3a4c3c584b7058a036c1da832906560c24174815b0d0201ac40d810d0a5e112c30b80a1144522ee20d813110bb3cbc8b88a3c883b106c09880d50fb635d479791711e7228f46f9899c883704c420e896b12a20cec20d896f0d5a21744b686c5153239cc3c4878b12c60ca421887610a2921764be8a97124d106e36386a706f63fd420d441d8262254420e896f1be62a6220ec33b0c721b1c3c18e31232e0c6441d884302ee05e4759879b005a0ca41b1809b1fa904c620e813090b73ce44da413191760d4435686fd0d82216c06a87dd1bca1f6c6ba909f12863ce4098485b91760b3c877885d10b60d448b1862f0c622a4c72c851f126a1adc2b681f89177256c45d413181aa1f7470c8de50fb61e2c4d989b5224a0ed40bb86d9131e04c4195495b81aa1f746f284b7154a29744a1c2cf033a036c5d890c902f202d4418810f031e10fc00648bb92d625bc79189270d8e217442d83490d4e3fd44ad834f059e22ea20ecead1e2e107425b8aa516ba297220eca6f05a225bc4b68f2306923c74493883b069e379470c841d1a0605e436d824d12852a961a78a5c954343b41814a6f8d8e1b14539413185ca04c2461c4510c16056406182dd1c6e19ac6c283cd118609c252ec78d0fb635d471c8f391f7d293e0fc81ea87b3143c28a89a70862377c4d64095936a26dc71983430d86388c4208fbd063239b425a89830a2a269c2e1842b1c7a02541ec4a138862356c4d649e98ada284a3e8c80f02fa29bc55083651aea27a43ed85150a1e10c45278d5b14b91a8e30384fb08a23aa45b28400885310a400645f792062414287851514a210ac2188a5f140e0f941f580d91d7913fe16784fe899f17dc35b441d865e42f220dc43112b6377c4b140a18742057427e841d0836134c26780a107be05e436d87c517ee17bc35486a30fa12a8e05d8f0e954326d46a48a3a95271ab48b186fd0c6218bc3678a929177067445d818e953f0fd413b4a9992a214340d589271a920d048888dd90ea235d415583191bca1f6c49a81790f1a145405a84b5085635c44ad4a9586362a5254bc341101e0d948899134952b0d0c7354a939cb2172a548cd2b196e093c5e54a8f8352382a378ceab099e1bc2546c34b1745141625c806f0a092a2e5e88d33048e33b2222c44505c23f1c0884a8987ca0362543d053053d2a160fc84749507068c4054a819b3e40a2222c385088929fe26c84dd016529f61df8596943f21bc67f4a1d8422018a437c86f19d9018e2c7806283f328740fc8217143e33d40f28cd0943f079c5d34a1d996232ac10281ed16ea085c6504a0b83f232c4655820516e907e65058b8b03f22e12505c1ff1a8127e606587310efd186e291861a93ef33b486e8cfe93cf029c6de85e50dd127261a383491379260608182269293029c11c48e99e7224ba222c383088a0032472c62d001a41aa471c13b169e467a461c10d052a199a437c23f17a121b6472886d10de08fc5e6486f99d221b61268241178111162228422906320c406d90f4847b0e3c436823d18a921b61c78c42847b08f460e405b869e016a23ec4f908f9207e2ca858d03d51fc65058f388fd7323464283bb19111e3e27d912a8eeb068c04381628eb713dc25f8e6e8e7b2ce408f8de880b706640a2805b1bf11b7636e898506470c8c4c5873d123a1b14437886d0eb625fc19d881d130e39cc3c58329141a260c6a187618fba379470c83b48eb71cf448e8323131621bc436873886471b141a48fbd232e12d4257817713020c8c4c1473d896e04f439e8f7313151cf625b86ad1b86260c0918df51c021d246f286791d261f043ee86b902ae11c428884c9077a2602301c4510c051cee17287079d661822370c32f09011b7636a86e10dba1c1c39d8e8d13e11cee1a3813f1e722dac7468d75023e1f6c6a191a113d51c1e79b90768dbb0d1c39e870708ea1cec1a386c5027e3ce45b58751023e379475985ab1c3205e430480b505ca27141978dc5060624d433c8fe50dba42dc21585eb1d751cf61a3813f1e722dac7468751023e24f475986970c1227ac17284bf0d360c0c182832f102d1cee49b86971b8a2792383c347027e3ce45b590050ea2047c33c8e19224a3ab449c86971cf6279a370c707066e08ec37089d90e531b141a38d49103e1d42388c3291c32379439146e19d1a04fc1a38b6b023e049c44b889513be1ab438889db103a24cc785869709b61b82388cf391aea1f6c3a88e19068e143c7258e5113a63f5c4eb4127827e0d1c5b58f390ea23acc30481151bca05e401686c5065235d470c91711ce6392c72886db024e156c2e885f38be61fc439d4421868e35243a88eb30c120b9470c8dcd023e1082383c13f0d8a0d1c79c8b6b0ea2047c7598e19064e0b9421046e193ae12fc4e44421a1b6394216fc1a305be34e20b5c42108461854063816b0df11a3e049873c8d070d8c3c98799066738e473683328bd321f418045db867a441224ec49d0bbe3a422e5cf410d6d16d631d90468b431574018838a807f00fc4fb42038ab2080c5b9459783ee15a22c8c6870ced15ee27d84068ad300942cb4563897e12aa2aac4f7143914b62b6821b0b91149627d84028a3f00347e2863689af09044508d870571124636786d11c0e3f2a230c0b522e5)) (q (ReplayFast.packedGroup 6 0xd4c26686ad0d721af433c86990d161ebc36e8e51105a20cc6ba874b030205dc09c85f68f5f1ab4486890f1c0e1bec4f786d11e81161e15982b105561ebc79482b306a6176c26686ad0d7219e46b3811f0d321af415882ab06a6023c2c385b321fe222444588b51d06400433f47af86a613343568883132222144c2808f0d7a16cc2de87cf1d0619fc14c8dfa8de31b744f745db8dba26222c3c4af0f1a1f7470c8de50fb61e2c158872882bb1bc40ae819f0b0d07363088ed482bb1bc45aa85db095e1e343ed87dd0fce1e2c6f28e190f36057419d817702f239941b18125063225f44bb86c506521b6c12381cc85d71a545cd415d895e1e343f3879b0fba37943ed815d0f161ab41aa80db12fa1e246a6800d0ec221944b2833b02ee444c3d58363023e22d449d82ab03961dd48cd830512be0b9417583270d9e134c89987028f570c64873479986761a0a394c33b0e461b1419445db8de22d544b885db12fa25ca388c0dd2259176e19d85db0e521b1419d89450f3224dc1b287930f2a1e2c3884799858a047c356835501b6353442f886103961dd418282eb0d9e1bf23bac6ad0d321a2c7038703054e077c74147298d8a0cec0bb87451bca1d343c58795106a0ca41b2911306c61b6c1158937128a0aac2f581cb018609c228bce630a2d1c9e172832b048e1c8a378c7270e0e374419c872916aa24ac37882b10566247c869891c8e530d640d58dd106723cec36486970e520ce434a8ed50c220a1c62c82b11c962512393c70716aa1c9c496892b12521d86257878d0fb61f743c58de51c321b1419d83b48e4f1c9c394d10312e11c9e88189730e2f428c1588728876b0ed41944707898a1eaa278c13d09e11bc61ac81ab12523164257878d0fce1e6c1b29113123a0b5448f436186360d8234fc1cb0d0718248bf81768c07182c33245f7823e43fa1b3c6c506760d9c73287930f2a1e2c6f28e190c120ca40bc8e510db60ba42e8809b0bde21621b3d1251d8a0d9a282c50500de1c5c3d745f38262125a2dcc12f0ee91516383883a8a83037c05882a4883b072c7aa8f7a883713a4373416b8d8e0d2c0b543d989720e8430c86a70de1068620e8e27083a0f640d0841b09463a1c4d9441b883610741ec84a314e111861818edf04e510f65368e871361107620e8095083629b41ec8a691d0e2d8c4d8441d812a106c5368e87033a26c220dcba9012a0f64534809511ee180a1eccba9012a0f641978a0f083629b43638f1d066220ec5358e192245106e50784ad066229ac3629123105a35d40ce8f3913610f661ec841b1c4d0db667f836d1a35106e0d483d9812a31f41ec8a6d033a26c41a390c287b30d2474389b106130d3c68d40ab8d8a1eda050c5eb08c1025604a80ab01420c241ec854106a60cec0a281970a26036c0c6816d087a13343cb8e490a8a3cf42dc812f083a01f4341841a8a8b065c0a287971c920a8408f8f072225150646588c723290f66184809501420f6404a8353014110f647d88fd23290f660a280c3032e144c06d82c5021e0634084843f02da00342a08eb6861302ac04a80a106120f6419b8451032e31d421e80db05a60034775915511c210b447544ff8ab60ca419385d10be6429a1ecc0a1012a182c0a2845102b2030c0cb84fe86130c24788833b210613ec26686951e4e22c476d86a11bb62264360890306321a7a184d083118e3a7a093c43118d1025605080ab0612053c04a812704760cdc1ec833b0a8a26cc4da85dba2261b1476291228a8b0cec21087d087b3267451d8a391e721b147c09122824f151419d8127136626d43628e730f160ca43b083d8824f0cec09387d08a8b267451d83471e7204fc362875116d61fc46f28eb302f21824016809b0e4e429a04acf29012914be26d84e9080513fe16e8eb90a8a17da184c0951186142426686ad10323c2c78984e5066e344477b85ad0d3201944338e8319b62f640f38898812b13fc04a885b061226cc4db898f05620cfc1b1852f0f310c2619e8f23101e29c48898a14812b13fc42d85db0632206c458885b0612025419b84209037260c79189ea89ff13fc42d88bb0bb60c6411d850d1036231418481270dba284c4d948c5818610ac27d86110af613a434a91909037216c45d823b149644241848127103610cc4d948bb8a2a0dec3ed8e7f136d176e2ed8783136d216e4ce8f2314791516089810f079a443227fc23b099a121c18484ff0e8a1f6c41681770f1a394408f84b50cf2206c2a285c12131206e5118127134d13fe6ba8e391e723c7404a89a4861329cc79189b48157028418480ab01420c2483b8679213e206c3c684b520ee424427f81a318fa0da417d88571506281c4f0481b8fb61f746ba8e191ca2216a184c309014117de6c2827086130c248ab85f68c2f358428745f78346185c7918a711e7235d43ed8fa70bed185e4d989b71e3a2104297ce6d07b1107647f89012329106e482890300410c260d18451218e0ce41848f231916453409f8a5f16d610b408f8a0714a10c260d190c71e2e29bc1a7833905c611444db89b5229a3d0c4d6883b1082386473686db1ffe17ac71b89a68263024484a40a18262106c20e88bb22e228e406a87db1aea3ce48b8899d0d5a25f43c48a3b014228b20add0a5060902868b880d50fba3864362912302aa1b6c2f686d90ab6) (ReplayFast.packedGroup 6 0x3e3a226c3a90d2a13ec43588691db61b2c26743a98c0e13ec0918b6d027a1efc18d8679089a1cfc76d83871bca13a43e18408860b00741824141800e1fb40a083a90f610c1629c830506860d643618e1f22f638cc33c8e23107621046f28eb31c3239b46a181370ca302dc34181cb066d14e63808b5512ea1b1419d84af0f1a390c4fe87db0fba0bac3c58de51c320ca40bc8683047e072c4a544c58cf21aea175c31b063224f205bc6c7067e02dc0bb42b38d4e3daa0c9c4fb0dc501563838055003a0acc0c982eb18523a1c4dc42eb9852242c48491948567015400e819316aa30a44b8419394ee206c6a187db1aea133448a89171d9e35244e040b7823e2a8202ac055016e381402a80b7003a064c6a187db1c723c740c98d430fb635d46a481931a861f9c3cd87dd1bca1f6c6ba869502ca05dc08f833b05d62e6c88989968327064c74381930d2a428c6e682b30562047c4f88b9b1435064e0c98695098a26f2289d18106511316363833f1e3a388c41d8843063237943cd898502ee444c08f8b9b1321064e0a284cd0326065c28983391e7a39247d3889d023e0acc8794169828e01f40b442eb9a921eac4c540b780aa00741758b550786387450c80fd020e040c078835906ae0cec6818b9917a62fbc15982b1004a026445e871b0e4a02da175c055003a2d5417584c48a6f0cd483a42eb9a861f9c3cd87db1c721eac78e8d430fce1e6c3ee8de5127a0cec0bb9113023e0bac4a544c592ea0cec78e86c71076210c7118de50f3604dc34a81772226047c5cd8944880f13ec73a43b589e20e4e202840707263bca1b1cee505fd031616090cc817b02f40628e5f02fd0d8613d8cec80ab0d848018054867b0c64711405586c20cf402a813103833a1c61489ba80ab0cf400e836102620154746879480ab053c19f83b505663a341588501003a116c1ac83570bb6346c04783371732072c65f802903821d7c38f807100f238cc353814100aa12c46ac4131899a065c0a28c7d1c920bec79e8f150d6e1abc09885370a72465219ec01d06c213343288a7914f6350c26287db0fba1f9c4e18d751bca1e6c19e8e1302ee0d8c09c811f056643fc4fa4651803a0d84262865114ee440c4e04651803a1c5c3b089bc898b13340cb8797028a31f4724811f05ee0bec79e8c7102ee308435b807d1bca41443ee8c351a86079c4f843618d720d8426286510cde20e4743892c8cdf0d8435c86511bea0cfc3638f7d1c021d143a4837f0f1638e43e08329064e06cc2ea866f09661bcc352893e8ca313148bd86511d1a20e449546519d1a0cfc1da82b10566212448e891f1c66072c41d8de51d66194235cc01d0d721c065aa897a8d730d8400e881b098a007438b88390f6d0d861b086b9060b30a418246b9803a1ebc35c469f8d3e27f235cc6c30d720d0c38047af8d860cec71983b5109a20ea1b0c01d10360d843d7481b96aa25e21b0c6c506760d841da89750562350c73987dd0e531e2c6f28e190e511d1e6dc8093174911ce3a38472901f159c4e847d18d4e1404773813f1ae51efe25988ee8f6f2d5449747af94f2246448d84af1a861f6c3ef8d751d26352447789c3232a25ea3cac9b913821e544df4799925224bc612892c8f2b0d0c7504361824612cc1b04701895e3ef4721831b12f11ae653b916f12e1183e0e585998ea2161e6f28eb30d7113c6307902a855b0ab4777446f847e05e21adcd1b06b63442226cea50f7e22aa0d6c21103030d54153415d86aa0a9200ec15d094605740d6844d027e0d64356844d10ce20740da801d1e52119c3158701067206043a88de502ee047c85688c3066d113640c8f291be6176c433881d11060cec23741ad82ba06b426286ad21b21132237c3191c8506b60ae81ad0b0e219c345869909e21ab471e895d0cf238040be83591e1613a426d81ab1ee20ce42cc8137027e066c0c0842b0ea237942d5817908de02d41c384028b331ab47b883390d161a541ac8c67066e0be41638e4310be24dc4498c168b0f1ab42338f0b10ce1b3c0078f8a835b06b40ae44f190ce170c2788e4d05c2146e228866889e306dc0da82e104450c165aa8972826f0c6449b400f8376003c00e81b5026e0c120d6cdf30b3213c442386ad1ee237cc2cc8f13095e06b478586d10d8218ac8bc851b092a161c35b459996aa24a22c3c1ad0cf239642cc827f0cc619a42f5842b1c0224a43db892c8a3737cc45981ad908a45c4441415d82ba06b42c342558c6a003470341ad8d5a133435e8255035a069428d844709b6284409885c902c605a417e900105960882391ce831bf51bee08f80b502b717ac0ad46d9823e351a35cce190d05194670c87988b0f161c328815d06a63ca4257878d0fb61f743f38de51c321e6c3c58d751a9226fc362817906760d8c194869f847e1c8a328c58702ba3ca41a989b914ea0cf41ac8d490842376418c8751066e27b46f28eb31c321a7a2fbc1050809161e0ae85870bee12bc3c687dd0fce1f8470c879b102a13343568f270d721af433c86990b360d8c19c87010dfa185431a86310c5e1b04328851f0db210c447845f786a613343568f270d721af433c86990d16428c3568883110a26ec7038e5106761bec41a86d10f363d041b28984876b1b141b187930f2a1e2c6f28e190769161e0ae858722063ca42c382b30676))))) (q (q (q (ReplayFast.packedGroup 6 0x16163f48b9680b3161402c81da8d3f07b41028cdb20962e5a342d1511a5d1a0e1418cda8a8719242a991be89ab14d42a1861284cf35f4133840481433c741a4883b1bca3acc70c80a102f5059622d88ab02ca13522a2cf1d06921512263cf1d0692131a314c0fb18f909266268baf0492306230bcbc5195a090c67045c599762f3c1218cea854b08cc54382a48b7f0b7406187ca8b6b0d346a945a982ee164608f81231cf6068229bc34f234d0f6621783d882db05240b6916689e70e140068255212d134e6be90ea898f161c41d449188a2181c33244598d86448a01ac0350e1d0ab605d82ac88af1a647f8443d8aa616d2214c2f7102d0e8e3208d4e840700a4101437f8d5616421aec02b11510d5e312861f0c5200342a7434586fe0e8a1a1c693230d0d0622784f2866b0b74342431b8ec60bec70d431999fe34cc3248d2e862f0d540c142b1826a1fba156c4511afd04de09e86a70d8e1e043c58e39062e0ca409b86f885433a0c38140a18652028436d41d987060e14214418389223ac209bc1d90456060a05bc1a521bd017e061810c803b1c1c05b805f026e007423c835903560d647968994803b017c09b80b7003a0d6424388b1054202544d889e506820ab209bc0b700be007409b831b05620c646f08efe86333bfc08f84790632131c497431b8d5a370c158c095026f0ac418d833508f20d0c42581368687212c4ba433588f23bfc08f89bd0d4224a218dc43d056337147948a69136225a46a4831b1aea1e4c1ac8f290356374419c835d0562283c19a8c66867b19e4413433b90562042175c45108b1017e19e8a0d067a02dc1a18dc5068a0cec1ab845705d63bf402f42eb9c120baa22bc5c51b850d5e1ab8efd12f640f44af43579c123ba430b433b9b8a0d5c29b8dc50676134c18d84568a6f37146e185c522e2248c25a879889a734b4744892e868b02dc19e8dc5068a14dc6ec831b06cf3a344ba4365973e239414c85be86c7193c38a881309a63a2a1abc92d152a270a1a2c9290b5226f21a1c33d141a0d5c19e80b706b206ac1b183670d063bf44bd897706860acc1a28ed922260d9432288b5222a24ea341ce091dfa1c5c4bc43678d061a6c70d83668d0745c4496436786ce24ac491833b0d8a12d428789fd1ce61f74158872886cf1a6c25f8827098d0d5e19e8357141a0d9c38b8537909625ca1b3c84b12e10d5e19e8a0d016e24a44dd836713710cf605b801d012a0d5c4d888f9067a0d0429b8a6c86af0d5c04a89b10e2e29a229cce591c6914de4d888f7027e2074763831b12d1113625f869b1d850cf65358f1d067a20ec22689e48a2f1a6c8d08e1b023e379c30b44ff9bca3eda1cbcdf704a904c61cb847a816f2124098801d0d061a7c05b813706333bfc08f83430d8e466209bc4791e1a0e0477f811f0d2613e425f86c710be0d0c88b8f1d026e20ec4218ddb1d661e6c4b8832722260b9429b8944816f1a0c28b8539016e13fc49d83190f0513fe1a186c31ba6387c7199197107638e40bb81791d663864739802d065244ec11f84fe816f14e41a1869b06b21b1c78e9197107605dc759811f016e0c9c8d283368a730d0c4b98e890a7204da351c4dd220d1a861a1831b222d14e634d83591b861a8472b883b1bca14e234fc01d02621a0c1a1831b1056445a341c095138e23e447b919512d1145e0a2819717590c8e211800c8263212400e81311be6145c19145db8ec6120c70d4517a29a28348d0869b023e386c28b84c712ce25840bb8d611ffd145e28b897488cf06dc0dc829e826304c400e85db08cd19be25f86931ded176e4be83231dfe451c08f866f12ea176c4bc466f823e145c263c4c701a9145e08f8a570972145a30bc0d50f1a12d44b0460188964512233c01d06c60c8c233897512f2468434d811f1c36176e0bb861712c1119e1b1917114f20d9c53b4363803a119c6e2836288cf371400e809514d20d5c1b3c01d06360d9a1d4c5d90c250d8e04a896886af02545354323812a29b20b2c38702c90c16405812905a6023c8788e8500f604440e0c00d1f9105961ee840080ab0d8c180401d80aa128c191816500aa119c00e81c11d1a0c8a00ec16506460154233801d038310840e0401d86461b540b2801d06760d641ab830500aa119c1d4833d0bb50ea60a7863903c6170c170808f0c0208a419b8d19171a0ea41db83bf1b0a3452300c2dd0b861802191c05508ce0c8c210c6951e3217043038ed509d21a8a191c055094600740b283230676392c19d8a791a921d4470c8eb31bca0d646ec84210d060c6419b81cb0db90c8e00e8165138626f400e86c51a861f7470c86db1bca05e43ed878b095e0cec72189fd0d060c6412683230396265a328ce912049180604790e4855b35246ea82ac8b5345ec4dd405f80be24ea22bc31912390bae1a082eb1bad059602a830502ca119c78c85c1028a065c06d818d09d61a8a0b2c05508ae0592226cde50b5105962268165060916a619f83591e3a387c41d86790a733acc70c865082cb30540b2444d860a007422685391232133448d8ece8a7312bc3c687dd1c3237943ed878b0d8a05e419d869f0651113600e8305122624448ca43a98b523eec03c433d8d860cf2182c0550946015400e8305089a30a41d444cf8b821ad422a90e90cd21aac300906a87530ea434a886110be) (q (ReplayFast.packedGroup 6 0x79465e42bf847608e20e3ccff038e03a61488bec800b01dc67f801d1a66009c0f18ced02e217440028bd101364042002c07702e233b467f8cdb1a66009c002864b1a5203a40f1821e800b174400e81e3056e1df43bc877b0e1a36043eb8231000a40340ed4001803a336c699802703c60004697857f0aa601dc67f8649057e2f4412681c2857f00046978d3300ee33fc324801d19b6009c0f182bf01c62a045f642bf800234bc699807719fe19242a98cdb004e078c8e18b9680ef0b2c0134001803a34cc01381e300ee33fc000863f1a6a0afc5e8824d02aa09dc139821d052a2e5c5f6802505eb0ad43bd872519490afe699807719fe00043258d290c7e34d401385bd0b66170c0f182bf043e03a60748bec857f178c21f881b0c6d087e67f801d1a6633b40b885d1203d000603b8cff004e170c00e8d3310c200045e8824d02aa072c13b40018b8e00742e18a2719fe336c69981e3038e00045f6821d1a222e5c10f829501d234d469485cd085a1e8210fccff003a05c43fb87171a6907964048036800334cc66d8cff038e2fb400e81e3197a092c0aa826f052a34d400081e50ed9071e00e81e3038e32f410e8b971a22135c67682bd0efa1c348808d35061e1e0a0e3c01d04960adc3be877b0e1a1f5c806903080ef009c66d8285043632f410f8b97005234cc2af81e317da01dc676827d038e34d203bc24500ed0ae6254911e84af367c8804173a31a369a076c72b0e3101de8c687590f99009e2698cdb004e34bc03b80ed19fe34cc324900f0f322fb2076c4d319b6009c697807719fe07c469980ed047609346be8bd11a4203e42d28d2881db33fc0f88d330c92007465e824b08ea09dc15b877d01c61c341788bec80ef33fc5cb81f100a6150c699402789a6336c0768cff1a661ad43ca8027172e01dc03c864b0c7e34a41e78d3480f333fc00e89db13da0adc85a877d1a2227cc3c28f2f064101de0138b971a6633fc35a879508ea09dc03b80f91a5101de35a88a4804f03b467f87951a661ad400e8585004e34a415c8d35109a0edc1e58d2100ee2f4444990090b4101de0138d29003a1ad43ca82b91a6a21341e58d21005615741db805308ea2cb4598825705ea33b469b85d107161e7c3d287a70f521d9c6c08821100e1c847338059209217d403b85290b0604f405186d70d0211a4196402780a61e5435a801d0c9627b43fb82bf1a6a1df4426871d0e120edc03a8079004e05cc06a45859a6633fc35a8795003a32f440487cc857318fc3fb40ed99fe34cc31c80ed1a5e19ac331857f0aa607c48c585a317da1fd43b38d810b0a0a5407c8ced17ea2f42076ccff1a66007435a879508ea22745cb80ed0cb234a4454827305721a82454cd2919fe34cc452c0e305722fb244ec5c10f2a1ad431c87f71a6a196469482bf0efa179c3d187cd06ba32f46908d850d3639ec1798bb49133363417842f585ea2ed2076cd3319fe1ad431c801d0cce34d48b280ed17d91ad611d824d04962f448308cbc8c53137445b44d38d6a134c1678d33003a276c1628155213a17c44ee44d3803a18a45e88d3305ba0b8c0aa824f09a632f2449c053217d1ad666d81f30d6a2e5a2bbd08920ae15dc35b4885897e13246c246ed89b61bb2441c4db1e1121ae26e898c90d300744ed4861803a28fa42dcf3b050e374242cc28304fe458a426c56d1b31212e77a919c87770eec68f83c1171d0eee1dd83bd172521164228d2a907320e4692480d8e3a2032423cbeb173a093c5ef4845996e0914673456388be158a41ccce5048a32d2413c20f1001206e31a800d03720a4c3e748178026002c04b45558aaa36120e2c6890389201683081d70d321ada0cace5f0329200683283728ffb010c0258408806700cc54e47f79b1a4402176c2ed1726081468742ed8412081c5c3400185da200440287670bce00dc3fe8cd3000240ba3aec55f0eba1f323f7c28b06e51e862c088e720750a161428d108f371d94690476d87ea34a2384c3b70e3a42fa142c2850f35155e2be8b9707ee0ff46948d2122a219042ab89fb1aa906c60d8837d0f421c246ce81150eda34da3f3c217172d1f2e02880ca8f8734841fe8bd08f7f082c68841f383e634423dbc28117da1dbc3b885e70f9a1ebe0ff8d108b4b15fc3268557077616943fa87f70ece1e840ed800107151eae7f78dbd13ed1e6e1878d1a8f3303ac63e4797852a33b21adc25705260d6a380c2071a210f3e1e787008f2b07b468842b98c96362c15c8d95201907960f2824b0abe456440088050ece179c81780010ff91e4e6bd88a08f070a4c68d478187fa220469081e3077a1e04697864d1b691e0601581e30422344466d805300ea1c6c3d0838b0ac234dc185876d85ea342a3b1cfdd21a11d8614c851e8ebf01d438c871b0ece1e841c5852103b51cfe8ad843d0aba156c6978d211a6e012c1e5869b11490d6e67f835b06e60552394c2051a211c5e187829d1a351c561fa8d210aba456c40088050ece36043d191011aaa336c697821120c2095c67688a1143a2fb2387c0ef18f91c0632c86d481e303c463e46f98c9a2a02001d03700062dca379cb971a424544015855713fe3eec81a46e3850634d2130c57304c2422236ac589043a1db235cc28d17d90d8604d809906c11ad60808c7c8d4b041c63e436186c22fb2350c29517d9) (ReplayFast.packedGroup 6 0x175c31b82c3213e169a122c01b19b62e5c00e800119fe07bc1228d350b024404113876b1a521f541c28d2f0c861fdc1c185510ae2454481a438599fe07bc029801d0002159c0ed838380020dd61fb830f86ea0002122ccdb003609145cb8cff00020c3c697857f022e07bc029801d03b50c861fb8bd083b736a40ed4117852a27dc08b886e861f33fc0f78053003a000418788231a520edc14e89cd00eb000485f807517a200a44408cbc848b2e5c67f81ef003a00045f683211a5e159c1228d352202089c3b38d290ef20ad41fb8375943e071c7f7432199fe2e5c0f7801d00020bc437c87690ece34a438f8779056a0a461fb823b172e2f447f791531afa4542122c0010bae208c2c48d5f0489006e164801a844b0f0402980010fd21d943b48d210e3e0ff485f8bd08037006c0f18b9719b6007467f82251a52089c1488d34853b33fc000829513ee1e044374291853a0dca112c00119fe006c0f18cdb172e00741488d2f044a045c1908d352202190c6cf432199fe007414a87e9143e36a2148ccff00020c3c69a91010ece1de400e8cff03c600041fb82b5052221ba187c5d7083e1624122d0b50c6d006e164801a84730fcc3cd42278c8a095a015c3b7079627fc0158d2080372fb467f81e319b600041108e85044e16cc00d82a3048a05ca00dc5dd04b208e400d8321113d05ce00e8ced10de05ca109c29706e906de1dd821280b3175c2b3830f0b2606dc41184411d2e13240f284d900b10d6e5f1824317bd082e1058b508647164c0db86350ec1087e2b9821f0a9d0c8603b86910b950c3e06185a68617402c6aa42eda162396215bc5d7036a15cc28f424586e60a742eb880104423a1413585a700ee0fdc0f28f40843f1a445af42139a462e441df8d1c84172df41218b7083fb007446741ed82920f4a0f2c383070a0c8a0e3c2590ec5070e12c85670b861d8a0d7c4fb08361492019c03315f5045e113888081d307b40f88d0e80ef1a1c5af4065996e2f2c1218ce680b31a442c540038d223a02000c00100060a3c000800304f21fbc02c800100ca08446978d33000609e43318cff0c921ae400e88d7042234bc69a820f03c609e467f81b70de615e41458fdb1a360d2452340658006000414580010006016413c8373051e03a411d801d1a6609e467f8d350c7e01dc11a82bb0ef61f5c032843d1a5d019600e88d716662cbc0db858f0ada17242648e9100c903a600e8d3304f233fc69a863f00ee276c146815517da1ad41268d2f17a208245cb912f01f228c420a8d2880ef34cc13c8cff1a6a18fc00e86630cce1ad415d877b0fae1cfa02cccbd1a660164001800100ee33fc125855f051e34d431f801d022d01de65e80e919fd016600182790001015e1278bd080070074699800119da1744001863900ae016467f81710c96192431f8d291a5e34d41e78211109a0a6c5cb83b707962fb40288d21013e228480f855d00561dc43b982050f461c7439885a1071a01cc47180c880b3015c0018ced1a66000437186390ba218ec31e8d2f1a52163c14088870a5a2fb45e883b70796027c1238d21046236442d04057800633b400e8d33000232f4122805719fe09bc31f81af02a9015e167801d19da34cc65e824502aa09d400086e319da34cc65e82450006000431e8d2901f21edc5cb40038002015c02c81e3000608341b9821f052e2fb2001c05903c6015c6998ced0ba200740008cbd048a157c03b8cff000606be0a98d3480070adc3be87790bce3604001415385320dca03cc77d0bce3e9203bc1e304261d745cb405999da0074699800100b233fc0b8807905362fb445080771b0234bc3bc8701056d01e602c8d3319fe05c400e8d3500ee34bc2a98079022f0adc3bd87d722b501e63808cfe80ef000402c8cff02e201dc2c780790d3e344203bc05902e233fc03b805719da0074699800102a6045c1398cff0cce03e46888373172e0a5c102821f17d9054e67f8d330ba235f4690855d02a60a6c3c98bec82a735f46908d330cc641840d740599a6633b402b807702a601641618d111afa34840e18d2f041615dc5cb41c3910e06be4018bd082a734cc676823b048e2f44021880480ef34cc6768001197a091403b8cff04de11d4074c1fb03fa03a203bc2cf00ad0166161847480af000402c81e300ae08341088171043e2fb414d8d331a5e154c67f81e3003a34d42be81c280b333b400e8d330002016467f817100ee045e14d8bed208a228203bc01d00ae01640b8815504e6344400e8cff000201dc4ed8207040a03a63f38d2e80ef34d467f8d330cce03e438a8b9680b3015c676801d1a6601645e8824721f5016644390cb0d6d015e6998ced003a000465e824502aa09bc141801d19da34cc65e824502aa09bc69a8d33048a157c69985d100020a045f68d7b0edd009e1768cf919de082c5c04005805600945e34001804e078c6998cdb003a000403b8cff000a071c5e8824d00ae34bc324889901d1015e6998cff17a203a412681af003a2cb459881e300ae026415a877d0ef2179c386871d0e5640548188059019232f42958583027e08745cb8d11004a22f4185870502a6054408b870a838f336c69981c703c6336c67f8d2f0c9207945f680e3044d079600e8a80838f029c67f8d3303c6071c31f864b1a6a34a42f182bf06b633fc1fa8d21003a))) (q (q (ReplayFast.packedGroup 6 0x145cb801d17da006c66d82151a5e00dc69a80291a5219041e0841500b3289c6ae8a308053000c00d8cdb042a34bc1068cbd172e00a40f18116806f000c341801b83c6006c6978b97050a0894694401b972e2fb402881e30006001410d8cbd005200ac694801b1a6a105481987690e3e1cc403880cd029e31f40be81aa80372fb40018269005634a45cb8003043632f4014800100a2078c002801b17a20ff469083bd0ebd00ae35280028037007412190e08007000c67f8005172e007400d802b19b60a6c69a80371a5e082432189da806f006c001802b00c6336a015c005003a000c5cb8cff03de27644ed801b01e234a421880df13a9006e0018cff000a2e5c00e800117da014400d802b1a5e08244ed86431a6a175c147859300ea15cc440832317a221bc31b840d06e900ae67f8b970e5200ac694801b000633fc002801d0002276c4ec86450862043469a805913a900ae00180010ace006c2c7844b0b91006e5cb8bed00a2000c67f8005003a000466d81ef13b6006c69782f10c9a15fc3b48d2903b61c7c148401b972e33fc66d81ef000a00740018bed112a225c02880010ace006c2eb8589104600ac1498d5f0a3d000e00180791a5233fc697864d000a00745cb83c11096289a001c00303c6027c108828d197a33fc002801d13ee39044048001006e0ff4690409f80f234a400181e319fe00145cb801d19b6089c69a829d02aa1e5c029801d00020ad40ed877d0ef2148429385e71b023e9480c8cbd04d62f4203cc0f1000733fc0028b97003a00040018d2f00f234a432683c1144e04341fe83d480f3000c6978cff17da078c0008079040634d203cc079172e2fb414785930002175c02881e300ea15cc12b840d064618da03cc0031a5e33fc5cb8bed03c600740008cdb0df208e4694400397da078c67f8005172e00740018d350036084403c8d290c8a10542128a3080f300041fb8cbd005233fc00e8bd11fde0bd200dccff17da34d40008b9700a2001400e8b33165e336c81982270b021da43b38d2903b61c7c398877904760af400d85dd1ce213ec1fb8bd1054e026445e8339019603244e28d450c321b245214003972e2fb40f1800319b608441478075997a33fc00e8ced13ee407c15a852300f1000e2c480010bae159c67f8b9717da01440f1800303ca00ac0dc80750a9e01dc2d3402b8b1200042eb8cff003a33b4015823b13ee169c0da821e8057076c293901e800733fc2c480010bae159c5cb805103c600ac0dc80750b4e13ec1fb83f30006101c0064075803a000411d825d04b2076c15a8bd1197a1484898877c805733fc0f1801b80020fdc0b9400580560b44015801b0502006c015827919da00145cb80750f7e34ba03ac1530056006c5cb80010ace01d43d78cbc80eb0b0c7a54005972e006c015815317da070c69a80051a5e014404f8d2907820e8c4068074813f054c0158b9700362fb40e18d35000a34bc00083f717a2009408b400580a200042b389d1076e09e4676809f000a34a420a807501da1f2a002c09f076e00042b3805107ee0f2c5e88d21000a454c38c871b1b021dbc11d8243197a06c40eb80471819070e01582830035054e164802a822f2e5c5f6805100020fcc6909151061500ae00d8b97003a000467f802b0c72045c0a981fb041232f469788810caa196c5e88d351a52070c5f6828d19da21bc2e99045200d070e4408639003a014404c841501961cac3bc82bb038621ba0a9c1170056006c0a98bed053634d431c80630cd20a3467f800119da404c1904153822e00ac31c8cff172e00740a98d35057a1df43bc871d0e56084c69791490de5084e02880010cb634a420a807501960ef404c87c282a7014431c801d0002195c32a8d291a5e0f0403a871f0efe0af208bc01b048a078c0158cff00362e5c0008bed022e34bc0a98d350cd2080e1f986f282a72fb4101811783c6000432a81171a6900ae67f801b172e00ac69782090706054c063829b042634d432189ed033a068c4c38939056f04ec25b8d5682a70e0c67f8b97005634bc104801b00022fb40a98d350de6155c1f9810c82a733fc0288209003a164c147829919da027c0a98cff003a00042b98881056e0c3c20683608707006c1228cff172e00ac6978209003a2fb41c18d350afa190c37982bd0efa1de43fc87d3070a34a41e084150c3640d21c2c3f300010e0e5cb802b0406006a1bac09906c327e415a425799fe00740008ced013e032c3958779056a0fdc437420399fe34bc104801d051e209c0a9c9f7197a2024101402b99fe2e5c394801b172e054c0158257048a006a12bccff1a6a34a432280010ace163c5f68415022e278c6ae85c8805700ac5f68245852e0dca015c1531a6a00042b3858f19fe007408b85c900561c7c3bf83750569045e1088373051633fc00e8ced13ee40b200dc01b05a2006c31c8cdb172e007467f81ef022e095c69a411799b62e5c00d8cff048a34bc2bf81ef0c72014c00e800115022fb408b81da848b07bc00e80010caa196c69a82271a51006e66d801b048a34bc5cb81f700a60a1469483c1237201d2142c00107ee2f445cb81f7000215a41f99150848b091466d8285048a006c66d8b9717da0e0c69a86a51a5207cc20a8053000240ec3b4871f0e6201d406583bd06c21f0a1c1c001048a006c4118d5f0b12) (ReplayFast.packedGroup 6 0x1f1c39b83e2822b237c46e828d232a256205ecf2f148d00de165834f16b5003e00e8037043e003a01bc00f006e206426686ad1e2a219c40e889505f2229c16981f8806f1c1c01b8a41001e02f419b8707133e0d1c79c87511d6618241748de502ee045436287f102f2026c0168e190ea608ec2818a3f119a234472886db0ab617b45068a3708b611ac066c2310ee21fb43548140806f02f401b81b511b2079c43b4037801e02f401b838110f62eac1a38270806f1ab400784cd017a00dc35d82f90272133435686bb0d321a2c12a84cd0d5a1aec34d8679019a218c093427f895e40fa066c3390e061b044c984af068e0332036c6990f9d00de01b806d001d04e60e18347053101b635685890c5e396478a4037866e1ab400784cd006e02f42848707058a458c19c8f15141a37ec504869905f216ec7418ef9027209fc5228a29086601b213fc1f90db9049e13f83ab024d0a660e18e4b050b283451d41279342266c2c3812684ff26844cc858708661f747fe4037806e1c1c05e827e83cf0d1c0f342719c96232a036c1c31fca28ea01bc037066e0b040e586ad001e133422b808f00da088474285b305320a5c0ec872284d70d1c13540378d5a003c2668457017a023c19b81cb05aa08a41108e8520e216cc01b90a10d7e3a0c17d82ef072e1c0a01bc4a7006e15242794037828e050c3568e831be21c0c147863504e228842f58a0d012a145425787db015635d401b41e78b323ce205ec353001d006e04a8a36801f006c756800e80530d1c3f8400f8052006c00780bd0d5a0d4437e86cf081e0cbc6e281a1053a1c1c0f3885f12e625c449b892904aa0d1c2f882af22d234041b78c7e83cf37140d0832f0e0e39140f38f791375079e77b84c9081e1c1c36e81e714a60a1453041e78be20abc2078ef70d6e13242d3884d054a0dbc42c8c711862079c60e42a5863a33ca14ec7071cd104c670191248053006c6e281a10d5a0cbc7b28029017a03b44b2892d12ee0d1c09f84311fc903b61a886ad1eca068425780ed1ede24ac113892481db0ec4205891e817b006c197800f176500a600d8dc51caa068200dc00f017a006c383899f12a6276418e8029146e1c1c4cf83470675006e6f980bd001e0cdc383801b12a6276418e813d11a61ab41aa816d058a036c07690a9146d03b6264845f0d361fcc09880ec803728fc4a989d9063a04f43568a2509721e2400d8a2e8523255c4aa85f1055e089c3598290817b02f41468921027e0d1c5b58e4b023e46844a8429b886610c4148c2a5129902f614e80bd1be6255205ec29d12ae003c05e86ad05362544257829109920a9c3ee8e19098a3942153c51108620a96716894e852324cc4a684330a1e167c3ee87df1bca38645028e510f120a444a7429d817a1ab4141829b8d3612fc35d40bd851a0cdc42888550d5a0d540b680bc852312bc451894c850327743a7811f05010a36141828981aa13fc3ee40bd86aa0c5c37e85670ad613b405e428182460a02141c0d50fba37940adcdf50129017e1b583690479003e383815b00be003c4868282801f003c33c87071ca220cc3d9828910be0a0a144cdc51122068202fc15b0e0e017c13fc99f0e0e290419b8f39068e183a02fc70702b6254c02f86790d36380451b405f82b61c1c13f8a370d5a36e4512895314820cdc09e870700ea0a140358a2f01ba10fc16a805e850b1b14091845b097204f485481770e8a1e2c757830d06220c9a13fc70702b61ab425f84570d76234c46785b31d061c1c35688cf06aa09fc381415b82b637140d082850cf20a2414686211eb624b2146cdc51c2e0682144c15b050a19e46e281a10d5a3eb4144862110ca0a0a144c6c11c290a160ad800f9b8a003c141c6ad1eca0d440068a928503468451d415b82b60cda134c4bf1bde1d6a0adc32f02b6255c06a87dd1bca37d40bb882b1475056e16081cb065e1b14134828112a212bc0ad878c85031b1406a815b8fb61f743c58de51c3205dc0bc8e510db6047c05a867902b509a635682c103960cbc34d8db904d109fe12a867705de4682135cd430b0e1f72134c6c504d21f6c3ee878b1bca38640bc81770df61b6a134c0d50f1a12d44a6425d803a290212cc78b0f920f7c0a0877104620cac1948313074a1ec212bc45117b5091611d83368473116c3e34227a24a10c47ce422598e236cc42b82071921087e0d184ac826304d425e8130842b438c8914213871e324a104c0b514b5080e1e480d483f71b143e441f789763c720b5c3dd02d507ce6008c87192d07be00e8a3283b7007452241c3803a268a0d8c5911f2505ce0b2834d0b2220420b2c6791c021a6c0d040bd817a220a0a9c6c70651045e227840481e312cc091815681db119c1528020819b00744ce40cb803a2662064c67d0cf6116c25883451261027e28088f280f32a8c20240758966048c7c940639f32116202cc34d134500de79c89a280570c6c4a64029827642a200dc42f0a09000e6fa87490e9a1f040b2400180061c3c0018005172e00745f6802b1a52000469783c1003634d420a864100b1006e1418cdb03ee0892000c02b1a522fb40008d35082a000c002801d225e006c66d827f10b2346c1a48a3480370074002801b13aa07cc5cb40018006006c00082c50b12208c2eb85a70512216c31b401b80361c3c001401b8006)) (q (ReplayFast.packedGroup 6 0x6c604d8707001e017c4ba809b001e1c1c02f8a43051626f409d803102ca38d435b89f10b82295c25c806f03610a2e04d800f0e0e017c0b58a4284d7182c061845110d501ee03d90c10ffe037c316808f01621c4c151422d896208b204dc05f04d60a2c02f809b04d61c1c14ec23703fa4652145c707003a3a344cf4237803a234a10bc2d1099a16e40d18fa702d2099c0b182170b6e08da135c2a7013508de0108fc90ca2188c11b4247a1ae0cfc4cf422d827e1a9c22d8501045a378a04dc24704d60d2478e854510760ba46f28eb31c3205e40a98dcf2276026c43f426b80be091c018826b0e0e0074729895284d71b0c2da826a848f3a34123426b8e0e0cbc4a28991065e1c1c171828b141e12cc0918bb31e3611ca123c23b066e017c0188707098224a41a48f1d107637947598e1902a6373c89d82470cf216440bd41f9803a2692050c3a104d1017e00e80a1141a0a74135800f00be07e44d2429d803a003c02f826b0142133446f88dd1d9d09ae0508a0d044b30a404a40a1803a003c050805f12b212dc72a85cf105628f2050c01d00be02841a48fbd095e12d4015405f80be003c197829d054a06641538997141a089413581a0854f0cbc11284c6854b0a741b7805f065e0d6401883b105170cbc145429d80620a9415382d1065e0a72153d157054b017c197800f054a0a9c4a58f7f132d0a9e7918f2f123d0a965b1803085171a6c25f8e350d6e10a4542405f8476017c19b41f9947a413c725405f80be068c0fc422585f20bdc35b8ddd20ae351a02fc1f900620b8c1bb822510160b7c047830505ee0a2c114865b00bd0896152803105c61c1c36e83770672089211ec23b20ae122411e80e30b4e0a8a152d15703f10a76383816304ce170c82b8217149e1b72133d01b090a1ada0b1c4cd092e416c0b1422f885a1e743d68e2883f308ec19b81e70062003c1178267125e0b44362823b08a23ce443187510cf2386441481f8853314fc51a4267848a08ec01b41f98062003c71a86b7127a099c0fc42659ff62542131c82d066620ca117c34902833c7441d8de51d6638640a981412275028625b8f7280b718b42a090c080631c1c01880a104ba1c1c01880a1045e25cc0078a790692016c4dd86c71aa5016e487890d00b508be38380310142003c53c86a7045e38944dd422f80621c1c00780a114f20d243638f1d10763acc0a9832704560b940ce834f18c9028600787070062028413180a1001e1c1c0188a77045e1c1c1978a1b0d8a24444899123105a35d402d8f39137908be0078707006202841178263803a290a117c0a10e0e003c01889750d8a29dc1978a1b02d626f4891882d1aea0d1c1af40c9a25e28ba050c03101920284743870702e700744cf40c98e0e098c01880a102e625c44dc8a0d019229a2116c13f08b612c41d087b1065a1d4c20c87e481931c1c1978a170d4e0d2c48386c30a023c747ca883b1bca3acc70c823902a644ec116822f048e03240bd87fb14a505ce38381731371098e0508031065e1c1c03180cf9d1a2642050c299032e0a7419b8299141a13340a280311f4e392479e811f025e0bec17b86b7079a00743618707119e234c06780a1031a098c13284dd1d7d0a768ab8299806205ac383801d12a63ecc00e87071bca05dc6fa811f234228da0d9c1650b2105ae19780368063003c018816b046206cc0b580311d0e070a0d9c00f02d600c40d98231803a29220d9c16b006206cc00e88d911b646520d9c01d03373cbc4ab416b846206cc018800f141a0684257816b14f6270c1a3813f16d6066c08f8433140e29620b5c1b3141a0684257845b046200c427e8299137e1b1c1a586a71dce04fc2ce87d10ea2066c209839f0f8e10ac0b58a64853328340d084af0d8e3c8c444888b034616e43538349059e3e9c7fa88371f9226a42158ef08463455c0d9c031001e06cc11882159e46085449641b38062003c0d9823192f608560b284b7140216a20d9cc2903421a6c6ee8fb0822b00744aa402b80562542018c01d022a085401881271e3a210473681b3141a350c0d041b39e463cbc495403180623c7441d88411bca16ac70c8e6d227606cc59c8a0d023e0684257902308e210ac1c385eb02f602d420241b39e3a20ec70c913b1d6637941a4832f1e5e054c4a38141848e05e2018c2311672283408f81a1095e1b1427e86a71e3a0d2441b883b0862386489d85ed1e3a20ec2d5847106fa3acc6f2883d06921a9c239867d0cf6116c3628545047205ec0d9815305ce028c018814107c508c619786c50d4e3c741a48ff5107638646e791250cf23cbc4a0844b0e8e2eca10ac00f046208544e08f7f068e25e47258a0d034108561978215141a06840988f5b132d085636281e7125e08544a54231801e08c448a891703ce016c4bc42318462283439e81a084e3047c2e74231865e003c1184037806e2eca118c50b0d8a079c4a591230be204c441981a1033a1d2c22f869b097e1a8c1cc84f70752324a0f3c4b701aa20bc3ee86791bca16a208ac00f022a079c0938f231341079e82789a51efe25645068e4b14790456007811503ce02f478e8955108228347368d431471079e093811482730a9c4a641279e3a20ec70c913b06923acc0a985d1108239b46f285451e5e1b1427e8fbd06f605e40bb8d4308fe10c404d802d214e) (ReplayFast.packedGroup 6 0xe1c501409b805a1a540318487182600744aa809b017a143c132409b8fb638e478e897d12b100b61468c13003a255c0168df312b20d2400e809b04c612bc25a8e5112a219e47fd402d803a304c4ab86c510a6213c031823b09fa255409389590d5a1e244a784310a2a1f6c3ee87df0f16379470c817902ee394436d802d023e17bc2f691a112a2116c2578239024219ec1f082590d521fb43b8904906520c5419540bd8a1e04e2031c0bd1be6018a05ec28d003a304c4ac801d182602f46148950817b0074609869b1ff602868d084b504e1018e117801d182605540318c13003a25f43568789017a02841338a44814303543ef8a050d5a0074140869b2336288425b801d040628cc0508a28817b1ab43c4800d182625f41aa801d12aa255c4a782270596036c25a812d2336253203dc4dd1d35018e00e8c1300c602f408a40639826018c03d827e80c700740aa80030a1a00040e2806305060452031c01d0502018a0e2c69b038a1adc82b824680c7255c03189588503395400e8203147508be117807b182600744aa827f982600744be869512b20d243638f1d0d4e21047fa8e6d027209962578264845f304c00e822f0502255a117c27f055600746098155045e304c00e8955126617c414886b3095e254434d8ffa84ff09fc117c003096e1e343ee8e191ca219e414184bf07320ac414281d7045e1aec33a8fec850b12fc00183991c360ac42e481d70a7a3fb213fc01d18260554001895712aa24cc2f882af0d662534225829b19ed099e36280d50fba386436d8de50fb61e2c25b85cf023e264c33c8a5b04bb1c9c0cd4037907637947598e19006d095e0ef828f0541091e0018fec847b000c856423783ca0eca117c00317e108b616e8256818b000c06242258992180210bc0031e9907860018372838b1aac0e241b180063b020cdc0030605064e001830682d7000c180416580060bfa0b1c6cb06fd056e00190b082a7000c599413785821072096c4670ee903661668364819344f41c940a3869e20c204fc00316c10156001805480bf128424e40378d86000c3048dcf22760ca417286790bd608ac230402b8b8e212a007c10701f621aa001c00f0006036400780031e52000c01b87070056003c198801d14861b1c430848f1bbe267c51786190b3900de00e800f06621c1c0158a2514861b1c0018479146e00dc4cf82470b3a08b404f4037801e0cc4383802b053a000e00780371e5a017c01b844900be003c198802b0e0e007452186c70a0200dc4a984fb0c0e0c6c0018a36806f1c1c015800f066200744a980a3133e00dc1a386971b8a28da051c00f12fa00de007833100561c1c00e8a430d8e14044a980370356036c02f831b089628dc22d8df51c021d143a486790f921f041ee88ab070e1a3c29289d901f60c741a4813680bf1c1c0078331003a00ac5218a250a021c1c0078331005600744a981fd046e1a54353813d00be28dc1cc8dc30d561abc0c9405f897237d43a287491d261f0402f4037801e0074198802b0e0e290c4308953006e267c1238f310eae210c36386f51746027e30a80c8806f1c1c015800f0662007452188610e0e00ac0078331003a036c4a981fd046e027c51b8eff026a063c0078eff025a0cc427c87070056254c36381fd046e0c6c512803707b228ba01bd12f087e00dc1439063021d027e007833100561c1c09184b308b60d243638501003a233478e809f1076379475985ab0f8e05ec1948327112222ac1ee85d5014602d417483870ac213ec2018345223100ae00e802a81b311e4210409588f228e2015c0d9001e0cc47948479012a00ac6a181530fb63d8c4d24153801e11e411240d9801e00ac198807b12423c8c4ac8dd1067220fc08f8eff1c96254203dc0d51ac2016a015c00f066200ac23c848f04fe065c0a2878d22ea1f7202dc1771e02056a015c02b00b601ec06a87dd1bca05e40bb815b016a047c007869d08fa0e1c27c8e79092a366c1988f1101b60b4c3ff8a2b05323e2203dc05b0056003c1988f1112b1016e797800f0d2a00ac198885510a2016c4a684b50135017e22d812311561f141dc81568057003c198897d00be003c1988f2f0056045202fc95901aa1f746f28df502ee3c0451e405b85a6133a015c00f06621a9c36383491fea3c744208e6d027212bc015403787ca10fc7e680d91545003e383805f00f6003c12e40319d0e26ea007c03105a21c1c03d805f065e22d40078a79006e26ec1a5816306d6068c02d897314c621c479881a10ea2379475981530636295425c83a10fa211bc57e416380f6017c3838031121e24340b1821712e5058e03d805f0e0e003c53c8031065e00dc4dd834b05a222d44388f3103421d446f28eb302a6453418d8a6314aa0e8425c87d108de2b1203dc01d001e058c02f8a4900620b8c007816300be05ac4e1832f00f625ec0b28e350d6e16a44fa859b0b821d1452c8d7500de08bc1af8a670672016a0b5c16300be003c0b5823082c7007402f81b1033601ee0d1805f065e22d401882d1099a058c2d6816900f6099c04781e1001a085c0dc823c8363066c04d84af0509066e00e805f03363cbc02f86c7069205ac496813f1dce2dac2ce8751023e185489791a112ca068420b845b095e1f4204dce3b1e39017e00e81b101361c1c007805f1486244448982170061)))) (q (q (ReplayFast.packedGroup 6 0x68e00e8a46817b2ea4014c861006200ec0d18a7500061b1405e89b9068e3ce401481d90ea208fc77140bd90c200c40018223033a02f2111c861069e26e41a88222834721840d182cd067237441a48a76859b25c416689b90d2e29a43378222859b218400183088593283402d8a771d1a29d2162d18500410b0e15086ba85832efc3b28bd68473000c8398573006241343838004831f03040c7400d801a08e20d9c00d0365085600682148273003409c4169801a05a212bc00d04ad01b6006806c857b00341764195801a065215dc00d0ca10ad60068316856300348d742af801a13c2153c00d089904de0068136825b003409642a5801a2a8a150c00d1d210a7600685ca82ff00340bf429b801a1ac20c1c00d03050a660068fc6852f00343c34291801a397a146c00d0a8d063e006818e851700341ed4285801a122a141c00d0ea90a060068e5884ff003475b4275801a1a42139c00d104909c60068e8284df00342f04269801a352a133c00d0a9d0086006802084bf2e443208b9283470b3c0d18266847b102407f840083e703dc2fb4079801a01e20f3c07b04fa2ee20f2c3b70b9107065108a25145e10bc51f418b831631620d3c25f041a417a0d0cc471842090c5db4199858200ea0aac1b9036a433c7d1803a826b09bc22e803a803f136c7e04011858a00ea006c00d087e1534008801f03820792067c003014321b404fc273007501ee13a8fdf007501de22a91388077069c03d801d02aa01dc4568003013e00ec45a409f9e32027c1e68004807701ec0d3803b03ce286a04fc3810aea0d0a03dc01d02aa016c25f845f00ee0e04050869309f2000c79990730aea01ec11684a10bb23a4203bc01d02aa01dc01d805b1e1a028201dc003003a05540d3809f116a00146e281a1115a22bc01d86791ca220cc3d988910e72251201dcdc5000641dc35b803b20ae046c2f4823c813f000c34a8ea680ef069c00e8155019e016c50d80770762066409a4077819e068400e815500b6069c50d8003115a01dc45a8f1d107631cc6f28e1902ee11b47284077a0e63c6434a8ea300ee07cc8b48feb013d04d67438990819f069c25f8f0d04d209c450d869b08f604d445a81a7019e069c45688af003a04e40aa42719e1a0074050815484d33c3400e8155014200740aa819d1e1a22d413481a7803a0554547801d034e389a134c9911d1a286a133c00306f1069e0d381548343068400e815484cb007446a4263803a225212ec0bb07d215ea10fcd051a1234fc3268d3c8317062c62341e1820603ac0f28fc6838b0e3c3f540d99afa11da02fc5f10d65015e6998057197900de6108c93049e2eda018c0371e2e1c1c02f80d90dc229e4609803081b3017c0018707006e3c5c16c81e116b2130437080d9038a000c383918304b90536228860280bf017c01bc14d006d06ce06184f7043d00de0018537006d06a630a82b2806f42140d481a30142120401b89bb14f225cc7988757108629e436389bb069629d454686f52282298a01bd085034606a4050848105b2272412e81b3006d09761b38928806f00dc4ba88111379070606f81c084b316cc89f420595362bfc1028b1c8473139426f858d0ea908be4e5824684473a1c53b41d986da31f206cc2db1c6a170c0e5868b01b22e7c1118663052e077c2fd81d90a71089e3238cf88237064c08d816a83cf151478e82e51076379470c8e510cf23a3c0cd4037806e3c720e2c0a10de103b61f98a9e8143028406acdc500b5028602f80a081a720bc19e85ce8157283402d405f80b6304428680030d360014599822d00be0712050c02d00b6034c06a80a10156079c53d8919009a0c9407641e780b621cc08f8f371cf502ae27b89c11386223406181a3009a26ac25a850f086602ac3ee87df0bd638645028fcd1ca226bc33c83a10eb609a41c38e3f092d028606a822701423dfc4bd40a180b6176c0f380a112c1089e01689c303ce24ba06acf2300b613dc65780d4843f0e4470d822508961a241da40d580b600b434d91a11c36047c2e784b5096e248a069c05b01a6283428b40d380b6283434d8e1b2342047c791802d02ee37943a687dd106a0354069892b224a247a10ac27704e6074c6e041699e2a1adc7c18e9081db3c8c52c40d3937e143c4d4403b807a00ec0c94055837606d402a405b81a6016c0d08ead00062d640168d430fb638e478e8e55125d016e02d821f0342427c7ad81a11caa000c016892d090200b400e80ec81a73d6c0d0405b80b6000c0698f191e4e3e0c35781a30be5034e02d822f099a000c0d081a30b7205a47d38f5b034200b444689c31382223c01083e91546089c4d780d307d610fc10a8424844f1b142578431044e408c4cb87db0fba0b643c58e1906e21b6c19c85eb0a2508be61481a0842b043c1eb827d14fd016e10a81a1005a30a46a187db0fba35d46f2805b11d108560d08d430fba38646f287db0f1612bc0168e55045e08544bd422f8d8a173c0bc8e510db6047c33c825c826704cc0ad422d837606d40b54203836a152c34a8246805b00b4001819718f904e61a7818e824f27dc4f38fee817b1b4c5d9405f897e117c135822d073213dc02f85df2049026e0018c7c80c7000c87b402d80c6304c016809b00061a544be80bd1dfe035445c87dc817b03543ee85ab1bca21748cf88ab016a) (q (ReplayFast.packedGroup 6 0x56611682c2829707c437c41499f4609b20a0c1bb0ce6099a09bc003026d04e600182bc822b045426885b4822b140435387b1218904465dc827681fb007451440dd80d20082058c23b016214cc83740d5976e324c1268c58817b18fc69e401b803a006a051c01d0381027e1428ef6812f167c32940858c560a5a040c5e3057d00562b982d4801f00b400c897d003206d400785730569003e00a80c300320d5406d800f000618bc31881b5013e08cc0e881d9050206546fb84dd09d60bcc3ec80812342361200ac00f0006005400c835501b61294014808506aa06d40c1856d0631020600c835501b606d43fe8401081203f4145400f80320d5406d8015036a004413e82cb03ee0b8c0078255061e02044be830c81031014083819109ba13ac11e400f80320d5406d81b503aa15cc145800f0329018600082f719fd006600a884900b6000c0518019087e03741f28e7d036a0004694803d0daa08dc69782870c9a33fa00cc0a3003a00644248015005a290c001806100b606d451780db000200f405e80d50102025c4a9819703da09fa040c001051609bc0818081038234a204bc0db17da2cb4424801d012e1b0c28083390dea20ec1ec87c7144a10442258d2881ab036c00980bb02de44dc149826e817b036c0a5814905220a940b7913706921e0a051c0191092005402d801d005a290c04b80a1800634d204bc6150c321c4451740858ae60532030c8490032068c01dc8490075017616581d68077000c27d8015036a1a5437386e50d961b342b982cd00020a74188401f8c9a34ba00cc1b5033a00c41a78139059e063c0514015836a142c22880db002a0b1c16d815904d60c2c06182890af2043400f801903c201fc049821d052211942aa8d85007613dc2ef81c900b9007e06d8451002a0b1c061810d0616065c0ac8579051206d4285801f102e361404b829109ee018417583e700bb0a842b1401f802a0b6c06182c70006028411980db08a2005416380c302b20e4417d82db00060284144826b036a0a4c0ca401581b6114400a860700ba007c08690eb0dda0b8c0d88222803f005402e81b508a2181c06d828900f2007c2bc80850d960a0c2d788e50921021600a801f08a2181c06d805d051201e41f781b504ba0a4427d80bd036202146c2401f88a2005430380db00ba0a2403c81b504ba0a4408a80f509f6100400f83e7009e01740da82750b5e0354248407989f60b8c0eb8003003e3e8202ec4fb0c0e114417082e3080a007c865804f80061baa00ac2d301b611440da8015033a07b4087811100ba045200ac849003a00b400a8a40803311440da8013003202ec1568079021a13dc1114015835a18b4016801d08a2036c1228015028208ac14984a5148628bc1a4850117ca345c58f8411009d050622881b5005a007406d8289002a07dc4248a430302065419c8140830306d422880db051207dc148811509ba13ac2768189017a0b2414f411588a2036c14481b50302063417181150c510b260ee82e3022a10020fbc0bb02de44da02ec05d054906b622880db051206d40fb8181033a06b20c0c451021e02ec0c041ad88a2036c14481ad03ed0a362e186648513010c01e810c835b00b400e845101b600540d683e901763594086810f04560ba4107819f0cca290c52085eb0bf21b0c36d82ef105a0ce485d41f7822a075c2b68664835b11440da80db002a06040cf801d005a290452186c30b8619942f581f6830307b4222401588a2036c0c080150c5619940d682e6802b030405d80db08a206d4285857307fe04541f882890c4a0d5c14d827108c602f4277801503121112144c1b5022a0a44228828905920a3433442c981b611440da80bd002a01fc0348f4508890a2622882110cd1060606d8451021a00f4174862b0302199410781148447024c6c241a3803a00b452041158ae6075c16d40d58b5e435205ec50b16d202ce0da8021054a012c20140ab846602ca04ac115175202544bc80d500510256377805b812a02f402d80ab0346088c144897884470d346fe8e8d107e3c044bb41a38156025405e805b0a1a11e416440ab812a02f401681a3015624aa0d1c095017a00b479789c0812b00740d1831513420c5c1118dfd069a392c04a8954862f007418a89a103460c5c6f58840862f068c00e8a450d860c5471789a0862b00b4111423b847625220a6c23b1b5d036611d80d88077053401d41b3836600ea175c2eb007503b6076803a806300c401d406380c600ea093c23b024d09ae135803a862708ec526431184764132187c23b20bd0c3611d84d4861716fc01d40c5818a00ea157c2af00750c2611d83a8826f04dc01d41cd839a00ea051c23b01450c1e11d8d44860b08ec738430384763b72180c23b21a10bfe33f803a85f70cd401d415982b200ea17cc23b0b4d0bde11d908885eb280c01d42f184761792177c23b1d950bb6852803a85d308ec82b42e784764182171c23b1af902c611d80b085bf17fc01d41d183a200ea11ac235007508ce119803a8397072c01d41d78476075a16ec5fb00750b5e16b803a858f0b1c01d42db8c1600ea13bc27700750b66302803a83a7074c01d426d84da00ea16ac23b0c2502e605c803a817f02fc01d42d18f1e00ea166c611007508fe00e8a3884471c1c01440c3818600ea10ac73510821bda0ecc2150075) (ReplayFast.packedGroup 6 0x4e60e78246821f001417540f18396031412c8193046a04e2065c01d0e0e043c002894d01e20bbc7bf80ca821f04ec6ba810e827700143ed80f11a862834511410f800a0bbc79c80ca8213170c0e5822881e3001400e8a2481b3007400280d912661c1c0e4897f048a098c078808510d204243ed8d75021e3d5c6e8410f800a277438381c90db904260028d430a1e275c02689d281e300144ef8707039225fc122906d1d1a3f4c72589dd096a275c786839113a503660028707048a07244bf89c506720364078863522c503c6002826c81b30014383824513aa036421889db085607244bf82d30302001438381c9029e06ac1228209021d03660028707048a07244bf89d5029e06ac09d8e290fb61f7c6ba8e931d9a031c1ad89d301b20b4c22887e301e1036600289d506b6274c38381c912fe091471487df1d261f746f2813b01e203640ba919f023e46844eb40d9800a01ac38381c912fe091471487db1aea3b3406387dd1bca053c0d580b50212042c00880d91bea275a06cc005035612fc27b80d9034200dc1f98f0d05f503c600284b7078a03c40ab838713ae047c476435b8896001438381c9029e06ac16b41a3800a068a177c00505dd0d66161811086530ca415e83bd05410d5e32b80ce84b7001412d416781f6026a0a1c1430252059a051c0a3000b2ea400243518586002a17dd0fd04ed0aee299915e807f00fc3a1400b8576002c17d427f8d6e1af435782808007000c13f42278006089a12dc00304b50d3e00185c4846f000c11b4191800606421a6c0030c2d019600180648493000c12441838006060a1a5c003108d063e001818e8417000c1054349800621121a2c00310710d0e001868485eb000c17a41e78006079a12fc00304bd0556001815483b3000c0ec40ed800603b2074c00301d1009e0018026835f000c0d7433f8006287a19ec00315210cee0018ca28223000c088433780062f220a4c00302910cd60018bbc8667000c64e43318006335a197c003178d0cb60018be68653000c69043278006338a192c00318e50c8e0018d1e8643000c669431b80061b9218cc0030dd10c5e0018cfc862b000c5ca430f80062f3a185c00319b10c260018c0285f7000c65e42f9800632ea17bc003196501ee001807a826b000c09a42f380062e82168c00317f50b3e0018afa858f000c5654293800633e2126c0031a1d092e0018c7a8473000c663422f800633da116c00319a9087e0018cb4843b000c5f04217800630aa108c0031999083e0018c0483bf000c5b3416980062fa20a5c00317bd049e0018ce4823b000c661411b80063382072c00316ad01860018bdc8063000c677402f8006336a00fc00317d9002e1258254800b000c0058031059e09341bc80f50009002e005801f0006001407b811c803f000c005801f006217746de827d05a600541828d2f005e34d2005c003003e00c403080e51b7a0c047f7800b0ae6227c0eb82170526146a072c00300c200c450f89f711020fdc1bc80e5000a33fc5f68d2f1a52083c08d40618006007c01882f9024e287c4fb888106f208440304127800600c46de8fef05d2001208dc00306b2052a00fc0030c1a13ec018811b024e08e4303909f00b605a41fb801e80c30394151401f800600c400280611a52087400f41698006181c84f805b0c1a13ec018811b024e06d40b4823903be0dcc1bc8a1f052608b44c0821e845b000c018811b09f6049c11c821d0009046e00182ab0c1a181c018806109f6046a0b4c00309f60a0c0b4868d0dcd05a6001828304d23b4208dc0030d2a08ba020c0030d2a0b442fe82c707fa3c3408d822d032605a402042c780060b1a177c02d144906860d581a085d700740168a2e831b000c0c642c79fc60b1a16dc3e50c650b5e0018c7485a3000c8b682c68593000c7f142c78d2a000c16886cb048d0b0e00187ab05b5052e0a58cda857b000c5cb42bb800633fa15bc15100a501c67a481d680a740ec3b4871f00a601c215ac4150f95088e1de8c5b22a500f601e8223041e14c40eb42ad80063f82152c0031fdd06de00181b680d3039c07b80688543000c694429f800627da14dc00318ed05c60018170852f000c8b640578006015a147c0031515000600180008517000c126423d87ce08f2114c2d704510a260838212850f00b40144285803206aa13fc53d0a6a0a0c16842778bba0b52126c24d19fd09d64ab89a3148237f4524426d92fe277c6fe89d8844f09b4325822684db348c3248cf68443111c6c2416d89da138427384dd060d04de1698664801f036c007800306aa25f46f9862f0596119c0b6812d048e14d4136813704660a3c14c822084db0b5409a8111014e0202135c02d12a50936126826780062f42126c24d04ab000c6994245803a276211bc1b5037204d2111c20f209503f60f7842f01f907de284856f05360c2202cc059149100be5e88fe3197a09ec13c802f0ab22fb46938cda83c3000c6884079899a0aea021c04300f107561718404839300b44ec41c1803a23620ddc1d700160c02019c003006506b60018b2e833b000c5644191980e090c601411d806200141308fe28233047408c819a831f191c3208d3081bb127c24d846501b901a624a849900d106361ad8b9c808f15cc02381d68307198432d81108303031c15b416f873e109a08ac13f0229))) (q (q (ReplayFast.packedGroup 6 0x3f406c4047808e00dc1338015057a008c003889b010207a40df827904fa0394190830b013207dc02e822c808f099c12182bd008e07fc08d404784ce0af401b8007031a090c01183270aca226c0408223066e011608391ba806f001c040827b05910096020814c803f0af401180070102095400f80370f7a095403d802506ba1e8c3dc83bd086e014a01bc007006e0202012c27b0695007e197824f05ed005600380570046005404040078046020400f8007002b197c32e812c800f099c0408023057a011400f8007004a088410d82bb002a1a540d780f3020e0182012c023010204b4079832d02d229f410e4007857a01140118081000e04b4083806d042e165c14d400783ee007c15e80c7021601c402280250542020410d80470bd606f401182ab000e0282012c08102a6007c2b9821b03ae06b40da8023029a21342c481f1080e132404f83951ad9001e04c8051018e009430a82b5082a0aa4897872f0e660ce43d18791003a073c0e48007012e1604056805b1c561d443ab87771086094478e861c815b067c08740978642083c1de8121071101c600f857301020b2c0dd402f8856112c04b80ca803f0af40228023003e0204096802f00e20cbc1908597064501c608382c1053629f410b406d804604b4040802f820e077a00fc28f04aa0114040827d00da1984133802f01420a841d380ef003d01b60118117000101160408279008a0a24040820d004604b42b6807080bb0ef439682b4808b0204106857303ae0024011804501020834169810701b2003c22580cb0b3e203c14d4045a0a204b2011c08105a6008c040800f00ba011407f80fb000201b4056856b07de0d02056c255067609f41a286470691014e13e805280970b8c0258579043613ec02786cd02ae0562032c001139e10ec6c2405d81020124007802304aa02040f380530c7a1ef401bc107006d014e187824f05f1012616582e28047014c02480230ae202041cd805d0081014e0248023015a0ff42b88081029a0b541f9839107360194165805280cb0204105831503ae086c12f800e80a7032c17182bb066e0f0403240498ae202b41f9811c804702b41fe8571017a36141ce802300920fcc1fc83ed00a6047613b83c30001014e0658081066e010410583c10606053403282bb069e203c1a681e3024e0474029815103220bca08ec11d04860cd2093c309056e0cca05ec3f3015a0fe405e40fd8596020205ec4c3000102b61698081815a02041fe823e80ef01dc065408184aa02b40fc82110472003c11380c1017608fc2b5916107f6095411380bd0b1217c411b82a70d362a2411d80fd045e09040408126847f07e411c8329019508ee1418ed484730844110c9cf000108460fc80ad00560ca41a880cb025a3ea417341f988a207da056c0ad051507c627a8000815b0cfc05681f703f207c408682950cd102b6056810c840f114c00041f9815a043432d81f7889e0002056c0ad060107d627d82f1009d07c61f9865b08920d0c06541df91ea077a077c0ef013502f605e864b0c7a0c5a05ec0bd045d03a60748330812b0a4404a417b840e07d411c4031849a00c40f8821081cb039410e81e90295029e18f82ce812b07b4162406d9af2088202dc01d02f500a6356901b00da3c52007c707003a0a1c053800f005207dc02d804d1eb6006a02dc029012a12dc72a85cf105607e2007c029019612d402d800f003a3dbc05342319da620f2002c0050509016600280588037001400d4229800a09d2104c00504d503f600280fc838300140e041fd800a08c20b9c00502e507e6002823e83ef001413241ef800a07e20edc00503b5078600281ee838700140e141cf800a23020e4c005117d06e600288788357001443a41a1800a233a0c0c005035505ee002899a82e3001451b416b800a29020aec005147504de0028956814f00144d040a5800a290a015c2d300560ff4152802b0bf204dc17185c3110a09fa015c2d3014e00ac25180a510d60444224857900960e740028111141a0a1406a40a580560b4c0ae816b014a04d20b5c2d307ea199a052c0a50101057617183f505a60a34311823b05a605c209bc1b5037204dc0da81b9052d04de1fe82c8814f0b4c01584ed014e187c6fd40a78056029c19f83fd02e1029e05782be8057029c01581ad02a61d0a015c0a700560b4c161402b814e0fe41f9813705c200ac2e191488057137c0158d85036a221471a85ad04e500ae049802a814f029c169828a826f0b4c09b41578992329a09bc2e306b2029e0ab83fd07ea0fec05381b50af20b8c0ae8137050609c416984df09ca0a342ef86710b86056209bc627014e0b8c2d783f507fa04da0aec885014f055c1fe82d3026a029c1784157835a0fbc1fd815309dd04ee002802d148504e604880ca825b06dc1ea80ca81c31364274831880c7111c065400f803a001414380cb00c6167c0e4802d03fa0d5400780e10d9e1bfa070c6ad06aa036c165800f02ba1ed4096813904ad018e002806301b2078418e835304d5018e002897d0346032c14380e1014600b40fe810f07420d5403185f104aa0d8c18686150dfe136c27284ed0da207dc00a824680c725f40d183550d8a0664031882d10661e2c3a5813b01b604b209dc1cb02d6064c172811f065605ec11580b50189018e4be81a30d8a1b6c2f580c300c5) (ReplayFast.packedGroup 6 0x3404181dd000e0bfa00bc005025e023400380bf00d10036002800d011e001c11980b901890036002801d03421334010808f0285000e0018f290009000e00d80031a861f742d584af0032001426680250d2a003c02a805d0d9a00ac08f819303a601640ac804b0866006c6a187db1aea00b40068f3903dd003600b801a8007001400e81a1014a13347438173028a1a5400c800300ba091c36681d3001a0562002c005003a012200dc005003a006c024c20904b5006e00e801b141a05c2023c1470091006e266801a806b0aac16582d300220364007800700be04e200dc01b006a00940238044806b04cc0078047008a006477f811f02ee37943ee8034808f034c25a80510eb6120c476402b9a861f746f28175016a01c2002c14f000a00b412d4005800a001c008802b01b2009c15e800100de013a015c005000e04240004005800a03d404d4005800a12e409e806b003a01d47c9811f00d90016002809b009a03640238101020600ac0ea8110805700fc0a485dd00c200fc0f587132096015c015805a807f15cc188400580d600740028063007e048c036d1a102e1018e002806b023e00fe06c831d1e550016035808102e600740d080db0112013403f84b9000a03d405c8094800b00740408173027a001402281a100c600fc036819506aa04ec2a28f9303960b9408f816480db08cc89b4063803a06840f6802104660312002c08102e625f400e808102e604ec04980d9000a01ac048801d023e048c77f8170800b022c04d814f0d2a006400280c300c603b40364093803a00640d081cb0d2a000c1234091863a08c478e408b80320042040c14f02fa096a03dc58903c90186161806080e704440c1856703c900ee157803a8093012425540719ace019433c838700c501b6086811301b60602034c19901e101962578d6280b3016411d40038032000a031c01905e9018600c830480bb00640e6405b80320c4a02cc0190599015e1e880ca80a30e44065404f8b82032a026c0930195012e2d880ca80930ebc06540478992032a021c01d0355010600e81b8807708dc0ec40358a1e06cc06540198082014401a82a5000e006402081030785006600c80410076060200cc0190ae60124003403f830a00fa00cc0350086044402084fb008e013c27486c911061bb43ec8019089e361423c8180808f038401a811109f610243ec805a80870144020c007008200d40058047018202ec07c80430126084c27d82f1036202c2020c04701760c04023860d0176001c071820300822204024829903da389c12d4047806a035401a8153033a011c0c54049811e0c42023c5dd008e15cc01a815509f60c1c0e386cb0dbe0a72023c035049100fe0c3818904dd00d60038035009a040416b403585a600fc024804b04fa00d4023833d031e003a01ac42b007e097402581f5006a13ec02d8405047a094a025c049085600fc01a80cb0082015c10c805901f6071401a805b0095016602080cb09f606dc376805b009d015e02082e303e604b2024c42b007e097402480410436221c0ea404989f60bc418c403f8c1a080c1698035085613ec01f8283009203ec073851d05b6028a024c03f00ae10ac29782d309d200d4051805904c2019201fc049007e13ac02b804705a600d4215852500b60164051405b8d3a361202cc04104fa123202bc0531c4d0126024803f800e0b4c01a842b01ee040401f8e1d014500fe283803f080d012627582d3006a10ac024804104fa12341e180a28093015c275860d05a600d421584fb009203ec0d3811901662a24034874101450126275842b0092149202bc4eb09c2139c27d842b015202bc2928049008100d6165803500ae0eb411285b10d5e0b8c020827d20cd00d68a383b709f6118c33686cb02c61a1c027800701160404048887d04c213ec027804102da0b44163824b006a1d0c19240578856080c27d8269008e0322029c101000d014607a8006809b0414003404781ee001a022c01d008e068c0e1816b009a07f40e0822900b23f4c72584b5008a0572023c05100a6070c71684a303b601340234053809a128c0ed8053008f011c0f0405380a201340fe81a908710146065801d00a604dc25c805103c204ac0e18443009a07f406f82b3022a18540b74053803a01440f0812b009a016402881e10886069428c84d90196007405b815d0962116c09581c3009a07f428080df091a108c30a839f0d4e04fc10a40518946076c023804d8e0e00740d181c302d601347bf8136809b01441d581e1003a1c1c0b581c1009a35d43ed851508620214007404d8e0e0132028c0cb003a1c1c0b584b50f1a1f6c6ba804d83463ce40e1404783fa1864023819f0099011e00e8047200604da023c04703f9013615981c2808f1b1c1ec8062808b01340654037846a0052018c03102f603a4149402f85a60d5c15140258d2a181c18d40238996032a00fc1d305b204d200ac135053e0b7a003c00702ce0202003c023057a001c44d8015003e099c01b804705ee052c0178045025a0cdc2b38025069e0ef404c8051082a0ad439787330f461c743dd838b071201cc21a85610c410116003802f04ce0114040402f802a011c040801f00a6003c2f582ab045609443bb8813059600bc06c4053803e177415e8007008e008c17b8015025a087c18283bd03e2081c0654047808e)) (q (ReplayFast.packedGroup 5 0xb9441d849303350016002800100160d54003400b800a00040048003008a1b140ad8085001e006c22d81730082010c09884fd095e350c2e79129105e1f6c3ee87df024a04842f785ed0cf219ec3c581fb1bca066c0bc82e5013a033419540098002000c02288631e720d1c33c87510e76066a003c15b0051000608f8005000204bc0948153003a06840028007004605dc3a28d751c723ce478e8173027605141aa817f0d5a0ac427380468003006c08f8065070e001c002813900ee001400381390001001e004800d001e10cc005809b000e030c004800b001a003c21980050136001c0088017011e004c06240118012002c006800f0866006c2588d430fba16ac00280550136001c3f08815099a03642cf80110286009400980cf029217ac2b9864f0c2a00546a3814700420344086801905450056006800505fa1adc78a86af03c9004e00284cd02860024005800d001e10cc00d84b11a861f742d580550136001c1198021028e1b642e740118012002c006800f0866006c2588d430fba16ac00280550136001c0a987df140a1334035815f00fa021c07583c700560e7c25586af0d5600ea003c003008a001400385f101ea023c0818255007e0ab2006c0090016006c6a187dd0b56001426684b102a6015404d800d01b200440af816101ea004c00a80330a620c4440f40138012001404d801101ea0584005801b1a861f6c3c584b1000601143629129105e17ac33c82ed0335004600d84b1001a03640048d430fba16ac00280550016133400381430022009401080d701863e22008c2330172007c06782dd00f10036002808f000e0422005c003008a00d400240098012004400480530135002604d8005003a054c0d084cd001a0364009815f02c2002400a85310a760c44005881f00c2029a00ac01505d200f401840158326002c14085dd002900260018005099a00740228153001a036404d801302be00240d0802703a203ac07a802b005a065c0b981d31d1a029404286ad03ca12ac3898030805b16342ca80308057119427184e701560082013c16102be03640a984cd0326059401b86990282207c2328027004208cc05c8148804f058401c80328027003406c8007002600960e88a0a80270014266801d0286001c004800d01b206840108233017203440a480cf021a074c0098019804e196c2c781e480270804151802f00f5002600980070011004e03e8004801300140a3800d01b2026c00e8003008a054c266800900ce065c0b98e8d014a1ab410284aa8013001400e8147001a03640a981a1099a0804009800901ae030c15c80dd021a1634228807313d20792006c005002e) (ReplayFast.packedGroup 0 0x1c1c0028003001200040f74003800a007409d80018002000c02285451e3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26648 : (runProg 6 (evenMask 217) (s26648,get4 s26648 0) p26648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h29 h30 h46 h64 h72 h78 h87 h90 h91 h92 h93 h102 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s26648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1004,Z5471,Z1004,Z1004⟩,⟨(R u102 Z1990 102),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,Z2771⟩,⟨⟨(R u72 Z174 72),Z4232,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u87 Z1180 87),Z5962,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2212 43),(R Z7375 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R u72 Z396 72),Z4688,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R (R u90 Z1355 90) u92 92),(R Z6494 u92 92),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7663,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5199,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6820 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2588 49),Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1036 u92 92),Z5754,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2043,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2043,Z2043⟩,Z2816⟩,⟨⟨(R u1 Z207 1),Z4312,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1196 87),Z6110,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2236 107),(R (R Z7410 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2999⟩,⟨⟨(R u14 Z466 14),Z4927,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R Z1439 u26 26) u60 60),(R Z6570 u30 30),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u49 Z2490 49),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3359⟩,⟨⟨Z813,Z5273,Z813,Z813⟩,⟨(R u43 Z1789 43),(R Z6908 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2649 u60 60),Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1099,Z5781,Z1099,Z1099⟩,⟨(R u72 Z2082 72),(R Z7327 u16 16),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2846⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4563,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨(R u87 Z1228 87),Z6222,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2272 107),(R (R Z7478 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3105⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4957,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1578 27),Z6682,(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u113 Z2514 113),Z3434⟩,⟨⟨(R Z904 u26 26),Z5309,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1856,(R Z6962 u30 30),Z1856,Z1856⟩,(R u124 Z2671 124),Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1134,Z5843,Z1134,Z1134⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7348 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2885⟩,⟨⟨(R u87 Z346 87),Z4598,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u72 Z1246 72),(R (R Z6346 u64 64) u128 128),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u109 Z2321 109),(R (R Z7588 u30 30) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3202⟩,⟨⟨Z602,Z5028,Z602,Z602⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6767 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2530 49),Z3496⟩,⟨⟨(R Z986 u91 91),Z5384,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u45 Z1905 45),(R Z7086 u30 30),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2719 113),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1008,Z5479,Z1008,Z1008⟩,⟨(R u102 Z1994 102),(R (R Z7247 u64 64) u128 128),(R u102 Z1994 102),(R u102 Z1994 102)⟩,Z2775⟩,⟨⟨(R u72 Z179 72),Z4246,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u87 Z1184 87),Z5986,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2219 43),(R Z7384 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u72 Z400 72),Z4694,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u27 Z1361 27),Z6514,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7686 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3319⟩,⟨⟨Z753,Z5206,Z753,Z753⟩,⟨(R Z1753 u38 38),(R Z6843 u92 92),(R Z1753 u38 38),(R Z1753 u38 38)⟩,(R u113 Z2602 113),Z3587⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1041 u92 92),Z5759,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2048,(R (R Z7310 u16 16) u92 92),Z2048,Z2048⟩,Z2821⟩,⟨⟨(R u65 Z227 65),Z4344,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1200 87),Z6138,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2240 107),Z7429,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨(R u90 Z488 90),Z4932,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),(R Z6590 u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u49 Z2496 49),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3378⟩,⟨⟨(R u72 Z823 72),Z5283,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u43 Z1804 43),(R Z6920 u16 16),(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R Z2653 u60 60),Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4060,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,Z5788,Z1107,Z1107⟩,⟨(R u102 Z2087 102),(R Z7332 u16 16),(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2853⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4567,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1232 87),(R (R Z6258 u16 16) u30 30),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7507,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 Z551 107),Z4964,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 (R u27 Z1585 27) 29),Z6702,(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,(R u113 Z2518 113),Z3454⟩,⟨⟨(R Z908 u26 26),Z5321,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1863,(R Z7003 u30 30),Z1863,Z1863⟩,Z2677,Z3719⟩⟩,⟨⟨⟨Z139,Z4118,Z139,Z139⟩,⟨Z1139,Z5853,Z1139,Z1139⟩,⟨Z2169,(R (R Z7354 u16 16) u92 92),Z2169,Z2169⟩,(R Z2891 u128 128)⟩,⟨⟨(R u72 Z383 72),Z4620,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 (R u27 Z1267 27) 29),Z6370,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u109 Z2325 109),(R Z7601 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z616 u92 92),Z5042,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1653,(R Z6773 u16 16),Z1653,Z1653⟩,(R u113 Z2550 113),Z3505⟩,⟨⟨Z992,Z5406,Z992,Z992⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z7140 u30 30),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z2731,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1019,Z5495,Z1019,Z1019⟩,⟨Z2000,(R Z7293 u16 16),Z2000,Z2000⟩,(R u102 Z2780 102)⟩,⟨⟨(R u72 Z185 72),Z4254,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u87 Z1188 87),Z6002,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2226 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u72 Z404 72),Z4706,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R u27 Z1367 27),(R (R Z6534 u30 30) u92 92),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3325⟩,⟨⟨Z774,Z5217,Z774,Z774⟩,⟨(R u102 Z1768 102),(R Z6850 u30 30),(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R u113 Z2613 113),Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1065 u23 23),Z5770,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2057,(R Z7316 u16 16),Z2057,Z2057⟩,(R u87 Z2831 87)⟩,⟨⟨(R u65 Z239 65),Z4354,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1216,Z6178,Z1216,Z1216⟩,⟨(R u43 Z2244 43),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z500,Z4937,Z500,Z500⟩,⟨(R u90 Z1558 90),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u113 Z2506 113),(R Z7791 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3388⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5298,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1827 107),(R Z6925 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u124 Z2662 124),Z3665⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4082,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1117 u30 30),Z5806,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u102 (R u72 Z2091 72) 102),(R Z7337 u16 16),(R u102 (R u72 Z2091 72) 102),(R u102 (R u72 Z2091 72) 102)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z4571,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u87 Z1236 87),(R Z6310 u92 92),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u45 Z2307 45),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z579,Z5015,Z579,Z579⟩,⟨(R u87 Z1607 87),(R Z6722 u30 30),(R u87 Z1607 87),(R u87 Z1607 87)⟩,Z2522,Z3462⟩,⟨⟨(R u90 Z926 90),Z5326,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1884,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1884,Z1884⟩,(R u49 Z2688 49),Z3735⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4194,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1144,Z5859,Z1144,Z1144⟩,⟨(R Z2177 u46 46),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z2177 u46 46),(R Z2177 u46 46)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u72 Z388 72),Z4666,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u90 Z1340 90),Z6386,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u109 Z2356 109),(R Z7647 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5047,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1672 u92 92),(R Z6784 u30 30),(R Z1672 u92 92),(R Z1672 u92 92)⟩,(R u113 Z2554 113),Z3521⟩,⟨⟨Z996,Z5411,Z996,Z996⟩,⟨(R u102 Z1979 102),(R Z7174 u16 16),(R u102 Z1979 102),(R u102 Z1979 102)⟩,Z2749,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,Z5501,Z1027,Z1027⟩,⟨Z2012,(R (R Z7298 u16 16) u30 30),Z2012,Z2012⟩,Z2795⟩,⟨⟨(R u1 Z195 1),Z4290,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1192 87),Z6022,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2230 107),Z7399,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 (R u90 Z2987 90) 124)⟩,⟨⟨(R u65 Z437 65),Z4730,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1418 27),(R Z6558 u92 92),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨Z2483,(R Z7771 u30 30),Z2483,Z2483⟩,Z3351⟩,⟨⟨Z809,Z5268,Z809,Z809⟩,⟨(R u102 Z1774 102),(R (R Z6862 u64 64) u128 128),(R u102 Z1774 102),(R u102 Z1774 102)⟩,Z2626,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1093 u93 93),Z5775,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u102 Z2076 102),(R Z7321 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2840⟩,⟨⟨(R u72 Z276 72),Z4366,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R Z1224 u8 8) u23 23),Z6202,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R u43 Z2251 43),(R Z7457 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩,⟨⟨Z512,Z4948,Z512,Z512⟩,⟨Z1572,(R (R Z6628 u64 64) u128 128),Z1572,Z1572⟩,⟨(R u113 Z2510 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5303,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1841,(R Z6937 u30 30),Z1841,Z1841⟩,Z2667,Z3691⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4096,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1128,Z5816,Z1128,Z1128⟩,⟨Z2102,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2102,Z2102⟩,Z2872⟩,⟨⟨(R u72 Z333 72),Z4582,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u72 Z1241 72),Z6330,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2315 109),(R Z7536 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R Z588 u16 16),Z5020,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1625,(R Z6748 u16 16),Z1625,Z1625⟩,(R u49 Z2526 49),Z3488⟩,⟨⟨Z936,Z5377,Z936,Z936⟩,⟨Z1888,(R Z7055 u16 16),Z1888,Z1888⟩,(R u113 Z2712 113),Z3756⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4215,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1175 87),Z5868,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2204,(R (R Z7366 u16 16) u30 30),Z2204,Z2204⟩,Z2946⟩,⟨⟨(R u72 Z392 72),Z4676,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u90 Z1351 90),(R (R Z6446 u64 64) u128 128),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 Z2361 109),(R Z7655 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3237⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z5053,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z6796 u92 92),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,(R u113 Z2558 113),Z3545⟩,⟨⟨Z1000,Z5466,Z1000,Z1000⟩,⟨(R u102 Z1986 102),(R (R Z7178 u16 16) u92 92),(R u102 Z1986 102),(R u102 Z1986 102)⟩,(R u102 Z2763 102),Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1005,Z5472,Z1005,Z1005⟩,⟨(R u102 Z1991 102),(R Z7193 u30 30),(R u102 Z1991 102),(R u102 Z1991 102)⟩,(R u102 Z2772 102)⟩,⟨⟨Z175,Z4234,Z175,Z175⟩,⟨(R u87 Z1181 87),(R Z5966 u16 16),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2213 43),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u72 Z397 72),Z4690,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R (R u90 Z1356 90) u92 92),(R Z6498 u30 30),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7666 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3263⟩,⟨⟨(R Z749 u16 16),Z5202,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6824,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2590 49),Z3575⟩⟩,⟨⟨⟨Z35,Z3849,Z35,Z35⟩,⟨(R Z1037 u92 92),Z5755,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2044,(R Z7307 u16 16),Z2044,Z2044⟩,(R u87 Z2817 87)⟩,⟨⟨(R u1 Z213 1),Z4329,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1197 87),Z6114,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2237 107),(R Z7414 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u43 (R u27 Z3015 27) 43)⟩,⟨⟨(R u14 Z472 14),Z4928,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u29 Z1477 29),(R Z6574 u30 30),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2491 49),(R Z7782 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3372⟩,⟨⟨(R u72 Z820 72),Z5275,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u43 Z1792 43),(R Z6917 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R Z2650 u60 60),Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,Z5782,Z1101,Z1101⟩,⟨(R u72 Z2084 72),(R Z7328 u16 16),(R u72 Z2084 72),(R u72 Z2084 72)⟩,Z2847⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4564,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R u87 Z1229 87),(R (R Z6230 u64 64) u128 128),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2273 107),(R Z7492 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z542 107),Z4960,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1579 27),(R (R Z6686 u64 64) u128 128),(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u113 Z2515 113),Z3439⟩,⟨⟨(R Z905 u26 26),Z5312,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1858,(R Z6973 u30 30),Z1858,Z1858⟩,(R u124 Z2672 124),Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4108,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1135,Z5845,Z1135,Z1135⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7351 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u72 Z380 72),Z4600,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u72 Z1247 72),Z6358,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2322 109),(R Z7598 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z612 u92 92),Z5036,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6768 u16 16),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2531 49),Z3498⟩,⟨⟨Z989,Z5399,Z989,Z989⟩,⟨(R Z1913 u38 38),(R Z7098 u30 30),(R Z1913 u38 38),(R Z1913 u38 38)⟩,(R u113 Z2720 113),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1009,Z5480,Z1009,Z1009⟩,⟨(R u102 Z1995 102),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R u102 Z2776 102)⟩,⟨⟨(R u72 Z180 72),Z4248,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u87 Z1185 87),(R Z5990 u92 92),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2223 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 (R u90 Z2976 90) 124)⟩,⟨⟨(R u72 Z401 72),Z4696,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u27 Z1362 27),Z6522,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3321⟩,⟨⟨Z756,Z5207,Z756,Z756⟩,⟨(R Z1754 u38 38),(R (R (R Z6847 u64 64) u92 92) u128 128),(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R u113 Z2603 113),Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,Z5760,Z1042,Z1042⟩,⟨Z2049,(R (R Z7311 u16 16) u30 30),Z2049,Z2049⟩,(R u87 Z2822 87)⟩,⟨⟨(R u65 Z231 65),Z4348,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1201,Z6158,Z1201,Z1201⟩,⟨(R u107 Z2241 107),(R (R Z7433 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z489,Z4933,Z489,Z489⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),(R Z6594 u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u49 Z2497 49),(R Z7787 u30 30),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3382⟩,⟨⟨(R Z826 u78 78),Z5284,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1815 107),(R Z6921 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2654 u60 60),Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4062,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z5796,Z1108,Z1108⟩,⟨(R u102 (R u72 Z2088 72) 102),(R (R Z7333 u16 16) u92 92),(R u102 (R u72 Z2088 72) 102),(R u102 (R u72 Z2088 72) 102)⟩,Z2856⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4568,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 (R u72 Z1233 72) 87),(R (R Z6260 u16 16) u30 30),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨(R u107 Z2277 107),(R (R Z7511 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 Z556 107),Z4965,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1588 29),(R (R Z6706 u64 64) u128 128),(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u113 Z2519 113),Z3456⟩,⟨⟨(R u90 Z920 90),Z5322,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1875,(R Z7004 u30 30),Z1875,Z1875⟩,Z2681,Z3721⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,⟨Z1140,Z5855,Z1140,Z1140⟩,⟨Z2171,(R (R Z7356 u16 16) u92 92),Z2171,Z2171⟩,(R Z2892 u128 128)⟩,⟨⟨(R u72 Z384 72),Z4650,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R (R Z1306 u91 91) u93 93),Z6374,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u109 Z2326 109),(R Z7602 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3209⟩,⟨⟨(R Z617 u92 92),Z5043,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1654,(R Z6774 u16 16),Z1654,Z1654⟩,(R u113 Z2551 113),Z3506⟩,⟨⟨Z993,Z5407,Z993,Z993⟩,⟨(R u109 Z1931 109),(R Z7141 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2734,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1021,Z5497,Z1021,Z1021⟩,⟨Z2002,(R Z7294 u16 16),Z2002,Z2002⟩,Z2782⟩,⟨⟨(R u72 Z186 72),Z4256,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u87 Z1189 87),Z6010,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2227 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u72 Z405 72),Z4708,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u27 Z1372 27),(R Z6538 u92 92),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z7762 u64 64) u92 92) u128 128),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3328⟩,⟨⟨Z775,Z5218,Z775,Z775⟩,⟨(R u102 Z1769 102),(R Z6851 u30 30),(R u102 Z1769 102),(R u102 Z1769 102)⟩,(R u113 Z2614 113),Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1071 87),Z5772,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2066,(R Z7318 u16 16),Z2066,Z2066⟩,(R u87 Z2832 87)⟩,⟨⟨Z244,Z4356,Z244,Z244⟩,⟨Z1219,Z6190,Z1219,Z1219⟩,⟨(R u43 Z2246 43),(R Z7454 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u90 Z501 90),Z4942,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1560,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1560,Z1560⟩,⟨(R u113 Z2507 113),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3390⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5299,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1828 107),(R Z6928 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u124 Z2663 124),Z3680⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4083,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1124,Z5807,Z1124,Z1124⟩,⟨(R u72 Z2093 72),(R Z7338 u16 16),(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R Z2866 u64 64)⟩,⟨⟨(R u72 Z330 72),Z4572,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u87 (R u72 Z1237 72) 87),(R Z6314 u30 30),(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨(R u45 Z2309 45),(R Z7532 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3153 u93 93)⟩,⟨⟨Z585,Z5016,Z585,Z585⟩,⟨Z1608,Z6724,Z1608,Z1608⟩,(R u49 Z2523 49),Z3463⟩,⟨⟨(R u90 Z927 90),Z5373,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1885,(R (R Z7015 u64 64) u128 128),Z1885,Z1885⟩,(R u49 Z2694 49),Z3737⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4196,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1145,Z5862,Z1145,Z1145⟩,⟨(R Z2178 u46 46),(R (R Z7363 u16 16) u30 30),(R Z2178 u46 46),(R Z2178 u46 46)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u72 Z389 72),Z4668,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u90 Z1341 90),Z6390,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z7648 u92 92),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z5049,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1673 u92 92) u128 128),Z6786,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,(R u113 Z2555 113),Z3524⟩,⟨⟨Z997,Z5414,Z997,Z997⟩,⟨(R u102 Z1981 102),(R Z7175 u16 16),(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R Z2757 u38 38),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3842,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1028,Z5502,Z1028,Z1028⟩,⟨Z2017,(R Z7302 u16 16),Z2017,Z2017⟩,(R Z2810 u23 23)⟩,⟨⟨(R u1 Z200 1),Z4292,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1193 87),(R (R Z6026 u64 64) u128 128),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2232 107),(R Z7401 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 (R u90 Z2988 90) 124)⟩,⟨⟨(R u65 Z440 65),Z4732,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1419 27),(R Z6562 u92 92),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R Z2484 u128 128),(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3352⟩,⟨⟨Z810,Z5270,Z810,Z810⟩,⟨(R u102 Z1775 102),(R (R Z6873 u64 64) u128 128),(R u102 Z1775 102),(R u102 Z1775 102)⟩,Z2628,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,Z5777,Z1095,Z1095⟩,⟨(R u102 Z2077 102),(R (R Z7322 u16 16) u92 92),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z2841⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4368,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨(R (R Z1225 u8 8) u23 23),Z6206,(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u107 Z2269 107),(R Z7458 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨(R u43 Z519 43),Z4950,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u29 (R u27 Z1573 27) 29),Z6634,(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,⟨(R u113 Z2511 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3420⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5305,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1849,Z6939,Z1849,Z1849⟩,(R u124 Z2668 124),Z3696⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4098,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1130,Z5839,Z1130,Z1130⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7343 u16 16) u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2878⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z4584,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1242,Z6334,Z1242,Z1242⟩,⟨(R u109 Z2316 109),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R Z590 u16 16),Z5023,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1630,(R Z6764 u16 16),Z1630,Z1630⟩,(R u49 Z2527 49),Z3489⟩,⟨⟨(R Z959 u23 23),Z5378,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1889,(R Z7056 u16 16),Z1889,Z1889⟩,(R u113 Z2713 113),Z3758⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4216,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1177 87),Z5871,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2205,(R (R Z7368 u16 16) u30 30),Z2205,Z2205⟩,Z2952⟩,⟨⟨(R u72 Z393 72),Z4678,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u90 Z1352 90),(R Z6458 u30 30),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7656 u30 30),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z5056,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨Z1678,Z6801,Z1678,Z1678⟩,Z2575,Z3546⟩,⟨⟨Z1001,Z5467,Z1001,Z1001⟩,⟨(R u102 Z1987 102),(R (R Z7179 u16 16) u30 30),(R u102 Z1987 102),(R u102 Z1987 102)⟩,Z2764,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1006,Z5476,Z1006,Z1006⟩,⟨(R u102 Z1992 102),(R Z7206 u30 30),(R u102 Z1992 102),(R u102 Z1992 102)⟩,Z2773⟩,⟨⟨Z177,Z4236,Z177,Z177⟩,⟨(R u87 Z1182 87),Z5970,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2214 43),(R Z7379 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z2972 u26 26) u60 60)⟩,⟨⟨(R u72 Z398 72),Z4692,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R (R u90 Z1357 90) u92 92),Z6502,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7677 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3317⟩,⟨⟨Z751,Z5203,Z751,Z751⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6828 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2591 49),Z3583⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,Z5756,Z1038,Z1038⟩,⟨Z2046,(R Z7308 u16 16),Z2046,Z2046⟩,Z2818⟩,⟨⟨(R u65 Z225 65),Z4330,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1198 87),Z6126,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2238 107),(R Z7424 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u14 Z477 14),Z4930,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1484 29),(R Z6582 u30 30),(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u49 Z2493 49),(R Z7783 u30 30),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3373⟩,⟨⟨(R u72 Z821 72),Z5276,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u43 Z1801 43),(R Z6918 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2651,Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4054,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1102,Z5784,Z1102,Z1102⟩,⟨(R u72 Z2085 72),(R Z7330 u16 16),(R u72 Z2085 72),(R u72 Z2085 72)⟩,Z2850⟩,⟨⟨(R u102 Z292 102),Z4565,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u87 (R u72 Z1230 72) 87),(R Z6245 u16 16),(R u87 (R u72 Z1230 72) 87),(R u87 (R u72 Z1230 72) 87)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7502 u92 92),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u107 Z545 107),Z4961,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1582,Z6690,Z1582,Z1582⟩,(R u113 Z2516 113),Z3451⟩,⟨⟨Z906,Z5317,Z906,Z906⟩,⟨Z1859,(R (R Z6992 u30 30) u92 92),Z1859,Z1859⟩,Z2673,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1136,Z5848,Z1136,Z1136⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2889⟩,⟨⟨(R u72 Z381 72),Z4604,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1254,(R Z6362 u92 92),Z1254,Z1254⟩,⟨(R u109 Z2323 109),(R Z7599 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z614 u92 92),Z5040,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6769 u16 16) u92 92),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2532 49),Z3500⟩,⟨⟨Z990,Z5403,Z990,Z990⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7137 u30 30),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u113 Z2725 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,Z5493,Z1016,Z1016⟩,⟨Z1996,(R (R (R Z7264 u30 30) u64 64) u128 128),Z1996,Z1996⟩,(R u102 Z2777 102)⟩,⟨⟨Z181,Z4250,Z181,Z181⟩,⟨(R u87 Z1186 87),(R Z5994 u30 30),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2224 43),(R Z7388 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u72 Z402 72),Z4702,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u27 Z1364 27),Z6526,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2435,(R (R Z7726 u64 64) u128 128),Z2435,Z2435⟩,Z3322⟩,⟨⟨Z772,Z5212,Z772,Z772⟩,⟨Z1755,(R Z6848 u30 30),Z1755,Z1755⟩,(R u113 Z2604 113),Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1050 29),Z5768,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2054,(R Z7314 u16 16),Z2054,Z2054⟩,(R u87 Z2823 87)⟩,⟨⟨(R u65 Z232 65),Z4350,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1212,(R (R Z6166 u64 64) u128 128),Z1212,Z1212⟩,⟨Z2242,(R (R Z7444 u30 30) u92 92),Z2242,Z2242⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u90 Z495 90),Z4935,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u29 (R Z1492 u13 13) 29),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u49 Z2500 49),(R Z7788 u30 30),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3384⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5292,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1818 107),(R (R Z6922 u16 16) u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u124 Z2659 124),Z3656⟩⟩,⟨⟨⟨Z87,Z4064,Z87,Z87⟩,⟨Z1111,Z5803,Z1111,Z1111⟩,⟨(R u102 Z2089 102),(R (R Z7334 u16 16) u30 30),(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z2859⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z4569,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u87 Z1234 87),Z6294,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7522 u30 30) u92 92),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z559 u91 91),Z5012,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1591 27),(R (R Z6710 u64 64) u128 128),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2520 113),Z3458⟩,⟨⟨(R u90 Z923 90),Z5323,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1879,(R Z7005 u30 30),Z1879,Z1879⟩,(R u49 Z2682 49),Z3722⟩⟩,⟨⟨⟨Z149,Z4190,Z149,Z149⟩,⟨Z1142,Z5856,Z1142,Z1142⟩,⟨Z2175,(R (R Z7357 u16 16) u92 92),Z2175,Z2175⟩,Z2893⟩,⟨⟨(R u72 Z386 72),Z4652,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u90 Z1338 90),Z6378,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u109 Z2327 109),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u109 Z657 109),Z5045,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1659,(R Z6777 u16 16),Z1659,Z1659⟩,(R u113 Z2552 113),Z3517⟩,⟨⟨Z994,Z5408,Z994,Z994⟩,⟨(R u102 Z1975 102),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2736,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1022,Z5498,Z1022,Z1022⟩,⟨Z2006,(R Z7295 u16 16),Z2006,Z2006⟩,Z2787⟩,⟨⟨Z187,Z4274,Z187,Z187⟩,⟨(R u87 Z1190 87),Z6014,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2228 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 (R u90 Z2985 90) 124)⟩,⟨⟨(R u1 Z414 1),Z4718,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1373 27),(R Z6542 u92 92),(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z7769 u30 30),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3337⟩,⟨⟨Z776,Z5220,Z776,Z776⟩,⟨(R u102 Z1770 102),(R Z6853 u30 30),(R u102 Z1770 102),(R u102 Z1770 102)⟩,(R u113 Z2616 113),Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1072 87),Z5773,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R (R Z2071 u8 8) u38 38),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z2071 u8 8) u38 38),(R (R Z2071 u8 8) u38 38)⟩,(R u87 Z2833 87)⟩,⟨⟨Z247,Z4362,Z247,Z247⟩,⟨(R (R Z1222 u8 8) u23 23),(R Z6194 u92 92),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u43 Z2247 43),(R Z7455 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u90 Z505 90),Z4946,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1563 90),Z6618,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u113 Z2508 113),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3403⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5301,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,(R Z6930 u16 16),Z1833,Z1833⟩,Z2664,Z3684⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4084,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1126,Z5809,Z1126,Z1126⟩,⟨(R u72 Z2094 72),(R Z7339 u16 16),(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z2867⟩,⟨⟨(R u72 Z331 72),Z4574,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u72 Z1239 72),Z6318,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R Z7533 u30 30),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,Z3158⟩,⟨⟨(R Z586 u16 16),Z5017,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u87 Z1618 87),(R Z6732 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u49 Z2524 49),Z3465⟩,⟨⟨(R u90 Z929 90),Z5375,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1886,(R (R Z7026 u64 64) u128 128),Z1886,Z1886⟩,(R u49 Z2700 49),Z3739⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4213,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1146,Z5864,Z1146,Z1146⟩,⟨Z2202,(R (R Z7364 u16 16) u30 30),Z2202,Z2202⟩,(R u113 Z2934 113)⟩,⟨⟨(R u72 Z390 72),Z4672,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u90 Z1342 90),Z6394,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 Z2358 109),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z5050,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1675 u128 128),(R (R Z6792 u64 64) u128 128),(R Z1675 u128 128),(R Z1675 u128 128)⟩,(R u113 Z2556 113),Z3525⟩,⟨⟨Z998,Z5417,Z998,Z998⟩,⟨(R u102 Z1982 102),(R Z7176 u16 16),(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R Z2759 u38 38),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3843,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1031,Z5505,Z1031,Z1031⟩,⟨Z2021,(R Z7303 u16 16),Z2021,Z2021⟩,(R Z2813 u23 23)⟩,⟨⟨(R u1 Z201 1),Z4294,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1194 87),(R Z6066 u30 30),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2233 107),(R Z7402 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u65 Z449 65),Z4921,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 Z1421 27),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R Z2485 u128 128),(R Z7776 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3353⟩,⟨⟨(R u72 Z811 72),Z5271,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1781,(R Z6892 u30 30),Z1781,Z1781⟩,Z2635,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1096,Z5778,Z1096,Z1096⟩,⟨(R u102 Z2078 102),(R (R Z7323 u16 16) u30 30),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2843⟩,⟨⟨(R u102 Z283 102),Z4556,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R Z1226 u8 8) u23 23),Z6214,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u107 Z2270 107),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4951,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u29 Z1575 29),(R (R Z6650 u64 64) u128 128),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2512 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3432⟩,⟨⟨Z883,Z5306,Z883,Z883⟩,⟨Z1850,(R Z6950 u30 30),Z1850,Z1850⟩,(R u124 Z2669 124),Z3707⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4100,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,Z5841,Z1131,Z1131⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7344 u16 16) u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2879⟩,⟨⟨(R u72 Z335 72),Z4586,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u72 Z1243 72),Z6338,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2317 109),(R (R Z7560 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R Z591 u16 16),Z5024,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6765 u16 16),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u49 Z2528 49),Z3491⟩,⟨⟨(R u87 Z968 87),Z5380,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1890,(R (R Z7059 u16 16) u30 30),Z1890,Z1890⟩,(R u113 Z2714 113),Z3759⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4220,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u87 Z1178 87),Z5899,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2206,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2206,Z2206⟩,Z2963⟩,⟨⟨(R u72 Z394 72),Z4680,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u90 Z1353 90),Z6461,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7657 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z724,Z5193,Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6809 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2576 49),Z3547⟩,⟨⟨Z1002,Z5468,Z1002,Z1002⟩,⟨(R u102 Z1988 102),(R Z7180 u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,(R u102 Z2768 102),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3816,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1007,Z5477,Z1007,Z1007⟩,⟨(R u102 Z1993 102),(R Z7218 u30 30),(R u102 Z1993 102),(R u102 Z1993 102)⟩,(R u102 Z2774 102)⟩,⟨⟨(R u72 Z178 72),Z4240,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u87 Z1183 87),Z5974,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2216 43),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u124 Z2973 124)⟩,⟨⟨(R u72 Z399 72),Z4693,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R (R u90 Z1359 90) u92 92),Z6506,(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7681 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3318⟩,⟨⟨Z752,Z5204,Z752,Z752⟩,⟨Z1731,(R (R Z6839 u30 30) u92 92),Z1731,Z1731⟩,Z2600,Z3585⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1040 u92 92),Z5757,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2047,(R Z7309 u16 16),Z2047,Z2047⟩,(R u87 Z2820 87)⟩,⟨⟨(R u65 Z226 65),Z4332,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1199 87),(R Z6134 u30 30),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2239 107),(R Z7425 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R Z483 u26 26),Z4931,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),(R Z6586 u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u49 Z2495 49),(R Z7784 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3375⟩,⟨⟨Z822,Z5279,Z822,Z822⟩,⟨(R u43 Z1802 43),(R Z6919 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R Z2652 u60 60),Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z5785,Z1105,Z1105⟩,⟨(R u102 Z2086 102),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2852⟩,⟨⟨Z300,Z4566,Z300,Z300⟩,⟨(R u87 Z1231 87),(R Z6250 u16 16),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2275 107),(R Z7503 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u107 Z547 107),Z4962,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 (R u27 Z1584 27) 29),(R (R Z6698 u64 64) u128 128),(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,(R u113 Z2517 113),Z3452⟩,⟨⟨(R Z907 u26 26),Z5318,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1862,(R Z7002 u30 30),Z1862,Z1862⟩,(R u124 Z2674 124),Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,Z5852,Z1138,Z1138⟩,⟨Z2155,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2155,Z2155⟩,(R Z2890 u128 128)⟩,⟨⟨(R u72 Z382 72),Z4616,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u29 (R u27 Z1266 27) 29),(R Z6366 u30 30),(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R u109 Z2324 109),(R Z7600 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z615 u92 92),Z5041,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6770 u16 16) u30 30),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2549 113),Z3501⟩,⟨⟨Z991,Z5404,Z991,Z991⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7138 u30 30),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u113 Z2726 113),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,Z5494,Z1018,Z1018⟩,⟨Z1999,(R (R Z7271 u64 64) u128 128),Z1999,Z1999⟩,(R u102 Z2779 102)⟩,⟨⟨(R u72 Z184 72),Z4252,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u87 Z1187 87),Z5998,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2225 43),(R Z7390 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u72 Z403 72),Z4704,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u27 Z1365 27),(R (R Z6530 u64 64) u128 128),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7736 u30 30) u92 92),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3324⟩,⟨⟨Z773,Z5216,Z773,Z773⟩,⟨(R Z1756 u38 38),(R Z6849 u30 30),(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u113 Z2605 113),Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1051 29),Z5769,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2055,(R Z7315 u16 16),Z2055,Z2055⟩,(R u87 Z2828 87)⟩,⟨⟨(R u65 Z237 65),Z4352,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1214,Z6174,Z1214,Z1214⟩,⟨(R u43 Z2243 43),(R Z7448 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u90 Z499 90),Z4936,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1556 90),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u49 Z2505 49),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3385⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5297,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1819 107),(R (R Z6923 u16 16) u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2661,Z3660⟩⟩,⟨⟨⟨Z88,Z4081,Z88,Z88⟩,⟨Z1114,Z5805,Z1114,Z1114⟩,⟨(R u102 (R u72 Z2090 72) 102),(R Z7336 u16 16),(R u102 (R u72 Z2090 72) 102),(R u102 (R u72 Z2090 72) 102)⟩,(R Z2861 u64 64)⟩,⟨⟨(R u72 Z328 72),Z4570,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u87 (R u72 Z1235 72) 87),Z6306,(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u45 Z2306 45),(R Z7526 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z565,Z5014,Z565,Z565⟩,⟨(R u87 Z1606 87),(R Z6715 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2521 113),Z3460⟩,⟨⟨(R u90 Z924 90),Z5325,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1882,(R Z7006 u30 30),Z1882,Z1882⟩,(R u49 Z2687 49),Z3733⟩⟩,⟨⟨⟨Z161,Z4192,Z161,Z161⟩,⟨Z1143,Z5858,Z1143,Z1143⟩,⟨(R Z2176 u46 46),(R (R Z7360 u16 16) u92 92),(R Z2176 u46 46),(R Z2176 u46 46)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u72 Z387 72),Z4656,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u90 Z1339 90),Z6382,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u109 Z2328 109),(R (R Z7643 u30 30) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3211⟩,⟨⟨(R u109 Z659 109),Z5046,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1665,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1665,Z1665⟩,(R u113 Z2553 113),Z3519⟩,⟨⟨Z995,Z5410,Z995,Z995⟩,⟨(R u102 Z1976 102),(R (R Z7151 u64 64) u128 128),(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z2745,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,Z5499,Z1025,Z1025⟩,⟨Z2008,(R (R Z7297 u16 16) u92 92),Z2008,Z2008⟩,Z2793⟩,⟨⟨Z191,Z4276,Z191,Z191⟩,⟨(R u87 Z1191 87),Z6018,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2229 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z429 u13 13),Z4720,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u27 Z1385 27),(R Z6550 u92 92),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R Z2482 u128 128),(R Z7770 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3339⟩,⟨⟨(R u72 Z808 72),Z5221,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1772,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1772,Z1772⟩,(R u113 Z2617 113),Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1084 87),Z5774,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R (R Z2072 u8 8) u38 38),(R Z7320 u16 16),(R (R Z2072 u8 8) u38 38),(R (R Z2072 u8 8) u38 38)⟩,Z2834⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4364,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1223 u23 23),(R Z6198 u30 30),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2249 43),(R Z7456 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩,⟨⟨(R Z507 u78 78),Z4947,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R Z6626 u64 64) u128 128),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3415⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5302,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1837,Z1837⟩,(R u124 Z2665 124),Z3686⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4088,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1127,Z5810,Z1127,Z1127⟩,⟨(R u72 Z2095 72),(R Z7341 u16 16),(R u72 Z2095 72),(R u72 Z2095 72)⟩,Z2869⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z4576,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1240,Z6322,Z1240,Z1240⟩,⟨(R u109 Z2314 109),(R Z7534 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3163⟩,⟨⟨(R Z587 u16 16),Z5019,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z6739 u30 30),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,(R u49 Z2525 49),Z3467⟩,⟨⟨Z932,Z5376,Z932,Z932⟩,⟨Z1887,(R (R Z7030 u64 64) u128 128),Z1887,Z1887⟩,(R u113 Z2708 113),Z3741⟩⟩,⟨⟨⟨Z165,Z4214,Z165,Z165⟩,⟨Z1147,Z5865,Z1147,Z1147⟩,⟨Z2203,(R (R Z7365 u16 16) u30 30),Z2203,Z2203⟩,Z2942⟩,⟨⟨(R u72 Z391 72),Z4674,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u90 Z1350 90),(R (R Z6398 u64 64) u128 128),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7654 u30 30),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z5052,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R (R Z1676 u92 92) u128 128),Z6794,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R u113 Z2557 113),Z3528⟩,⟨⟨Z999,Z5464,Z999,Z999⟩,⟨(R u102 Z1985 102),(R Z7177 u16 16),(R u102 Z1985 102),(R u102 Z1985 102)⟩,Z2762,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3845,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,Z5508,Z1034,Z1034⟩,⟨Z2032,(R Z7304 u16 16),Z2032,Z2032⟩,Z2815⟩,⟨⟨(R u1 Z206 1),Z4296,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1195 87),Z6102,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2234 107),Z7406,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u90 Z2992 90)⟩,⟨⟨Z459,Z4922,Z459,Z459⟩,⟨Z1430,(R Z6569 u30 30),Z1430,Z1430⟩,⟨(R Z2486 u128 128),(R Z7777 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3357⟩,⟨⟨(R u72 Z812 72),Z5272,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1784,(R Z6901 u16 16),Z1784,Z1784⟩,Z2647,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,Z5779,Z1098,Z1098⟩,⟨(R u102 (R u72 Z2079 72) 102),(R Z7325 u16 16),(R u102 (R u72 Z2079 72) 102),(R u102 (R u72 Z2079 72) 102)⟩,Z2844⟩,⟨⟨(R u72 Z285 72),Z4561,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1227 u8 8),Z6218,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7467 u64 64) u128 128),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4956,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u29 Z1576 29),Z6678,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2513 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3433⟩,⟨⟨Z896,Z5308,Z896,Z896⟩,⟨Z1853,(R (R Z6958 u64 64) u128 128),Z1853,Z1853⟩,Z2670,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4102,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1133,Z5842,Z1133,Z1133⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7347 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2882⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z4588,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨(R u72 Z1244 72),Z6342,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 Z2320 109),(R Z7569 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3189⟩,⟨⟨Z596,Z5027,Z596,Z596⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6766 u16 16),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u49 Z2529 49),Z3495⟩,⟨⟨(R u87 Z969 87),Z5381,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u45 Z1904 45),(R Z7073 u30 30),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2718 113),Z3760⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4228,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u87 Z1179 87),Z5958,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u43 Z2210 43),(R Z7373 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R (R Z2968 u26 26) u60 60)⟩,⟨⟨(R u72 Z395 72),Z4686,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R (R u90 Z1354 90) u92 92),(R (R Z6490 u64 64) u128 128),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5198,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6819 u92 92),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2579 49),Z3550⟩,⟨⟨Z1003,Z5469,Z1003,Z1003⟩,⟨(R u102 Z1989 102),(R Z7183 u16 16),(R u102 Z1989 102),(R u102 Z1989 102)⟩,(R u102 Z2770 102),Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26648 ok26648)
