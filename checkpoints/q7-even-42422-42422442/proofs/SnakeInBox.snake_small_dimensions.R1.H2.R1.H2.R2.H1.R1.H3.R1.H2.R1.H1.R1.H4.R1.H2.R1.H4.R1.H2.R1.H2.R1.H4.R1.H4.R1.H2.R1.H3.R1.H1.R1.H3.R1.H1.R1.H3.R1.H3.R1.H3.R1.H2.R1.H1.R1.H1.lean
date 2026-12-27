import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s34234 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326251) (lf 140750106181670) (lf 90117)) (node (lf 999886538786652302) (lf 6641539514444890226704) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557187765) (lf 9371873825534146887724) (lf 106115557187765) (lf 106115557187765)) (node (lf 1153045214564942032) (lf 129751768203276) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 79791760533807327459983364) (lf 3342691) (lf 1098979476094484530) (lf 79791760533807327459983364)) (node (lf 101716705222793) (lf 92369177608216) (lf 101716705222793) (lf 101716705222793)) (node (lf 1026937276696404162) (lf 950340894362599432) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047028777) (lf 17181032462) (lf 7047028777) (lf 7047028777))) (node (node (lf 10671497359) (lf 1144003925751349272) (lf 1153055658985029712) (lf 10671497359)) (node (lf 12819243175) (lf 1144008871808172060) (lf 12819243175) (lf 12819243175)) (node (lf 44535523123217) (lf 1071972720797663268) (lf 44535523123217) (lf 44535523123217)) (node (lf 2007157) (lf 134151425392676) (lf 2007157) (lf 2007157))) (node (node (lf 810731505810817156) (lf 1008905279020490804) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1387172460461703188) (lf 105563719991326) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510288921) (lf 6493893499862860808200) (lf 6510288921) (lf 6510288921)) (node (lf 141304291655872) (lf 17181802604) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1597587) (lf 3506487) (lf 1044936280029069354) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 6862963493724590800912) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341883) (lf 113261777895476) (lf 8523341883) (lf 8523341883)) (node (lf 1990887) (lf 846767998806310924) (lf 1990887) (lf 1990887))) (node (node (lf 6198790635083801870468) (lf 3219847) (lf 140750240546878) (lf 6198790635083801870468)) (node (lf 11611234443) (lf 7822230218754297856024) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 950350790370050062) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 8560226076996030562318) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 116559171977244) (lf 44531361898505) (lf 44531361898505)) (node (lf 855780697633505422) (lf 900825483422728220) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123159329702032) (lf 140752455073840) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114783987) (lf 12617908272) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546503) (lf 900825483422728227) (lf 10671546503) (lf 10671546503)) (node (lf 103915996881045) (lf 6862999535715749363752) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007699) (lf 8560027915313891016712) (lf 1007699) (lf 1007699)) (node (lf 3293449) (lf 8707628904894762926116) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 1098979475960266800) (lf 13221568645)) (node (lf 1368103) (lf 7379562399781945344016) (lf 1368103) (lf 1368103)) (node (lf 175926223028272) (lf 8265042167208377647162) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693605) (lf 8560081960708442816524) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 878285499884830736) (lf 1098986073835339844) (lf 13624270987)) (node (lf 59926403915789) (lf 7822320290746845429784) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 1044951121959649300) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906717868) (lf 8707628896098669903892) (lf 15906717868) (lf 15906717868))) (node (node (lf 114910844559497) (lf 1144001175226703902) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953460909) (lf 1008922871206674460) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406084) (lf 129756533588076) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8255266875) (lf 13154844740) (lf 8255266875) (lf 8255266875))) (node (node (lf 972861642219094152) (lf 14227767363) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288703129) (lf 7600923341861002149928) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 1062950676256882696) (lf 2056395) (lf 2056395)) (node (lf 3408153) (lf 1062950678135930916) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 8781587024572645507120) (lf 11208302727)) (node (lf 57727649128457) (lf 864774695634042904) (lf 57727649128457) (lf 57727649128457)) (node (lf 1153027620231151800) (lf 9371954901322555981888) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927719) (lf 1071960074803331084) (lf 7449927719) (lf 7449927719))) (node (node (lf 774698310208405636) (lf 107212584484888) (lf 140753864458356) (lf 774698310208405636)) (node (lf 130304812916909) (lf 10603446300) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465414) (lf 15570108499) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315726385) (lf 9002866873271107174420) (lf 7315726385) (lf 7315726385))) (node (node (lf 15944596496389) (lf 837764099630121004) (lf 15944596496389) (lf 15944596496389)) (node (lf 92487031319405306755432466) (lf 9371720695450234617886) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2023635) (lf 1099008065611399276) (lf 2023635) (lf 2023635)) (node (lf 1720444884026638398) (lf 127556100358206) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12550627467) (lf 7379382255796850196496) (lf 12550627467) (lf 12550627467)) (node (lf 11585104749883086422042) (lf 7600869300864496861228) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 778271) (lf 1153055654153191432) (lf 778271) (lf 778271)) (node (lf 3195173) (lf 9003074047650059616292) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 1153049059096592422) (lf 1138821)) (node (lf 8191210140077751713934) (lf 86871082516496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105565801365684) (lf 102266661453876) (lf 105565801365684) (lf 105565801365684)) (node (lf 942181) (lf 6272631652368769122316) (lf 942181) (lf 942181))) (node (node (lf 110510650499207) (lf 3457393) (lf 1062952878098710578) (lf 110510650499207)) (node (lf 6789194545579406164104) (lf 6641602569237720039448) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1026937276495052932) (lf 1004393985495842824) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108541542600) (lf 1153011674090078222) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 113810124955787) (lf 94568939094044) (lf 1153052362060709992) (lf 113810124955787)) (node (lf 16040583345) (lf 12080021532) (lf 16040583345) (lf 16040583345)) (node (lf 6510223433) (lf 116010826121254) (lf 6510223433) (lf 6510223433)) (node (lf 958549) (lf 114360350015526) (lf 958549) (lf 958549))) (node (node (lf 954862087049461892) (lf 1144013269854871604) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740181) (lf 109961766567966) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272277) (lf 96766150443016) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 6272640672762163413028) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 140750106214442) (lf 1409359877)) (node (lf 99517413531813) (lf 6862999522521609830416) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691405471) (lf 9371873829932193398836) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925315) (lf 6567806579146423091212) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793767399558) (lf 3441021) (lf 1062977067757174888) (lf 7379454317793767399558)) (node (lf 15772115115) (lf 7379535382582227583000) (lf 15772115115) (lf 15772115115)) (node (lf 57729796874249) (lf 950363984509779982) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846282987) (lf 12349243412) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398541) (lf 123151745310748) (lf 44533509398541) (lf 44533509398541)) (node (lf 1071961176731336846) (lf 1008911876090232860) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1745107) (lf 1098994319501459506) (lf 1745107) (lf 1745107)) (node (lf 25233883240) (lf 129754184122416) (lf 25233883240) (lf 25233883240))) (node (node (lf 10330573011789929414664) (lf 12886237248) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 6936804533563976614036) (lf 7822230227550390878248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1007643) (lf 846767998537875464) (lf 1007643) (lf 1007643)) (node (lf 3244301) (lf 828759099465662500) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 936852088397889584) (lf 11074183301)) (node (lf 15503532199) (lf 109960827043856) (lf 15503532199) (lf 15503532199)) (node (lf 21475369008) (lf 123157785346106) (lf 21475369008) (lf 21475369008)) (node (lf 15906709733) (lf 1153019370537369612) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 810737552788455440) (lf 1071971073140834384) (lf 1155085)) (node (lf 103915728511147) (lf 116558433779736) (lf 103915728511147) (lf 103915728511147)) (node (lf 128107668906121) (lf 11140751398) (lf 128107668906121) (lf 128107668906121)) (node (lf 8523735119) (lf 8707655917696434176020) (lf 8523735119) (lf 8523735119))) (node (node (lf 936845489248256136) (lf 878304193193394216) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12953460881) (lf 6862945487022662680606) (lf 12953460881) (lf 12953460881)) (node (lf 9003002017000365523092) (lf 17181597884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315707) (lf 15973417070) (lf 16846315707) (lf 16846315707))) (node (node (lf 972878684850651272) (lf 1008919579315667022) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105565532881048) (lf 7822320299542938452008) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810525) (lf 140750105935880) (lf 1810525) (lf 1810525)) (node (lf 3522841) (lf 936852087592583204) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 8781695110963702595632) (lf 13355835527)) (node (lf 92919941079177) (lf 6198817661073102192664) (lf 92919941079177) (lf 92919941079177)) (node (lf 565315) (lf 139651399532616) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 8560226075896518934540) (lf 15638257863) (lf 15638257863))) (node (node (lf 94567463469188) (lf 810737553325326360) (lf 1153035866567475262) (lf 94567463469188)) (node (lf 130303739076749) (lf 810740295393411100) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967755) (lf 2097235) (lf 131405666967755) (lf 131405666967755)) (node (lf 1657385143260479536) (lf 1153055654958497812) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 46731190509573) (lf 954870334929666092) (lf 46731190509573) (lf 46731190509573)) (node (lf 837768498751226002) (lf 98966650126366) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1826967) (lf 1099009165123027054) (lf 1826967) (lf 1826967)) (node (lf 141304358985919) (lf 114362363281476) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10478164980977407000588) (lf 9371630615761105649680) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916399648923) (lf 7379535393577343860780) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826975) (lf 828740406157099020) (lf 1826975) (lf 1826975)) (node (lf 3326245) (lf 828759099599880230) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 846773498377797674) (lf 1138823)) (node (lf 417827) (lf 6641584550441164013584) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 105565196386356) (lf 1564735) (lf 1564735)) (node (lf 876611) (lf 846766899294666764) (lf 876611) (lf 876611))) (node (node (lf 92918464454789) (lf 3375481) (lf 104466222612542) (lf 92918464454789)) (node (lf 8560118009301034107016) (lf 7822194189957278826520) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 98531217785703672605851654) (lf 950367282642059272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541313192) (lf 7674638246268285353998) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 13892706439) (lf 102258473984028) (lf 13892706439) (lf 13892706439)) (node (lf 16040419495) (lf 1144013269854748700) (lf 16040419495) (lf 16040419495)) (node (lf 123709085573321) (lf 1044951123167608870) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852433461) (lf 96768432144426) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910023) (lf 900827140340645946) (lf 1677910023) (lf 1677910023)) (node (lf 134702859460787) (lf 116558836432926) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101272217) (lf 127552476479496) (lf 15101272217) (lf 15101272217)) (node (lf 3285391) (lf 7674593222366639472676) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 846774598292095024) (lf 2483134469)) (node (lf 99517413499013) (lf 8264952072126085890064) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200686117023) (lf 7379562422871689527354) (lf 140200686117023) (lf 140200686117023)) (node (lf 8929278100447367282850) (lf 8707628891700623392780) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885804043) (lf 3359103) (lf 1071986466035187820) (lf 2885804043)) (node (lf 26941055131661) (lf 8264979098121896673304) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485861384) (lf 950349691261059092) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772246187) (lf 6272631656766815633428) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090457605734408) (lf 756694358199435294) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362477613) (lf 954873077803057180) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 127555697705043) (lf 1744981) (lf 1744981)) (node (lf 206715971502168) (lf 12349489202) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 84122774184073) (lf 1144019869408149568) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857884217955877012) (lf 7379535391378320605224) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 828759097586614280) (lf 2056413) (lf 2056413)) (node (lf 3293455) (lf 8707655926492527198244) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1105927) (lf 3457359) (lf 1098981674983522352) (lf 1105927)) (node (lf 22542605918217) (lf 123154966773776) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744825) (lf 9371954898024021098554) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 1062950676525318156) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957921293) (lf 864770297587589136) (lf 1071984267280367720) (lf 24740957921293)) (node (lf 95119232770189) (lf 9371900836136794882072) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262138234951729288) (lf 14966718512) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1144045712696983758) (lf 9002812830075578630164) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403094675) (lf 13087604776) (lf 10403094675) (lf 10403094675)) (node (lf 106114751733905) (lf 7822176178857304195102) (lf 106114751733905) (lf 106114751733905)) (node (lf 581655) (lf 1098994320306765886) (lf 581655) (lf 581655)) (node (lf 208915397509228) (lf 13154877508) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 3959660571) (lf 1144037463741677664) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 116559507521576) (lf 1531963) (lf 1531963)) (node (lf 761941) (lf 1153025967338799112) (lf 761941) (lf 761941)) (node (lf 3490077) (lf 140750106165284) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3408225) (lf 9003074054247129382960) (lf 1122313)) (node (lf 101716168335497) (lf 7084261376612771282968) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663171) (lf 139651802185806) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1153055654421626892) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789794827) (lf 878307490654584856) (lf 9003074065242245660740) (lf 43432789794827)) (node (lf 8707655931444491223180) (lf 11274616860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 1004399484933111844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679219) (lf 97867541135396) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840616371454885892) (lf 878307492533633076) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1089973376418857106) (lf 7084387480700872769566) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798002143725928598) (lf 76974940848136) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 140204578824383) (lf 130855843250256) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1279072873654419468) (lf 810727101253779472) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 105015911211163) (lf 9371783753541599313964) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457348696) (lf 828743704692031500) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309863) (lf 9002803832771928522790) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204363) (lf 3522869) (lf 1153018273038991402) (lf 1204363)) (node (lf 1466531) (lf 92368640737296) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 9371810779537410097204) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 8707601870102859120652) (lf 1990885) (lf 1990885))) (node (node (lf 92919001391241) (lf 3473785) (lf 17181409464) (lf 92919001391241)) (node (lf 10994736873683535806474) (lf 7084360455804573614104) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893165191) (lf 116011094343692) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 103366442205198) (lf 7315742763) (lf 7315742763))) (node (node (lf 9346855575561) (lf 105564055535644) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819161231) (lf 927843783054671900) (lf 12819161231) (lf 12819161231)) (node (lf 123159329751240) (lf 140751649685542) (lf 123159329751240) (lf 123159329751240)) (node (lf 134706416615604) (lf 129753781469226) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10268893331) (lf 1008913531397734458) (lf 10268893331) (lf 10268893331)) (node (lf 134702859493557) (lf 8265096195010743402526) (lf 134702859493557) (lf 134702859493557)) (node (lf 761931) (lf 6493992579054663139336) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 6567806592340562624548) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 855785096081817648) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 102264245534736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325151) (lf 8265006138411358617658) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 828759097855049740) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3473791) (lf 1044939579771912254) (lf 11476770955)) (node (lf 59926403964941) (lf 7822284261949826400280) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035271) (lf 116010825973780) (lf 128107132035271) (lf 128107132035271)) (node (lf 892973) (lf 8707601874500905631764) (lf 892973) (lf 892973))) (node (node (lf 114908697059465) (lf 864777994370547742) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288670225) (lf 15033171996) (lf 3288670225) (lf 3288670225)) (node (lf 102762974726248130400632852) (lf 134154580066420) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007723) (lf 134152364916786) (lf 1007723) (lf 1007723))) (node (node (lf 119307280490633) (lf 1008916280780783688) (lf 119307280490633) (lf 119307280490633)) (node (lf 170428463464470) (lf 8264979106917989695528) (lf 170428463464470) (lf 170428463464470)) (node (lf 1826971) (lf 8560081958509419560968) (lf 1826971) (lf 1826971)) (node (lf 3178773) (lf 846774597486788644) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 8560172052492199690288) (lf 2617368583)) (node (lf 57727112241161) (lf 756688302966538264) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197728433) (lf 123158187999296) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547813) (lf 882808890453426188) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652997286160605194) (lf 900827137522073616) (lf 1099008064067895404) (lf 9887652997286160605194)) (node (lf 130303739125901) (lf 810734797835190300) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772278987) (lf 1728700) (lf 15772278987) (lf 15772278987)) (node (lf 7449944145) (lf 140749837598740) (lf 7449944145) (lf 7449944145))) (node (node (lf 7748434236364146507923) (lf 1008898681950724136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 6862963501421172195358) (lf 3557187603) (lf 3557187603)) (node (lf 1777863) (lf 1071984268823871592) (lf 1777863) (lf 1777863)) (node (lf 208914994790492) (lf 15973449838) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10671579283) (lf 6346364587667236257808) (lf 10671579283) (lf 10671579283)) (node (lf 11584834533905444192282) (lf 8265096200508301541416) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15034196180) (lf 1153049057083326472) (lf 15034196180) (lf 15034196180)) (node (lf 3440927) (lf 8781587017975575740452) (lf 3440927) (lf 3440927)))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 1153055656837546032) (lf 22541666230281)) (node (lf 97318121808009) (lf 9371657641756916432920) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953940565910645915652) (lf 9371954912317672259668) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 860263) (lf 12617629710) (lf 860263) (lf 860263))) (node (node (lf 9731956875) (lf 1008889885857439768) (lf 1153049061915164752) (lf 9731956875)) (node (lf 11879669927) (lf 810742494416699420) (lf 11879669927) (lf 11879669927)) (node (lf 8781650092016033906830) (lf 950363985986175012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 107763145932836) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 954862087988478004) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987412501) (lf 7822257243650597011486) (lf 64324987412501) (lf 64324987412501)) (node (lf 729173) (lf 7231754255613330292744) (lf 729173) (lf 729173)) (node (lf 9408965512754617893054) (lf 134155988795496) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399822) (lf 927820693310242832) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150620029082) (lf 113261241024556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345441489) (lf 96766418878476) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195179) (lf 1044936279760633894) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 1153025969352065062) (lf 90119)) (node (lf 999903581552459926) (lf 6862900443329807499280) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557187757) (lf 9371954890327439704108) (lf 106115557187757) (lf 106115557187757)) (node (lf 1153045214564909264) (lf 134149814779916) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 140749837844530) (lf 79791760605864921497911300)) (node (lf 128105521225897) (lf 7822176175558769311768) (lf 128105521225897) (lf 128105521225897)) (node (lf 954873085387358340) (lf 950349690455752712) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047028777) (lf 6125057700878335901710) (lf 7047028777) (lf 7047028777))) (node (node (lf 113810124972175) (lf 1144021517937393688) (lf 8781713156148537688168) (lf 113810124972175)) (node (lf 11879637135) (lf 837768490630152220) (lf 11879637135) (lf 11879637135)) (node (lf 6510223439) (lf 1098994318561935396) (lf 6510223439) (lf 6510223439)) (node (lf 958579) (lf 17181212708) (lf 958579) (lf 958579))) (node (node (lf 954846693886673028) (lf 1008913530995081268) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1387172460461588500) (lf 7822284265248361283614) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 729161) (lf 1152999579059339272) (lf 729161) (lf 729161)) (node (lf 141304291655872) (lf 134156391448686) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 1062950678538584106) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 94567664025616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705567) (lf 116560312827956) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892547) (lf 8707610877302113878028) (lf 1892547) (lf 1892547))) (node (node (lf 7379382255801213173892) (lf 3375485) (lf 1062957276547874884) (lf 7379382255801213173892)) (node (lf 15772000427) (lf 8264952076524132401176) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 950357387439915022) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846266603) (lf 8781713106670514438158) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398543) (lf 116561319460892) (lf 44533509398543) (lf 44533509398543)) (node (lf 1071961176731369638) (lf 12885426204) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728595) (lf 116010826219570) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 104465416306736) (lf 17114783975) (lf 17114783975))) (node (node (lf 711652314142883974) (lf 900825489529700416) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 134702859460773) (lf 7379508369780556333096) (lf 134702859460773) (lf 134702859460773)) (node (lf 679963) (lf 8781388844198808289288) (lf 679963) (lf 679963)) (node (lf 3326217) (lf 9002776810074652622884) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 140749837828144) (lf 10000375941)) (node (lf 6912548903) (lf 105562780467216) (lf 6912548903) (lf 6912548903)) (node (lf 21475369022) (lf 9371846811632964010042) (lf 21475369022) (lf 21475369022)) (node (lf 7852564549) (lf 8707655913298387664908) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 878294295977984016) (lf 140750643232836) (lf 11476885643)) (node (lf 11068532859376786292748) (lf 8265042148516679974936) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912455598217) (lf 1071972719723921428) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307833233580) (lf 9002776801278559600660) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 792713258540826760) (lf 1144001175226966046) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879686289) (lf 1144030862041055260) (lf 11879686289) (lf 11879686289)) (node (lf 8117540287063797563540) (lf 130856045215854) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114816755) (lf 13960151120) (lf 17114816755) (lf 17114816755))) (node (node (lf 972878684850667668) (lf 14228676692) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101716973658265) (lf 8265006128515753967656) (lf 101716973658265) (lf 101716973658265)) (node (lf 1663131) (lf 140749837500424) (lf 1663131) (lf 1663131)) (node (lf 3424537) (lf 1098979475154960420) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 9002947953457562779696) (lf 13355786375)) (node (lf 10920940892388331913224) (lf 10200776728) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1153027620231151792) (lf 113263120072776) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6912794663) (lf 1098981672567603212) (lf 6912794663) (lf 6912794663))) (node (node (lf 79174300680324) (lf 734173610880778264) (lf 7674728344649111994430) (lf 79174300680324)) (node (lf 130304007577741) (lf 954849988058529820) (lf 130304007577741) (lf 130304007577741)) (node (lf 100948774286038799349235726) (lf 15570985064) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315529777) (lf 1153035863748902932) (lf 7315529777) (lf 7315529777))) (node (node (lf 29139004497941) (lf 837764093187670060) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816485367955) (lf 6862999530218191224862) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728663) (lf 140753326932051) (lf 1728663) (lf 1728663)) (node (lf 14093884496544365527102) (lf 129755123646526) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 837756402512576650) (lf 83572547584016) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559987) (lf 7822230229749414133804) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843423) (lf 78074720927756) (lf 1843423) (lf 1843423)) (node (lf 3227941) (lf 1153051257985663012) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 1153051258119880742) (lf 1204357)) (node (lf 303139) (lf 7600770206279531741200) (lf 303139) (lf 303139)) (node (lf 105565801365676) (lf 8264979113515059462196) (lf 105565801365676) (lf 105565801365676)) (node (lf 827459) (lf 6493992581253686394892) (lf 827459) (lf 827459))) (node (node (lf 92919001325703) (lf 3482023) (lf 1098981675117740082) (lf 92919001325703)) (node (lf 8560118009301034123428) (lf 6862963498122637312024) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630279) (lf 1004399483054063624) (lf 1630279) (lf 1630279)) (node (lf 128108541542568) (lf 846767998940528654) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13892706443) (lf 107213926793244) (lf 1153055660595642472) (lf 13892706443)) (node (lf 16040468623) (lf 927840484519739420) (lf 16040468623) (lf 16040468623)) (node (lf 53331750363153) (lf 116011094556710) (lf 53331750363153) (lf 53331750363153)) (node (lf 958517) (lf 127554489745446) (lf 958517) (lf 958517))) (node (node (lf 954862087250813060) (lf 1144021519816441908) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702591025331) (lf 8265042151815214858270) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564368585) (lf 12349145096) (lf 14564368585) (lf 14564368585)) (node (lf 3227907) (lf 6494001601647080685604) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 9003074050948594499626) (lf 2483101701)) (node (lf 95119098552453) (lf 7379508356586416799760) (lf 95119098552453) (lf 95119098552453)) (node (lf 140200686117051) (lf 8265096207105371308084) (lf 140200686117051) (lf 140200686117051)) (node (lf 1925283) (lf 828755799320117260) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793767399556) (lf 3473789) (lf 1071984267011932264) (lf 7379454317793767399556)) (node (lf 8633913990596238000266) (lf 102264782405656) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 1071972719321268238) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 12617678868) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398537) (lf 123158389325852) (lf 44533509398537) (lf 44533509398537)) (node (lf 1450033) (lf 1144019866924613660) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 14161510584) (lf 1728707) (lf 1728707)) (node (lf 25233883224) (lf 130853695766576) (lf 25233883224) (lf 25233883224))) (node (node (lf 1261056275853262868) (lf 13087801408) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9002857885867424759972) (lf 8264952085320225423400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 104576584825608356753915930) (lf 8560036922513145774088) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293453) (lf 846773497975144484) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3539273) (lf 1044938479454978096) (lf 13221666949)) (node (lf 1035920284480454790) (lf 7822320286348798918672) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115691421881) (lf 139650460008506) (lf 106115691421881) (lf 106115691421881)) (node (lf 16443580645) (lf 103366442188812) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559947) (lf 878300893047848976) (lf 1098992670905106512) (lf 15944059559947)) (node (lf 97318390292621) (lf 123155503644696) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769540) (lf 14161362986) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114718443) (lf 1153018271562596372) (lf 17114718443) (lf 17114718443))) (node (node (lf 936845489248239752) (lf 864783498371137576) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751766697) (lf 7084306415907579953182) (lf 106114751766697) (lf 106114751766697)) (node (lf 729171) (lf 1044951124778221630) (lf 729171) (lf 729171)) (node (lf 16846250171) (lf 16376070260) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 1008922877850550356) (lf 1269787) (lf 1269787)) (node (lf 101716906541208) (lf 8265042157312772997160) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510321749) (lf 7231979435594699227144) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 1044938478649671716) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 9003056039848619868208) (lf 11208417415)) (node (lf 128104447402149) (lf 6346391613663047041048) (lf 128104447402149) (lf 128104447402149)) (node (lf 581699) (lf 9371954905720602493000) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 1153049057351761932) (lf 15638257831) (lf 15638257831))) (node (node (lf 94567664820356) (lf 878300893584719896) (lf 1153049060707205182) (lf 94567664820356)) (node (lf 130304812884109) (lf 837761893560287260) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967695) (lf 2097247) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657385143260282928) (lf 91270471270436) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 46732801187861) (lf 1008900885470511148) (lf 46732801187861) (lf 46732801187861)) (node (lf 1089973376486105250) (lf 7822230222052832739358) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 2023623) (lf 140753461993582) (lf 2023623) (lf 2023623)) (node (lf 141304358953199) (lf 17181474884) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1279072873654468628) (lf 711647907975233552) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 103916399583387) (lf 102266124582956) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 846754804666581004) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 846773498109362214) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 7010555475006696325162) (lf 1204359)) (node (lf 1351843) (lf 6862945479326081286160) (lf 1351843) (lf 1351843)) (node (lf 4362592315) (lf 7600923348458071916596) (lf 4362592315) (lf 4362592315)) (node (lf 106994141370981130044981282) (lf 7010501415318493364236) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499205) (lf 3408249) (lf 107764757495876) (lf 110510650499205)) (node (lf 1400875) (lf 8264916047727113371672) (lf 1400875) (lf 1400875)) (node (lf 13893181639) (lf 1062965519663857672) (lf 13893181639) (lf 13893181639)) (node (lf 128108407095464) (lf 8560081961807954444302) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 13892837519) (lf 102265520603164) (lf 13892837519) (lf 13892837519)) (node (lf 12819193999) (lf 864793387331960860) (lf 12819193999) (lf 12819193999)) (node (lf 114912858284177) (lf 1062965521677123622) (lf 114912858284177) (lf 114912858284177)) (node (lf 134706483601589) (lf 12349423658) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 204823) (lf 13087752250) (lf 204823) (lf 204823)) (node (lf 134702322573461) (lf 123155906297886) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564270233) (lf 134149546344456) (lf 14564270233) (lf 14564270233)) (node (lf 3293443) (lf 8560036937906308562980) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 8707664940288851722288) (lf 4630618117)) (node (lf 125906229502117) (lf 9371756716550672252944) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325087) (lf 105565599039546) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 9002776796880513089548) (lf 1876069) (lf 1876069))) (node (node (lf 5033287691) (lf 3383707) (lf 1099008063799459948) (lf 5033287691)) (node (lf 59926672416811) (lf 9371783742546483036184) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614661) (lf 950350790772703252) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 6493992585651732906004) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724190736521) (lf 774708756708950046) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288702993) (lf 1008916274136809500) (lf 3288702993) (lf 3288702993)) (node (lf 64327135043605) (lf 127557510299752) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 12617924658) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462613) (lf 1144021520621748288) (lf 101715094462613) (lf 101715094462613)) (node (lf 9002857885867424645268) (lf 102265856147496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810587) (lf 846773496096096264) (lf 1810587) (lf 1810587)) (node (lf 3457297) (lf 9002803831672416895012) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 140750106263600) (lf 1006706695)) (node (lf 57727112241189) (lf 139647641436176) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197744817) (lf 109964048269376) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676933) (lf 1071957875780075532) (lf 15906676933) (lf 15906676933))) (node (node (lf 80999653353768227677749252) (lf 864780748316999696) (lf 1099005865044639848) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 9371954879332323426328) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 11946057778) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976937) (lf 103366442254356) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013707411) (lf 954870334661230632) (lf 12013707411) (lf 12013707411)) (node (lf 864788446778294416) (lf 8264898036627138740254) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12617996333166321254422) (lf 1099000917376532542) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 208915397509212) (lf 13960183888) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 2080595987) (lf 684626310076760080) (lf 2080595987) (lf 2080595987)) (node (lf 34638576115755) (lf 123156577386536) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820701) (lf 8560226073697495678984) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 1153025969217847332) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13745036271623) (lf 3440993) (lf 1153051258790969392) (lf 13745036271623)) (node (lf 128105521160359) (lf 86871619387416) (lf 128105521160359) (lf 128105521160359)) (node (lf 1613893) (lf 123159530176596) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 90169483231246) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961376916589078724614) (lf 900827138058944536) (lf 1153051260133146692) (lf 9961376916589078724614)) (node (lf 8707709976289488486540) (lf 954855485616750620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8191291231262545068174) (lf 950357388916310052) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13651140117478999998514) (lf 12349374500) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 99516071190675) (lf 900818892459933748) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 7379535385880762466334) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 6051162634893771505672) (lf 1777753) (lf 1777753)) (node (lf 9445881521099733975230) (lf 17181573200) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 837748699420655632) (lf 1302559) (lf 1302559)) (node (lf 138001528610987) (lf 105564659515436) (lf 138001528610987) (lf 138001528610987)) (node (lf 1585320401457348688) (lf 1153002877862707212) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326247) (lf 1153018272770555942) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 8707664936990316838954) (lf 1335435)) (node (lf 1351717) (lf 7822176171160722800656) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 109963242962996) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 8781388846397831544844) (lf 1876163) (lf 1876163))) (node (node (lf 110511187435657) (lf 3506553) (lf 1044939579503476798) (lf 110511187435657)) (node (lf 90068884532266470469812234) (lf 7379508360984463310872) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8486430125394151096454) (lf 1062965519932293132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 140749837549582) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175854093) (lf 107215269134364) (lf 26939175854093) (lf 26939175854093)) (node (lf 16040583335) (lf 954865381221548060) (lf 16040583335) (lf 16040583335)) (node (lf 114912791167120) (lf 116011094638640) (lf 114912791167120) (lf 114912791167120)) (node (lf 134706416484532) (lf 134151828045866) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 10671562903) (lf 1144016570873266234) (lf 10671562903) (lf 10671562903)) (node (lf 101716973625493) (lf 9371900839435329765406) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007709) (lf 828752500516749320) (lf 1007709) (lf 1007709)) (node (lf 3178761) (lf 828755800930730020) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 936849889374634032) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 7600896307069098344464) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1144019871287689374) (lf 9371810782835944980538) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7047258149) (lf 846773496364531724) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3506559) (lf 1098982775300456510) (lf 13624254603)) (node (lf 26941055082509) (lf 8265006119719660945432) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 116011094409236) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906717924) (lf 9002749779680795328532) (lf 15906717924) (lf 15906717924))) (node (node (lf 97316510998665) (lf 10940039198) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362477585) (lf 17046683676) (lf 4362477585) (lf 4362477585)) (node (lf 134704738771093) (lf 116011228954686) (lf 134704738771093) (lf 134704738771093)) (node (lf 1007675) (lf 17181327410) (lf 1007675) (lf 1007675))) (node (node (lf 119309428007061) (lf 13826023502) (lf 119309428007061) (lf 119309428007061)) (node (lf 170427658059798) (lf 9371783751342576058408) (lf 170427658059798) (lf 170427658059798)) (node (lf 1728715) (lf 1153018270757289992) (lf 1728715) (lf 1728715)) (node (lf 3227925) (lf 8707664933691781955620) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764852231) (lf 3490133) (lf 8707746005082144538672) (lf 4764852231)) (node (lf 26940786647049) (lf 774702701744455704) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197695665) (lf 139650862661696) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369543845) (lf 936852085981970444) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652997286160605188) (lf 13087408144) (lf 140753327587436) (lf 9887652997286160605188)) (node (lf 103915728511141) (lf 837756396002066460) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893197963) (lf 1827004) (lf 13893197963) (lf 13893197963)) (node (lf 7449944113) (lf 1044938477575929876) (lf 7449944113) (lf 7449944113))) (node (node (lf 1220629) (lf 1008913530189774888) (lf 1220629) (lf 1220629)) (node (lf 7717953587) (lf 7379472335485979164702) (lf 7717953587) (lf 7717953587)) (node (lf 2023641) (lf 1099005866588143720) (lf 2023641) (lf 2023641)) (node (lf 2089087) (lf 16376103028) (lf 2089087) (lf 2089087))) (node (node (lf 10671579275) (lf 6641512492847125954576) (lf 10671579275) (lf 10671579275)) (node (lf 11585104751532957909034) (lf 9371954888128416448552) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 794719) (lf 9003074032256896827400) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 1153035864822644772) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 103366442500146) (lf 40133852274697)) (node (lf 101716168319113) (lf 6641584554839210524696) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377215173) (lf 116009617580070) (lf 125908377215173) (lf 125908377215173)) (node (lf 860261) (lf 114358739402766) (lf 860261) (lf 860261))) (node (node (lf 87420906365063) (lf 1008895936929988632) (lf 8781713142954398154832) (lf 87420906365063)) (node (lf 12819243179) (lf 837764092583575580) (lf 12819243179) (lf 12819243179)) (node (lf 1712209) (lf 950367284521107492) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 127554355527716) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235077) (lf 954870335466537012) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987297813) (lf 8264979101420431556638) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 1152998479547695112) (lf 5973385241) (lf 5973385241)) (node (lf 141304358772929) (lf 17181769832) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10551960982613777367054) (lf 1008885487810871312) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227824150619963546) (lf 116559775957036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9445746397716005191888) (lf 12349177868) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3244331) (lf 1062950678270148646) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 8560226090190170095654) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 7084261372214724771856) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 103916399665325) (lf 7084387492795500675124) (lf 103916399665325) (lf 103916399665325)) (node (lf 843877) (lf 17181016076) (lf 843877) (lf 843877))) (node (node (lf 84122371432583) (lf 3375473) (lf 855787295239290930) (lf 84122371432583)) (node (lf 128104984289417) (lf 8264898033328603856920) (lf 128104984289417) (lf 128104984289417)) (node (lf 1026930679425286276) (lf 1004392885984198664) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608430249) (lf 7231862345302922264590) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13892722831) (lf 92369915805724) (lf 9003074085033454960744) (lf 13892722831)) (node (lf 16040468647) (lf 864790088797028380) (lf 16040468647) (lf 16040468647)) (node (lf 53331750412305) (lf 1004399485067329574) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679221) (lf 12349390886) (lf 7852679221) (lf 7852679221))) (node (node (lf 954862087250813074) (lf 1144013269854748707) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103916265447603) (lf 8265006123018195828766) (lf 103916265447603) (lf 103916265447603)) (node (lf 5973286937) (lf 90169080578056) (lf 5973286937) (lf 5973286937)) (node (lf 141304291655872) (lf 17181818990) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1089541) (lf 3359035) (lf 140749837778986) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 7600833256674315042832) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341855) (lf 123157382692916) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 1153012773467504652) (lf 1892515) (lf 1892515))) (node (node (lf 7379454313395251101828) (lf 3391869) (lf 1044949475108126800) (lf 7379454313395251101828)) (node (lf 102815948431499) (lf 9371756720948718764056) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535120437257) (lf 116010825924622) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 1153055654555844622) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175837705) (lf 123151745048604) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071953479747289230) (lf 927847081589604380) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 696403) (lf 116011094655026) (lf 696403) (lf 696403)) (node (lf 139654554599654) (lf 114361021104176) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 1253401) (lf 900825483422752832) (lf 1253401) (lf 1253401)) (node (lf 134702859460757) (lf 98967321215016) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007691) (lf 1153011673687425032) (lf 1007691) (lf 1007691)) (node (lf 3178765) (lf 1153014974101405732) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 855787295105073200) (lf 11074117765)) (node (lf 10847144904496058220550) (lf 8265006115321614434320) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 175926223028272) (lf 113262180548666) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564517) (lf 1153018271025725452) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 774708755769425936) (lf 1044949475376562256) (lf 13624500363)) (node (lf 11068532859376786243596) (lf 9371846792941266337816) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 128106595131529) (lf 1098994317488193556) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906668716) (lf 828759098391920660) (lf 15906668716) (lf 15906668716))) (node (node (lf 7674638247921714299016) (lf 810740302842593320) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12953460905) (lf 1144037459110920220) (lf 12953460905) (lf 12953460905)) (node (lf 9003002018649834406036) (lf 134154580099188) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114816747) (lf 15570763880) (lf 17114816747) (lf 17114816747))) (node (node (lf 7969822186296669536392) (lf 15033983072) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288604825) (lf 9371810772940340330536) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056347) (lf 1044938476770623496) (lf 2056347) (lf 2056347)) (node (lf 3473689) (lf 140749837729828) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134610055) (lf 3490135) (lf 1153035865627951152) (lf 10134610055)) (node (lf 97318121824421) (lf 1008889885857382424) (lf 97318121824421) (lf 97318121824421)) (node (lf 1153027620231119024) (lf 116561655005256) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040927463) (lf 140750105968652) (lf 16040927463) (lf 16040927463))) (node (node (lf 774698310208405636) (lf 878294296514854936) (lf 8560172060188781084734) (lf 774698310208405636)) (node (lf 103915460010125) (lf 1008893184392282140) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465358) (lf 15839420524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7047094321) (lf 9003074038853966594068) (lf 7047094321) (lf 7047094321))) (node (node (lf 46731190542357) (lf 878304193461829676) (lf 46731190542357) (lf 46731190542357)) (node (lf 133603213615283) (lf 7084360459103108497438) (lf 133603213615283) (lf 133603213615283)) (node (lf 1827015) (lf 140753327775852) (lf 1827015) (lf 1827015)) (node (lf 141304358985975) (lf 130854635290686) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 51129237020685) (lf 7600743184681767469072) (lf 51129237020685) (lf 51129237020685)) (node (lf 105016045559979) (lf 8264952087519248678956) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827023) (lf 6051171644292049518604) (lf 1827023) (lf 1827023)) (node (lf 3260709) (lf 1153055656032239652) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 6567833617236861780010) (lf 1335429)) (node (lf 319523) (lf 8264852992934283558928) (lf 319523) (lf 319523)) (node (lf 103916332548268) (lf 9371783757939645825076) (lf 103916332548268) (lf 103916332548268)) (node (lf 876647) (lf 6567779557548658819084) (lf 876647) (lf 876647))) (node (node (lf 110511187370119) (lf 3359091) (lf 140750106279986) (lf 110511187370119)) (node (lf 8560081976655523119240) (lf 94568200896536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302198343) (lf 116010825875464) (lf 5302198343) (lf 5302198343)) (node (lf 1049465172316979368) (lf 828755799454334990) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671480967) (lf 98966985670684) (lf 1153055660864077932) (lf 10671480967)) (node (lf 12819194023) (lf 954862082686615580) (lf 12819194023) (lf 12819194023)) (node (lf 5436416017) (lf 950363986120392742) (lf 5436416017) (lf 5436416017)) (node (lf 7852564533) (lf 134151559610406) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 864793393975787578) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 9371846796239801221150) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564368537) (lf 12617580552) (lf 14564368537) (lf 14564368537)) (node (lf 3252619) (lf 828753601907441700) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 1153051258388316202) (lf 4630585349)) (node (lf 99517145063557) (lf 98965710602256) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 9371900851529957670964) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 846770197829599244) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 3506557) (lf 1099005864776204392) (lf 1006739467)) (node (lf 1417261) (lf 7600896311467144855576) (lf 1417261) (lf 1417261)) (node (lf 99135754527523827993837576) (lf 1098994317085540366) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040943787) (lf 134150351650836) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750796) (lf 139648916504604) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288703017) (lf 13422362652) (lf 3288703017) (lf 3288703017)) (node (lf 1990867) (lf 116011228921918) (lf 1990867) (lf 1990867)) (node (lf 206715971502168) (lf 134152230699056) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 1261056275853262856) (lf 954870336271843392) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9002857885867424759956) (lf 9371756729744811786280) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810643) (lf 1153012773199069192) (lf 1810643) (lf 1810643)) (node (lf 3162383) (lf 7010555471708161441828) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 1062952877964492848) (lf 13221798021)) (node (lf 1384489) (lf 113259361976336) (lf 1384489) (lf 1384489)) (node (lf 106115691421873) (lf 8265069188806141919290) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638241477) (lf 882806691430170636) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888523) (lf 837759150552727568) (lf 140751448539216) (lf 24740957888523)) (node (lf 130304007577771) (lf 139648178307096) (lf 130304007577771) (lf 130304007577771)) (node (lf 7969930299079227113608) (lf 11811840048) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114718439) (lf 828760197903564820) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422724115) (lf 900827139132686376) (lf 3422724115) (lf 3422724115)) (node (lf 97318390276241) (lf 7379454321087469649950) (lf 97318390276241) (lf 97318390276241)) (node (lf 778329) (lf 1062965523287736382) (lf 778329) (lf 778329)) (node (lf 1144052310303654074) (lf 2097336) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 2080612379) (lf 1144030866671910996) (lf 2080612379) (lf 2080612379)) (node (lf 105565532782744) (lf 9371846801737359360040) (lf 105565532782744) (lf 105565532782744)) (node (lf 794717) (lf 7674701293364533772296) (lf 794717) (lf 794717)) (node (lf 3391773) (lf 1062952877159186468) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 1153049059767681072) (lf 13356032135)) (node (lf 101716705222823) (lf 6641539518842936737816) (lf 101716705222823) (lf 101716705222823)) (node (lf 1614019) (lf 116562057658446) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 8781713105571002810380) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 878304192119652376) (lf 1153052359242137662) (lf 1171471)) (node (lf 6936768500368374268044) (lf 864783491727163420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532717199) (lf 950350791846445092) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657385142991847472) (lf 93469494558756) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 83417800140907063963435012) (lf 1008913530458210348) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1089970077883973778) (lf 8264952079822667284510) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1630359) (lf 140753462091886) (lf 1630359) (lf 1630359)) (node (lf 141304358953151) (lf 127557308317776) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1279072873654468620) (lf 756683904920027152) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 138001394393259) (lf 7600896322462261133356) (lf 138001394393259) (lf 138001394393259)) (node (lf 12986944728738600517712) (lf 7674485122781442850828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211559) (lf 8560081975002093977638) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 8707655929791062081578) (lf 1335431)) (node (lf 1368227) (lf 7084306408210998558736) (lf 1368227) (lf 1368227)) (node (lf 35738356244511) (lf 7822284277342989189172) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892581) (lf 7231862344203410636812) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325701) (lf 3424633) (lf 129754990051436) (lf 92919001325701)) (node (lf 10994520700901422022666) (lf 9371720692151699734552) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15503794375) (lf 1071972718918615048) (lf 15503794375) (lf 15503794375)) (node (lf 1925227) (lf 8707655914397899292686) (lf 1925227) (lf 1925227))) (node (node (lf 7600770206283894702214) (lf 102259078152220) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16040583339) (lf 900822184887795740) (lf 16040583339) (lf 16040583339)) (node (lf 123709085573265) (lf 1071972720931880998) (lf 123709085573265) (lf 123709085573265)) (node (lf 134705544077493) (lf 12617859114) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 188435) (lf 954870335869190202) (lf 188435) (lf 188435)) (node (lf 103916265447589) (lf 139648580960286) (lf 103916265447589) (lf 103916265447589)) (node (lf 778333) (lf 17180983304) (lf 778333) (lf 778333)) (node (lf 3326211) (lf 1153012775078117412) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 1153019372953288752) (lf 2483200005)) (node (lf 125905692565637) (lf 7084387473004291375120) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325179) (lf 7600923351756606799930) (lf 17114325179) (lf 17114325179)) (node (lf 7315726437) (lf 1153014972490792972) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3408255) (lf 140753327554668) (lf 9597722763)) (node (lf 24741897609229) (lf 105563317338136) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147973) (lf 950356288330924052) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 828752501322055700) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 878300893987373086) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737416572945) (lf 13825064988) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632900) (lf 129756533555308) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1040507) (lf 114361155321906) (lf 1040507) (lf 1040507))) (node (node (lf 101715094462601) (lf 13423370312) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228276263) (lf 7600896320263237877800) (lf 4228276263) (lf 4228276263)) (node (lf 1827019) (lf 7231916385199915925512) (lf 1827019) (lf 1827019)) (node (lf 3490065) (lf 1153018272636338212) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 1153025970023153712) (lf 2617319431)) (node (lf 26940786663433) (lf 9371954874934276915216) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557171377) (lf 113262583201856) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676901) (lf 1098979473544347660) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887580933094851559428) (lf 864770297789153296) (lf 140753059151976) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 756691601501437980) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262142083443753096) (lf 14161428530) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976913) (lf 1062950677062189076) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013723795) (lf 1008898681950502947) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 9371702681051725103134) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 1062977062656868435) (lf 1777875) (lf 1777875)) (node (lf 208915397443676) (lf 15570796648) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 2080595979) (lf 5829855753602429288464) (lf 2080595979) (lf 2080595979)) (node (lf 32439015923739) (lf 139649252048936) (lf 32439015923739) (lf 32439015923739)) (node (lf 761885) (lf 8707908112678497615880) (lf 761885) (lf 761885)) (node (lf 3359007) (lf 8781532974780047196196) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541666164743) (lf 3473761) (lf 9003083061446384140336) (lf 22541666164743)) (node (lf 128104447402121) (lf 7822131139562495524888) (lf 128104447402121) (lf 128104447402121)) (node (lf 11953940559313576148996) (lf 139652204838996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 96766553096206) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961593089371192508422) (lf 13087473688) (lf 8707908152260916215888) (lf 9961593089371192508422)) (node (lf 8707709974640019669132) (lf 1008898681950502940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297806) (lf 116010826104868) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 12617809956) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 12080930868) (lf 117108257235091) (lf 117108257235091)) (node (lf 29140480991253) (lf 102265185058846) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288981) (lf 6493884492663606050824) (lf 6510288981) (lf 6510288981)) (node (lf 9445881521099197104318) (lf 129757942218856) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960965571011592206) (lf 864770297587531792) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7010609527555859234970) (lf 109962706092076) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585320401457315920) (lf 90169349013516) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424553) (lf 103366442401830) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597579) (lf 3408183) (lf 103366442434602) (lf 1597579)) (node (lf 29140078370853) (lf 9371702673355143708688) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823350956063) (lf 8265042163909842763828) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876131) (lf 1153011673955860492) (lf 1876131) (lf 1876131))) (node (node (lf 110512261177481) (lf 3539321) (lf 1062953978012991550) (lf 110512261177481)) (node (lf 10994736881380117200906) (lf 98966247473176) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1646665) (lf 950340894765252622) (lf 1646665) (lf 1646665)) (node (lf 8255266859) (lf 936852086116188174) (lf 8255266859) (lf 8255266859))) (node (node (lf 44531361898509) (lf 1335324) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040386703) (lf 1008908577555300380) (lf 16040386703) (lf 16040386703)) (node (lf 123159329751184) (lf 1062965522348212272) (lf 123159329751184) (lf 123159329751184)) (node (lf 1103514964915290292) (lf 17181261866) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893319) (lf 1144016568389754938) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025317) (lf 9371954882630858309662) (lf 134702591025317) (lf 134702591025317)) (node (lf 761883) (lf 846766899026231304) (lf 761883) (lf 761883)) (node (lf 3211529) (lf 846770199440212004) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 1044936280431722544) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 8264979093723850162192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 109963645616186) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 7010555458514021908492) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403045515) (lf 3539327) (lf 140750240579646) (lf 10403045515)) (node (lf 59926672416805) (lf 9371810764144247308312) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147913) (lf 950363984912433172) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833233580) (lf 6494019607249497178132) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114908697043081) (lf 13087522846) (lf 114908697043081) (lf 114908697043081)) (node (lf 11215908654132547092496) (lf 954876376337989660) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 134705007206549) (lf 116011631607876) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523833459) (lf 1540280) (lf 8523833459) (lf 8523833459))) (node (node (lf 119309428007049) (lf 14227767331) (lf 119309428007049) (lf 119309428007049)) (node (lf 170428463366166) (lf 7379562412976084877352) (lf 170428463366166) (lf 170428463366166)) (node (lf 2056403) (lf 103366442156040) (lf 2056403) (lf 2056403)) (node (lf 3277077) (lf 103366442385444) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3539285) (lf 8560226095687728234544) (lf 9597689991)) (node (lf 57727649128485) (lf 810731499300290584) (lf 57727649128485) (lf 57727649128485)) (node (lf 869299194305118384) (lf 8265096213702441074752) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274567) (lf 1044938477039058956) (lf 7047274567) (lf 7047274567))) (node (node (lf 95117487743115) (lf 1144003925214478352) (lf 1099009163579523182) (lf 95117487743115)) (node (lf 130304007577765) (lf 864777994168942620) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053955576127045770) (lf 12751364158) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449747505) (lf 1098981673104474132) (lf 7449747505) (lf 7449747505))) (node (node (lf 15944596496403) (lf 810742501865848876) (lf 15944596496403) (lf 15944596496403)) (node (lf 3959840787) (lf 94568603549726) (lf 3959840787) (lf 3959840787)) (node (lf 1777815) (lf 140753058463827) (lf 1777815) (lf 1777815)) (node (lf 1720444884832075870) (lf 2097340) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 12550660251) (lf 6862873421732043227152) (lf 12550660251) (lf 12550660251)) (node (lf 11585104751532957909018) (lf 6862999537914772619308) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778319) (lf 1153051256106614792) (lf 778319) (lf 778319)) (node (lf 3522847) (lf 8707908128071660404772) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40134926016521) (lf 3162467) (lf 1044936280565940274) (lf 40134926016521)) (node (lf 128105521160357) (lf 6862945483724127797272) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111478853765) (lf 116011228192830) (lf 117111478853765) (lf 117111478853765)) (node (lf 860233) (lf 130851414065166) (lf 860233) (lf 860233))) (node (node (lf 9731956871) (lf 1008889885857701912) (lf 1153051260938453072) (lf 9731956871)) (node (lf 11879669903) (lf 11543085084) (lf 11879669903) (lf 11879669903)) (node (lf 53331750412361) (lf 1044951123033391140) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 129753378816036) (lf 16846315699) (lf 16846315699))) (node (node (lf 117110136316053) (lf 1008905279020367907) (lf 117110136316053) (lf 117110136316053)) (node (lf 1387137825643986964) (lf 9371783745845017919518) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510288969) (lf 78074452492296) (lf 6510288969) (lf 6510288969)) (node (lf 17249059040) (lf 130857722298476) (lf 17249059040) (lf 17249059040))) (node (node (lf 86441664369572064459407374) (lf 1143993478645252112) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224218816401005428890) (lf 123156845821996) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1013431976714764496) (lf 12617613324) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260715) (lf 1044938478783889446) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 1106053) (lf 3211569) (lf 9003056034351061729318) (lf 1106053)) (node (lf 999903581552427150) (lf 7379409277394614468624) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115557138605) (lf 7379535397975390371892) (lf 106115557138605) (lf 106115557138605)) (node (lf 876645) (lf 6125057699778824273932) (lf 876645) (lf 876645))) (node (node (lf 92918464454791) (lf 3441009) (lf 1044938479589195826) (lf 92918464454791)) (node (lf 128105521160329) (lf 9371702677753190219800) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 950350789967396872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474212521) (lf 8781388847497343172622) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671480971) (lf 107213658325020) (lf 1153051262549065832) (lf 10671480971)) (node (lf 12819243151) (lf 900818886352863260) (lf 12819243151) (lf 12819243151)) (node (lf 5436465169) (lf 950357389050527782) (lf 5436465169) (lf 5436465169)) (node (lf 958565) (lf 12617826342) (lf 958565) (lf 958565))) (node (node (lf 7822230218758660702340) (lf 1144013272338382900) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973740197) (lf 9371810767442782191646) (lf 101716973740197) (lf 101716973740197)) (node (lf 729113) (lf 91268592222216) (lf 729113) (lf 729113)) (node (lf 17248813248) (lf 17181868148) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 872488965) (lf 3391803) (lf 1062952877561839658) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 9371720687753653223440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575611) (lf 139650057355316) (lf 12953575611) (lf 12953575611)) (node (lf 1990891) (lf 6494019602851450667020) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793297612932) (lf 3416479) (lf 1062963873617641552) (lf 7379454317793297612932)) (node (lf 12550758539) (lf 7084387477402337886232) (lf 12550758539) (lf 12550758539)) (node (lf 57729259970569) (lf 116011094360078) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 90169885884436) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361882121) (lf 123156241842204) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071961176731369614) (lf 954868679756480540) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 942163) (lf 1071972721737187378) (lf 942163) (lf 942163)) (node (lf 206715971502168) (lf 127555160834096) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 1261021641035644936) (lf 900827140743299136) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 134702322458773) (lf 7600869298665473605672) (lf 134702322458773) (lf 134702322458773)) (node (lf 614427) (lf 6494001586253917896712) (lf 614427) (lf 614427)) (node (lf 3195149) (lf 6567833613938326896676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3424585) (lf 882808892869345328) (lf 13221601413)) (node (lf 11342766215) (lf 9371810759746200797200) (lf 11342766215) (lf 11342766215)) (node (lf 175926223028272) (lf 116560715481146) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778560549) (lf 828760197366693900) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 878296495001272336) (lf 1062963873886077008) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 113259898847256) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 14161313828) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 846773496901402644) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248256140) (lf 837761900606865448) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11879653521) (lf 6641584558137745408030) (lf 11879653521) (lf 11879653521)) (node (lf 9002984002601856041108) (lf 17181409363) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114816699) (lf 15839199340) (lf 17114816699) (lf 17114816699))) (node (node (lf 972878684850667656) (lf 17047249022) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105565532881064) (lf 109962437656616) (lf 105565532881064) (lf 105565532881064)) (node (lf 9224371956932425629850) (lf 1098981672299167752) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490073) (lf 855787294299766820) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 8707908134668730171440) (lf 11208351879)) (node (lf 101716168335525) (lf 1143997876691763224) (lf 101716168335525) (lf 101716168335525)) (node (lf 1153027620096901296) (lf 123158724870216) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577798375) (lf 1153029266142167052) (lf 16577798375) (lf 16577798375))) (node (node (lf 94567664820362) (lf 878296495538143256) (lf 8560226103384309628990) (lf 94567664820362)) (node (lf 130304812884133) (lf 1144001175226662940) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929432590) (lf 15973638254) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657385143260479568) (lf 1153051256911921172) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 46732801155093) (lf 13087637548) (lf 46732801155093) (lf 46732801155093)) (node (lf 133603213598867) (lf 7379508364282998194206) (lf 133603213598867) (lf 133603213598867)) (node (lf 2023647) (lf 140753327874156) (lf 2023647) (lf 2023647)) (node (lf 141304358985967) (lf 17181425726) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1279038238836817932) (lf 7822104113566684741648) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399648939) (lf 9371756731943835041836) (lf 103916399648939) (lf 103916399648939)) (node (lf 2089183) (lf 6493893502061884063756) (lf 2089183) (lf 2089183)) (node (lf 3309861) (lf 828755801064947750) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 828759099868315690) (lf 1597573)) (node (lf 352291) (lf 9371657637358869921808) (lf 352291) (lf 352291)) (node (lf 105565801316524) (lf 7379562419573154644020) (lf 105565801316524) (lf 105565801316524)) (node (lf 942187) (lf 828752500785184780) (lf 942187) (lf 942187))) (node (node (lf 84122371432581) (lf 3252619) (lf 1153051258925187122) (lf 84122371432581)) (node (lf 8560118009301034123400) (lf 7600833261072361553944) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6912860231) (lf 116011094310920) (lf 6912860231) (lf 6912860231)) (node (lf 1049465172316979368) (lf 846773496498749454) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113810124955783) (lf 107214463729692) (lf 1153055660998295662) (lf 113810124955783)) (node (lf 11476983951) (lf 1008905279020367900) (lf 11476983951) (lf 11476983951)) (node (lf 6510223377) (lf 950367284655325222) (lf 6510223377) (lf 6510223377)) (node (lf 7852433461) (lf 17181229094) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080579607) (lf 878307492936286266) (lf 2080579607) (lf 2080579607)) (node (lf 103915996995733) (lf 113260301500446) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272265) (lf 114358336749576) (lf 15101272265) (lf 15101272265)) (node (lf 3260675) (lf 846768000416923684) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 828760199782613040) (lf 1409392645)) (node (lf 125906229469349) (lf 7600869285471334072336) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341567) (lf 9371954894725486215220) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 7010528436916257636364) (lf 1990819) (lf 1990819))) (node (node (lf 2885787659) (lf 3539325) (lf 140753059119208) (lf 2885787659)) (node (lf 26941055131685) (lf 7822257240352062128152) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877768) (lf 140751649488910) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250155) (lf 17181081620) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090457605750792) (lf 139651063988252) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737416605713) (lf 927851479636181020) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728659) (lf 116011631575108) (lf 1728659) (lf 1728659)) (node (lf 25233784920) (lf 17181311024) (lf 25233784920) (lf 25233784920))) (node (node (lf 1261056275853246472) (lf 1008913531800387648) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9002839869819446395028) (lf 7084387486198430908456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810635) (lf 828755799051681800) (lf 1810635) (lf 1810635)) (node (lf 3244303) (lf 8560081973902582349860) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7231862348606289805445) (lf 3440975) (lf 1071960077219250224) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 116557896908816) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197744829) (lf 8265096210403906191418) (lf 141300197744829) (lf 141300197744829)) (node (lf 15638241445) (lf 1044936278015803404) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944059559941) (lf 878304191582781456) (lf 1062977068025610344) (lf 15944059559941)) (node (lf 103915460059301) (lf 8265096191712208519192) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560226109437932765320) (lf 14161412144) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17114718415) (lf 846774596413046804) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 11275624488) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 92369580261406) (lf 106114751766673) (lf 106114751766673)) (node (lf 729111) (lf 1071972722542493758) (lf 729111) (lf 729111)) (node (lf 1711434936395595868) (lf 12752224318) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1946378251) (lf 1144037461594194016) (lf 1946378251) (lf 1946378251)) (node (lf 864792845361676440) (lf 113260972589096) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510321693) (lf 8560145008904202862600) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 1098981674178215972) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 8781713125362212110384) (lf 7305658333200028598407)) (node (lf 128104984289447) (lf 6862900447727854010392) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630403) (lf 123159127523406) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1153051256375050252) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789811215) (lf 864780748853870616) (lf 1153055657777070142) (lf 43432789811215)) (node (lf 8707709976289488486564) (lf 900812289282998300) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 1004393987374891044) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657384043480219696) (lf 96768029491236) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 83418980840614172431630340) (lf 837768497676632116) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8929061900174174208146) (lf 9371756724247253647390) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023575) (lf 5239505895649074839560) (lf 2023575) (lf 2023575)) (node (lf 141304358887615) (lf 129756331606096) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10478164980977407000588) (lf 774698303697944592) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911276715) (lf 8264979109117012951084) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738600517712) (lf 1152999579327774732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227943) (lf 8707655927592038826022) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 9002803834970951778346) (lf 1597575)) (node (lf 1400995) (lf 7379454313390888255504) (lf 1400995) (lf 1400995)) (node (lf 69823350956091) (lf 8265006135112823734324) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925349) (lf 8560027917512914272268) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3449251) (lf 134153036562548) (lf 110511187370117)) (node (lf 10994736881380184383522) (lf 6862999526919656341528) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 13490512007) (lf 1098994316682887176) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 1153018271159943182) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 107214866432028) (lf 1187857) (lf 1187857)) (node (lf 16040419471) (lf 12482723868) (lf 16040419471) (lf 16040419471)) (node (lf 123709085524113) (lf 1098994318696153126) (lf 123709085524113) (lf 123709085524113)) (node (lf 134706416615636) (lf 127554758180906) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 253975) (lf 1008908582051905594) (lf 253975) (lf 253975)) (node (lf 103916265447573) (lf 8265069173412979130398) (lf 103916265447573) (lf 103916265447573)) (node (lf 761939) (lf 6125057697579801018376) (lf 761939) (lf 761939)) (node (lf 3350935) (lf 6494019616045590200356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 103366442483760) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 7379535378184181071888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866527) (lf 7822284280641524072506) (lf 140200551866527) (lf 140200551866527)) (node (lf 7852597349) (lf 6567833600744187363340) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403029131) (lf 3441023) (lf 140753864425588) (lf 10403029131)) (node (lf 59926403964965) (lf 7600923333064909127704) (lf 59926403964965) (lf 59926403964965)) (node (lf 110514274869385) (lf 950357387842568212) (lf 110514274869385) (lf 110514274869385)) (node (lf 893035) (lf 846766899831537684) (lf 893035) (lf 893035))) (node (node (lf 97316511015049) (lf 864777994168983582) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362477609) (lf 14227767324) (lf 4362477609) (lf 4362477609)) (node (lf 102762089264516544363790356) (lf 130856045183086) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1007731) (lf 127555295051826) (lf 1007731) (lf 1007731))) (node (node (lf 101715094446217) (lf 954873085252239432) (lf 101715094446217) (lf 101715094446217)) (node (lf 170428463464486) (lf 7822257249148155150376) (lf 170428463464486) (lf 170428463464486)) (node (lf 2056415) (lf 7674638242969750470664) (lf 2056415) (lf 2056415)) (node (lf 3522833) (lf 828760198977306660) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 7674728336952530599984) (lf 4764803079)) (node (lf 57727649128487) (lf 711652306021744664) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197728441) (lf 116561118134336) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 140749837533196) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652990688889487364) (lf 878307490117713936) (lf 1071986466303623276) (lf 9887652990688889487364)) (node (lf 130304812884139) (lf 774706000279355420) (lf 130304812884139) (lf 130304812884139)) (node (lf 1663051) (lf 1728696) (lf 1663051) (lf 1663051)) (node (lf 7449976881) (lf 1098979474081218580) (lf 7449976881) (lf 7449976881))) (node (node (lf 12013756563) (lf 1008898686447255592) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 6641602572536254922782) (lf 3959857203) (lf 3959857203)) (node (lf 1827033) (lf 1062977069569114216) (lf 1827033) (lf 1827033)) (node (lf 1711434936395595868) (lf 15839232108) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3959676955) (lf 6198790635077291409424) (lf 3959676955) (lf 3959676955)) (node (lf 67623924949035) (lf 9371873823335123632168) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101305045) (lf 9003056017858387312648) (lf 15101305045) (lf 15101305045)) (node (lf 3408159) (lf 8560226089090658467876) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13745036271621) (lf 3490145) (lf 1153052358302613552) (lf 13745036271621)) (node (lf 101716705222821) (lf 8264852997332330070040) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115941660810297348) (lf 139653010145376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 12349194254) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 954870333587488792) (lf 8781695128555888640080) (lf 87420906365067)) (node (lf 8707709976289488437388) (lf 1144006672784883740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125265038) (lf 116011094540324) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 104464611000356) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136283283) (lf 13087703092) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987412517) (lf 7600896314765679738910) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 828739306377019400) (lf 5973385289) (lf 5973385289)) (node (lf 9445881518900173848766) (lf 130857453863016) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10551960982613777399830) (lf 9663905808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150620029098) (lf 9371846803936382615596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345474257) (lf 93467883945996) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162411) (lf 936849888703545382) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 882806693443436586) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 6641602564839673528336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341791) (lf 9371846808334429126708) (lf 4228341791) (lf 4228341791)) (node (lf 1925351) (lf 828753600296828940) (lf 1925351) (lf 1925351))) (node (node (lf 110512261243017) (lf 3187075) (lf 1098982775032021054) (lf 110512261243017)) (node (lf 12550774955) (lf 7600869289869380583448) (lf 12550774955) (lf 12550774955)) (node (lf 40136939708425) (lf 950349690858405902) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 1098981672701820942) (lf 7181262891) (lf 7181262891))) (node (node (lf 26939175854089) (lf 1597468) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040583311) (lf 1144016568389681180) (lf 16040583311) (lf 16040583311)) (node (lf 1008921229322158224) (lf 140749300195376) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 134705476960436) (lf 12349472816) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 10671546515) (lf 1144021520219095098) (lf 10671546515) (lf 10671546515)) (node (lf 134702591025301) (lf 94569274638376) (lf 134702591025301) (lf 134702591025301)) (node (lf 680011) (lf 7231862342004387381256) (lf 680011) (lf 680011)) (node (lf 3227913) (lf 7010528450110397169700) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 1062950678941237296) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 9371783738148436525072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028272) (lf 7600959380553625829434) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693637) (lf 7674638245168773726220) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 734170311808974864) (lf 1044942878306795588) (lf 11476787339)) (node (lf 59926672416781) (lf 109961363914776) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311039013061) (lf 950367283447365652) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307833233580) (lf 828755799856988180) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114910844559501) (lf 1008913529518686238) (lf 114910844559501) (lf 114910844559501)) (node (lf 11879686313) (lf 1008919572671741980) (lf 11879686313) (lf 11879686313)) (node (lf 134704470204565) (lf 127557510332520) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523833403) (lf 12752191550) (lf 8523833403) (lf 8523833403))) (node (node (lf 828746454143238280) (lf 14228414548) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703145) (lf 105564391079976) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728667) (lf 1044936277747367944) (lf 1728667) (lf 1728667)) (node (lf 3375385) (lf 1044936279626416164) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 8707800048277673082928) (lf 10134560903)) (node (lf 57727112224777) (lf 837753097467166744) (lf 57727112224777) (lf 57727112224777)) (node (lf 9445602264933595545776) (lf 9371900858127027437632) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047274535) (lf 1062952875548573708) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743109) (lf 1144021517400522768) (lf 140753461805166) (lf 95117487743109)) (node (lf 103915728511117) (lf 900806791724777500) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 14161526846) (lf 1695823) (lf 1695823)) (node (lf 7315726417) (lf 140750106034196) (lf 7315726417) (lf 7315726417))) (node (node (lf 46731190509587) (lf 837764092583575587) (lf 46731190509587) (lf 46731190509587)) (node (lf 7718002739) (lf 8264916051025648255006) (lf 7718002739) (lf 7718002739)) (node (lf 1728711) (lf 1071986467847127148) (lf 1728711) (lf 1728711)) (node (lf 1720444884831944766) (lf 114361960628286) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 12550627475) (lf 7084234350616960499728) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957843482) (lf 98967589650476) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1040479) (lf 9003083039456151584776) (lf 1040479) (lf 1040479)) (node (lf 3178789) (lf 1153049058962374692) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926082057) (lf 3309923) (lf 1062950679075455026) (lf 40134926082057)) (node (lf 128104447385737) (lf 7084306412609045069848) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377182341) (lf 130856044576863) (lf 125908377182341) (lf 125908377182341)) (node (lf 860201) (lf 134149948997646) (lf 860201) (lf 860201))) (node (node (lf 113809185431687) (lf 1008913529116033048) (lf 1153052360450097232) (lf 113809185431687)) (node (lf 16040468651) (lf 1008900880973791260) (lf 16040468651) (lf 16040468651)) (node (lf 5436465225) (lf 1062965521542905892) (lf 5436465225) (lf 5436465225)) (node (lf 9224480056519836713138) (lf 130852890460196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136283269) (lf 1008905283517022260) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387172460461703204) (lf 7379562407478526738462) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 794713) (lf 6051171642093026263048) (lf 794713) (lf 794713)) (node (lf 17249059008) (lf 134156257230956) (lf 17249059008) (lf 17249059008))) (node (node (lf 105014032031887) (lf 6346391609265000529936) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227823600260169882) (lf 139649520484396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564942040) (lf 114358605185036) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309867) (lf 1098981674312433702) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p34234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10e47a7529786763c7a94ac41308854a4e2f48747086e449c2b787870ee54a462ef87350ebd4a3e20d85df249315fc2e79248a51b17a40ee842902020812893c5e9086e449a2a2c17d0a894a2e2c185ed8cfa1cba2bec57d0a1217b2944c0bb00454a1e39a9214a50b058c0f55283885a1182940c4210ebd49f62f4927ca25f1cd48979116a4ff159c2b7927d8852449a93dc8b31162485a93cc5cf242548f64178835116621e43ea8877247a07da8dcc529237149de909818f10f607dc3eec8390fb9207e44b881ea4eb173c2c0921324e706ac938c87324df225c3e1526d905e48ae459922aa25f44bc90a521fa43e110a935c82f106a22cc43c87d510ee07dc2ce85f0a4d347940fb52118836484490b51e1a3c222c2933c5e90866449a932c5e924c710cc8ec52618bce10c410185c50ee548be91787d4a4bf1d143a18630a4bb010c0c0801901d11bfe29687430dfd496e45987d5225149662f38747086e1de292bc10309e549562948544a4a7065c90352518b9a176c417886f114611142f986e30ea9493e06481ec8a8314a42a0524d90f221da925c15306d1492691185f0a48f064c0d5524583a207aa921c1eb23bb47b43e05133839a063c8ee81f6815744cc0d540a98152001c05552418faa22cc91fc82f088948f62a785f0a4771b2c318523986ae423291bc6cb0d9a18c291ac16523e714948f952338e761d4a918c357210948be459886ea457177c915522d8be221bc459922b91621d7a914c8790fa207aa913c1db01ee0802912c357039147ee2bd852523f5208e41c8822a447110c910c877243f21e441a521d90de486e45988b0a4331cd490bc5df08361d7a90ac5df084a1d7a909c5810be1484645888b3105e110a907c1d70e7648362f0819706ae107c1ee8827114e1f5c0fb520b8926134a904c8a71149481e2f0841503ae07da902c8a910b214e2901c8712231480642d8879115a1d4a42cc89710b147fe45291fd914e22d28fdc539035647e642b88a70f8147de2ef873523be229445388b50ebd47d621a8772a3e714e442c88970f9e07aa8f8c7530be2450e8a188a48fb721e43ed51ef86ae3cc28f6c8a70f9904be038812ea3d71cac8f4c87710f2226a8f3c4192252479622191e38faa4786459882ea3bf1cd43a951dd83d6476e3ea88b30f9547660cd9126a2f3178c8bc51d783b6080a111c039044547562c381aca3a701548b8811f0fd7020c3f5889f0f3519ce33986710ae101b610a867300d9474602180e8a39f0a8c31851cd9136472e43c87c6a3930a7c20751c78f921f7a8e2c6570a7e1c7a8e1c66b234946fe10b80b905aa0aaa075c6510d85039e073800901d509be324866b04de1a2a3fcc219237d183632b87188c0b1a6c8de422180b2082c3fc82450c0a183411091b723791fe610587eb0fda227c45087df0ff2088430391bca38301942b851bf82a60e4c8c051bd81620a628ddc7bd11061f928dcc5d70a8911e62348478a36f46243ef51b584320e2c37c836c908321b442051b3a32a1f7a8d8c043030146be24b8022a35b11a42998476a227086488951ab82a606228d4c0ad0236034a8d3c58b0ae14696324868a80db01b412546ab80961aaa8d1c1e103be008a8d0c42707e91e9e45087a68f131e24002433d82360cf28cfc1df07f1467623486430a6611e28cdc21300920e8411f48098f721f2644f88088f331e643e4448988da12228ccc06d0ae1465e109804505ca08da3fbc7f7113e20ea8cac89f0fd52206109804d0cb608f23f7c6650d151e363c687ee8f2f2004336c6130f2e2202277c46f00d213bc336849aa3271a6414b51918d76463e35186a50b8d463637c8718901f1fb445087f88f231e4440747a5a3121e928c5c46d009a196c2425189913e1fda8c3c6a70d7d46163f6880b9142202a3d5c86d0f55460e3d4883f911e20fa8c0c6f906dd45fe109804d0cb608ea3f1c88f0fc545f63208035044d45ee35880c5055545e62eb85890bf91b1617586c18d82185c362517791661f528b9d1770a1a45ca8bbd1730a0e318a8bac70b183545ce52684ff149145c602a865f048945be14782890c9e1a228b6c0c50b8d45ae37c91698c961c5a8b3c72f22cb111c8b1c895112e20ca5a6c67d0cfe2d328b0c89922bf222c424515d8bc6163c28b85fc8d2719f45b346918d261854348515b8bc614a42c485709b43095c1278da0a2b302e416580e0a2af455c37286e32151455e81e86df207d45563a587490c61454e896820909ab076c01144cf89aa156426746ab88da14fc32b84888d531aac35485c6a2a3164c0e2514f8b26071a8a6c8712297229c42b514983d2216444b87cea28f173c0f485ef228b1f348a1c8a710e1136e26d84f8a283179c2b887650b8d44fe14f833f064d44f62f185112277124c27b51398926178c28884f2a26f1d1c3ba5135862e0fea899c7d511661efa898c75f225f1f6c43c88ba839307441ee41bf839215740df43f787d6030c15543f587ee17141fa512d833e0764104512b8c961a22894c5e1039a4472893c1dd04054496209912386ae0ee2890c3570701447e2c3872aa23b106488b511b8382070c04c83c6a233176c2ba85cb0be1445e0cb81f6a22b16042f640bb816e02ec2e3511382a60db270ac20b044535e670a8031005635e270ace15004e367a888c04301c5) (ReplayFast.packedGroup 6 0x211643c88448f6b21e43da47d190f21f423c5c88f0f151eee44787ba8f3f223c3cf483d914220f23f0c8a10fc1201644588048f67222c3d94553912e154a3fac8970fe9218644b8894902b225c40a4813914e204a401c8a710051bce45986f2908722cc430482591662092416c82d10851ec643687b08f4321b43d047bd91061ef2309c89f0c25124644f84908f13227c3c447ad913e1eb2379c88d0de5184e43e861290cb21fc30945ab90d616aa431c8690b55218643385aa8aa7218c2a9484590ca154a3cac8610aa512464228490800b1e54002478f8f1e00123c5c78b00094bae39f81d725d515f62ed857ca6df065c0fbc5e103ed4db62c085ef8bb617ba9b5c38b0df205541b653698336080a3b0c5df0ec144762f0911ca66b164c99a51d78bd2475a925c2192495467601b919c8c0b083c30251818432460289bc5e7226d136e2f284da847f084c11f423d842608f2240c46d0901121e236848687ef085c1fb41598a5e056211cc213047108ee109823a846f084c11b424b842a092a300c5e30c0117fe2f185fe8bfb178c2fe45fb8bc617ea2a4c5290a91150e29485428a8f14a42a344dd88e21372241c46d09051216236848489e7179427946038bc6180a24dc46f09350aae10b82aa89eb179427a44f18bca13c227bc5e509ed13e62f284f88ef3179c3bc47758bce1dd21b7c21906dd0dc610c837086db08641b6436984320da21b5c21906d5081e2f48206840317a410042038bd2080a102c5e904091dce2f387728eef179c3bb46ff8e421bfa8bdc21722f544b62f4912ca6cf06640e042098bd208229b2c4930a26134a9b1c193222b16042ed81ad24e244529b0d2b10e554d7e325871726bb1884345535b83260ef29acc5e5092615c29abc1c3038e05d495e52278bd2489a96dc07108e61332902c71124091f563ea88b325b54d5619c86eca6a717549225351839a44ba902c5250baa48129a7c85b11594c860e681eaa4271cd42ea8752a40b1d4c0b59204a3eb179c3a391f490ef176c909887710f2226c99052798bb649e20d3c07f034d4d362c3870925924d2e95f872ca69303dc07d8022a593161c2ea92c8a643161c98a52fb8baa4c82977c57f0cfe4bec2f8c5db0be121262ed91eb0be11f1e39d91f0895b063c97741a78a52161c34193490e5e154444c889b111621e442487c7095a069c239815b0a854d262c3807f0d064d1e99281aca3b3178c8ec53438e6a17543859342a68b15e438493438e56224c452c8a7114a1d4a9a0c8930e4d4cfe2c3872ea67b17840c781f6a677056c92a4847912e211a99cc833088510fe993843ea66f21ec92287d390721f4a99ac19b01360702999c1cd222d4cc6397922b112149ee2ed873f0be249ec437480d911e2032940c5db24f221bc458c8b3116247f639f9280904f47f441352258e7e108491252578bd2124c2899256a5f74bec43b532f8bd216cc21c8202a27717a489d532d8afe173c94d513b822644ea29bc5250a6d4bfe2f484110202081a3e1d2ff0f8547ee0b185d30e1e47ea995c5d324b705948fd523f8832496c91f52418bc249028b3c41922cd4ca644b88950e5d4c9e8f68830a64b4bec3e352d78ba64b5a991c48d095d47ce2e991f2a64305ac8f9531f903e0ef23c9c00510da1e4a93bc5e124ed4c763248630a637063c0d553198bc24a8492d886ea62f01e40d651178bc2109488b47cd90e2229c3e681eca62b1a0c3975313878e06fa988c15b261f03240f4530d8b26026c0a58149016a03a40238043099a4c2e2b681c08f8b457c3e253098e5e225497fc89725fd4c0639786c92602226242dc87910b521362f185910bfd1ede41c87b6835f22cc42641a7835e153c0d352638bc6498a983c5a90b3607aa982c5250af205ac38785d30a714c0e20d8442a6031bb4444c88b11114bfe4198448a5fb10dc2f391d8a5f721e444d872ea54f15ec95352f990ee21e441a8448a5ef17a478f82fd04094bd62f491d8a5e715fc978c67f0e5d4bbe39d92eaa5af05940f552698bc249a22a2c5290a89481e39591e3a5ae229220ac415031e110c8f19206a5db17540b1928523ba06aa975c4232263177c89852e982c61c2c96ec58725b94b9e95f872aa5cb1cd497152c98a4a059496452e38e1647c2970c67d095d4b7e0e89284a45b176c2e687352459215e2e88856a5bb06ac8e6872aa5b71f2c0f652d982d6174c38791f2a5af229c44952d58fa221e445648578e6a14942bc870910ad4b4e39d92d18e161d4a898d13103ed4b3e2c681c2a59b16c42d983f8a5971494964c7090a714b1e2ea92c58b0e1c2491a5241a48207da8f0d1e108894b0e0ad81eaa583026c8a748578a72215c42d88a710f2224c45a88ad0e4e1d74369874ea57f452c44952bd811e021401152bb8e76480295cc70f0e5547c62ed857f0b9a47c240ec3b907ba207495bc8a7104d206e459881aa56b1b2c92952b3883e10bc7b352b1a436224242fc8b310be154a929c7210e4618c28f2c41923ca494a910d221088d4abe2d49214a55b1c0439552ab8cfa3d1241bc839106d214645c888b10a149262ed9248a5530cec22452a782ca06aa897c5e1084a44ba952c3c1037d4a8e385872aa54315fc2e785f0a53f064c94ec5d302ca1c248fd52818bbe4a0294dc5db0e7e1084916521f90ee104c90f52998826)) (q (ReplayFast.packedGroup 6 0x196411f54cb8afe532aa68cab1298a2aba055c18f01564cf2a67c04b09115336958872ea99715e42c38acea99319a43338570958715fc2c385831585531e10782af044552bea578f5aa407480c2f7482390462172a62c5cb2701530e0c99122a98311447ae54bf8e1e4e02a5ed34f23bd52ee39a870b27654d86385873526c21d7aa5cc72b296f47a42f754b58e124e02a59c58728f952c60588294a95f3ccc1bb8ef4a95b16742cd9130a957109ca54c29f07f5529e14f82eca94b0d2c17b54a388ae17faa50c82311794e0e2bc9382a93f064c96e549d90b6205aa4dc421224552662c785fea92f15741015495a23e524e95891fca92322c4451548fa40e4b4aa45d48b1126523638485790e55522e904870926d952260e894878baa07b2a42cde31afa049473a54838a1e17caa40c5cf0afe505aa3fc5cf2641228620c81971142110aa3ec5cd0e165116a2285f0a66749bc9ce47d58faa4ccaa3dc163035551e639a842326da47fc3af5477a48606a2915d2c90e6a1c249005203a45621ba8a6d14d2609062e8f69202830b062c0058184a8eb217440c8380a8e7059445354718326229aa37c7d326a551b63848752839f073c3c951f9a6da452690487d690ab063c0e69149259247e408c8854a8d7058c4535455a8aa1f2aa34c0bf0045001633680730009519e39a9204a8cb4abc437546390361efaa30c0410911517e23885c6a8bb1c248f8545b8b9617baa2cc7092399515e3889232a8ab45dc9f354538ade0822a28c41f03ae21bc8bb936ea22f22dc88b544f808a08faa26c6850d0e18c2a25d44522315126430911ea88f1a843185445a3d2447a8f5d1eb2231510e3a383f88e6319fc39845a781de169c272544185520feaa1fc0ef03e950e6439926f10de206c0c981ab035a056c0389438a87b0d1422f543ba23221cc4309284a8730eb4147943786aa09041dd54358e16447a9ddc19327754d8e03c93628fd320b43f4543383b604241005431a70a224aa17c49b0ae150b638d90e0a5d7065c975534ba69614d2421c73b108550ae0ed8107040150a69a58538a84f1c440b58edca84b211444d53978b064e5a271c4e303e9508e325912b2843188438c541f832e07d2415c3dd105622baa0ec57925b1506e3ee889ca8334c84a0bd1450be1505692685f0a8271bdc38c5411816a0382a07c7470ef1503624984f0a817022c0ce81c0a8132184395540790e24e168f69209270950163808726a807156c2b781c0a80315bc0e153ff84124ff6083810d00454fee18e8148a7f321cc9fbc8610e4d4fd691785eea7e702640df53f18132071a9f7c86127314fb632d8488a2d70ea48b583b2a7d715bc0e353e98336071a271c55109c54f9e20f81d726dd4f9636784f08b4f169c0fa4537899a11cc29b53e3a4364f229f0c6c70ef14f7e030828aa7bb15ac27c53db83264a9a9ecc04709094f5e37e9112a7ab4d3c3a753d38bbe064c42288bb0eb94f4627088510eb94f3e8be8290a79b15bc10153a38ba2059c388853889571614380854908e64e8c25552ada55a4952425c07b0b0a123433e84af10961e649ce53cb80ba028a9e4c73527814f1e051801303014f1621c93c38e8e1dca9e0c6c90eb94efe02180e0a77b13842d2875c854f0a9c1fd52afa2ee486c88bd2af222d4eee387816725b944ce2c49132a77322d4904936ca76f161c9a153b58e6a1d729d9d2152562447a3cac52509a6133c24584730f2a452c29a53b180f6161433e93afa64a4e729d6c1dd04114eae00c8180a753192c89593a78c421c5a8e6d39d239a447a9d2c7890fbd4e8e2a881aca7431cfc3af533b8e024cea276c6a909da13729cfc49309e54e760c981aca737010424153998e124e5e33e8726a72b0c743bc4855a71a21529c9c10509e945262ea816522924b229c8c18f039a07d29c7c5cf0be20734437938da2ee07d28edd1db03e94e2e40d9122a6f3172c3879378a713067c01153878b8613e29c2d3070ea51c7e32b84848e371c7c30c871aa7071c242e89381a5ce14e224fc57b0a4a1c242e8911f1122224c42f914b093e14d29bfc5a709c54df631d8e14a6f7172c38493798bde453429c5377833e05629bac79310c94dce250885ea6e31934242536d8baa48ca8fcc58702ca4b248fc81a8a6af02e407447b98f121ee2950c6ad05554a16384911ea4eb013432d823ea4d747a42fa523d8b0e17d291ac5cf26d946f62a0925502fe12128c9c04b090945f601e80410a8545c60318570a2a71c048a3c15b0a8d44ce2eb85fa9b4301242a348b38b1a4d5a453c5db24e922862ed926a913f178489948978ba648d244ac5db2479223e2f49152911b176c8a344ad83ae12b2445c57f2535220e2ea92848447191c111487f8bb64a8243ec20d237921e631f847890db0bac074486b84aa3682434c25922e1219e10791929073082c8be41f98bc207e22fac5db0be90d861088360848b08341224299841e0a6214ac20f05290a6e107829a852f083c14b429d841e0a7223ac46908e911de2348476844f082c11344e38bba138a29cc5250a7114d629285348be7176c2f9475f8bbe1d7a0fec5e103f907d62f081f483f717840fd475d8bbe1d723b1c5df0ec5139e2ee84e689c3177427044e58bba1392112c20b0449087e105821e905720e4415481990722062431c87910c5) (q (ReplayFast.packedGroup 6 0x6b401481972af64f9c6048b09259a07341aa81f523a60eea990c5ed0afe17342f8887310c245d488f526b90c249bc99045ed8afe142493585ecaaf7083410883ba852f462414b55798d722f7aabbc3c5077e2a72abac57f0fb245dc430886f0e5e1b942fa513f8d9e44faab7c59f09c155ae10c821707ea25ba3e2c5870cfa01ec0d687c509612a7e54f8aa4aad31b3c89b55678b0e06aa401c3bf103216242eb85ff0ef6200c588881922f20efc1e288032ace144428a89f1153a4ec460d55678b12175cab388b724de218454e81932643161c990911eaacf4f245854cd3840e170c2b684f8999321849454803877e0f1440c85d722f216242ff84510ef646344018cc919a6306c945889124364f2451685151841334e28b8a2c99932a9451981930b0e457428a8c1f2a2230a424685dd2a4633746698ce1076a09cc6645321a67606aa401c3bf078a20642c4918d0bae17fc22d84512946200c6048f212ad23d3a401c3bf078a20642c4918d0bae17fc3bd8451294652ac1fa82932ad6200cab7518d8b12175cab286f92226559a401c5871006056c2a192550cae4634abb4803832617540d587c123da200c9908b5701a20cccaba55778b0e064c2ea8701223e527c8e688911126056c8bb88032412150c32b941307f2072cabb91df16dd55de89781f517ce047c08c95758d720b0aab7caa526a229b2ab5c8190b12175c2ff845b08a2528c1e283bf28fa49f40ee956b2ada068410283f507f2041c10b830f2826186c32b86590c9655baab9c6f92ae3194438c54ab903216242eb85ff08a2528c1e283bf2ae2077c14f94ab07ea4f5c3a495672ac955c6ab59534aadf008c2a1803d051955b62c485d72ac71504ab19254aad716242eb91b52ac955a679983b507a63c1c78a827306223d5436d8f58aacf1c6432b8542aacb49542a081532ac7012c0c055618b6216cc1fd52ad8b0e4f9c0eb87d9015621840ad92acaabf0efc612555d853e0bbaaadc6190c4e1aeaaacc6b92aaf1b047c055558e6a4ac639592b10eb9554e35284dcaaa319dc397554f8ab64952aa5c351085a0404a9482052a9615742d9954d8086011c2a15349a8fa4d229ebc3fb27ae0fd29a4d34909ab51f4103820503421352aa5d47d2a5204040d082050286076c0488022aa93494c3bb554781f203f401154f18122021c0114aa18d821ae47bf4819903253c41df9547154230ac94f8b0ea56b1dcc95a8774aa8f551ca1d8aa0aa8f0efc40c8c22a3d718641b54aa1877e2064a7883c515462a84a65870923d555160ee8204aa8715742b684d0aa83447c8f4927881ff126407f84f2aa7b18ec70a91b3048954e6005836ca983112ca60551b832e526e8fe94a1293520661e294f129962064a68c70b1093173442454b59e66115c79d547d83b2067c10153bb8fd211d29bbc1d926ed208620f819729ea075c41087db03f94b662148204a4ff067c93e4b418e56478c3ac4819903253c41e28a65103253c49dd8b4090474c1441194f4903349fc1e294f1299620640e6819725da4b64567527f8b9e0f14a7894cb0e16212240cc3bf1032115c38d8ad18e163d6a40cc3c529e249fca8d94cb2a7220642148a7714ea173ca5a4819903251f45684819a9961c3c982816b10ba534440c9120aa7310c42158a7514de53e6387949da60a05aca4e527f877e0f14a7c94f1297e49faa8cc87124f149fe93f95192a7154ee0c9946aaa73532ca9c547daa062aba93fd4cb0e3654ec3a3877324fe2e64a3e8a74aa7754f4a9d553f83b2171aa9ec1630e163ab2a9dd4cb159e2abc2e7948eaa734d0c56855378e024b72a7ed4fd27cd54d614f83f4953f065c9f381f5152e03bc89b86cf153d54ce2e08774aa63077c1b6552f82ca3aaaa96c6fd06d94e260d09388aa5704041025503a44a4adc45a91fca9e353c41e295031591541e0b593818af24e02a5ac16b2969540ea839503297f05ac2e98579297d54862138462aa3f1deca8f5507878a298ca78d5030e1654841df950329e211443bd93bb0b0e2d0c0c9870b0e6a1cac9d9889115c6206c90d949b27922c6ca838b3caa43540ca90845702c653e47555529885a549e0808206aa3f547c2ff95258ab615749305523a84a1cbaa90d51b2a05547e2d985b108624f34a8ec4310ee5546ea7c951982c63aba999c5872665545e2168206a5cf1c24973550b823e3cbaa81d50b2a060efc38d9512aa2b163c28b8602aa271c247c355118cfa307aa87c67d1ef5496e2e9819324b5543620194aaaa170efc6115503877e1c6ca818c22aa13161c038939caa0f0774a82c1130409540e2bc877b08b60f141df95030ba21c2439a872b1122224c90d92090eba1d3c36b8f2caa072a9494f8b10a5cf4b9c29a54f5832e53d2a80c77b1f0d53fe26e85c6a9fb1f6c41054fb90421f6c9b754f9878a0efc0c254f78e161f1aa7ac41f224553ce2e6948e90c7218c45654f18e363e1aa77c11f1cfd53b62178462a9d717443849201a40214e2a74c2ab062e539e3a28778a9cb1f8c3d452bb8af6174438892bb27455276a4e9120a9c715742ff548f8e16523aa70c5cd1115537e385870918555366a6c94e129be4042a70c2af057638b2a6fc2b51c7553667d594d91f39537615782bd204d536e15b904ca9b30ac47084e33855e0aec71954d7829e068aa6ac04929a7) (ReplayFast.packedGroup 6 0x1bc41b055d184ba0aec5cf479f8f3e1fea3ddc7bb0ff54cf60eb933cab9f193c13f8cef807e08ea13ac27519dd218e3d087e68d7f187c35f45b98c8a218a2dbc5b90b6e52a2ae6c38924a9572e1508022ab9319bc12555c78842299aae2c031015a570ea728226ab8319ac12555bb84960c92adcc06100ba0c929a3c66b0d1546de0e892c69a0b56ecadc8b8699e346dc1134cef8cd6322e030824a99131a6414c4c85831e4d1a431c031044d1d5e3ab8d051916094467847578eae093c12a8c848eaf322412d8cee8d3b1a7434f88630ead56fe1df845cab7b127428c54e5a9ca034aaddc42508422dc2ad6c0552b5956e620f8c3aab6f02c414c55b58d360a62ad9c11701c556c602c8244ab5f1a6414bc2970fbd56b63308244ab57016432f8244ab5307342e781e8a8b715d4a2d55a78f9a17caad2c05d0229568e018821eab4346dc14c4db184ba097c6d8559f8362535a06ac03308ea460c06a402b80563852acec0311c29566e0578298aa5710b4a9555998b22070aacbc34908b9565637c836c931300ec0998988ab273f041ba907e98cf13fc63355918a061424631558f8d421aeaabbc05f036255daac6c4c50c9a0104243558b82a202f401155898b1a023c0bd81c0ab0f173c91185f0ab0b38ec7d582c12099429e853903b0dc24292ac1c6a70caa0b4c35f4bcb8cfe19f45e54f779efa3cac3708f76ab030dc41d84da7893a1a226ccc67f15dd2e8e33e8ba2902f205c12e825704c2365a40bc81704be094c6d34817902e3662abfc00b01c555f633f8b9eaaef00f405355758766054c1b85261aaea498471682b71c21498615c9260aaeb397c7e682b5204d557e0048019030550f61df943caa97007400780e8aa2319f44dc550b83c6171aa60c03f296f195411d53f5877e0d2c22f49c9939214244da49c9937213fc4e4495da7ea2572a43c3d320511ede3db887a8e5b15fca5b872ca7eb0d5c4b053658692118a946c659047149861608f9ca47720641e5522981e20f2a819d3f503e93ece0e892fa9f473e8c7f082b31f65406e7da8e1d057e3f8a806c3d31e393eeea5b872e9f4f02540458022902f09647c5427984f208da1c0c3812452205a7cccf991f4e40cc1578fba9f4f0acc15b8fa69f33406c80682bd1f31474e05d954d01c13b362a081889c6f4204766837b1f6d38368e98e0d055e38da8e9c2b505623e9a714ce29201a0aec7cc4ccd801a003c92941f18bae16242ff41e783ce16740f84a9f8cce1c9254dc1dd07ea0bf410240f1878a0efc0788a9c90071734248c57f0be103c607883bf1611043e218934881e312441df80f114590426087810900451b2e0738e0481e3200caaf858124f221cc9378193035a01ec453815b10e247b40788819077e55043808b691536151c2ae86ca9537200caaf81930b0249e4439926f035a0efc54d80d1024a2f7c1a58f2f08ae3c8254dc8032abe550438088190326229c0ad8a9b0aba49542d9858124f221cc93781ad09222a7c22882051852115c6fe4c29808e262254fce0501ce011c1a580e31e5e02d408f8e8095370efc40c88032abe160493c887324de064c0d6807b2a821c04453815b10e247b436592550b6653041014989816a038a365d27d0b9e156c2c58c0703a2222ca438c1f024a498422b845b1e41168e05c80e28a171604285807b0bea49c49ce44a180921522248c0f1077e2da424888032abe20641e283bf086251f4a94855d0d96154c2d184a0930b012402685428d97124421885b32a55168e007954a8aa71874006862f03021c6492a44a1a8fa4d240c0846d121e1524380954089230d44401955f0b0203c41df824d0b46154c248939d24de21cc93c84a08aa7064cab388a724de12862508ad88923045c2488b08894322dc8fe928d1605124601481930b02176c93c886f10e6486c430872f0d96154c235865d00ae1284041879b27921242365c5a10eba1b6c66645a3877e309a078c8032abe20641df824d0afe474c0cb85cd0b461b2c99085f110de21cc8bb886124de1cbcab381ad0cee00a41a28b11039a05740fa8a9b2a22045c0298071130a262424e858b26ca020c61480f10f352a6ea858a328d97168c401955f078a0efc9908aa48b470efc1e285a31006557c2e691d30afe20642f885ed10de21cc54d917710c24f9c3978a970cee10ac36581cd14b91b2e9f38a970e8e1dcc2b591370b1623ac474875b153e276c365809d24a611ec26845a39006557c2e6819723a615fc2ed88190a620efc2f8886f10e645dc40d926f27ce55ecab381ad0b461044aba926b0b621dd48e988190a62200caaf85db0afe065c2e685f110e649bc0d6886f22ee206cabd95670b4610441df93e72aea49ac1a2923aaaeb156c2c587730e8e17b4603523b903214c4401955f0bb615fc0cb85cd0be221cc93781ad10de45dc40d957b2ace168c208815b10c21cbc33b872b0e061c1c38091d30b621dcc2ad87210e46151c23695750426196c91d557580e200a49f38197049a0a3412083bb029a0d843e487df044a3c0aa56c4110d8e44da990c1970afe1094a5687b9a8ca17c22d1c029267a07ec2d181cd03aa074c029855302e211ac3dc40f181e21e228e9c45b08ae1144401955f0afe20641df824d032e55dc2f68f212aea4c842c585cd0be221bc439881b10c249bc935872f2ace)))) (q (q (ReplayFast.packedGroup 6 0x1543f5518586c24614434480b8fda202c1b056fb8f0e1dcab7cc587105e20cc40d886124de0ee488f837903555bde30e862f0e315bd6022966ea8431854a10482b905648cab79c61b0c5a1c62b78c67304955a6e30a969aaddf188c31687252c6d5bb630d86230d113dfeb0296011efd30b63848c2cadd71874312868aadd31854a674a838c3a189410a82130d120a2a4f3ca8300fa279ab73c67f1ef51d8690d8760adcb130c260829127db01349f656e38c9a0a42b70c73f08464cc2b6fc6170c3e1a2ab6ec39b2db7012411e56d980f23212b6bc4c70d215b5611483b2aaeb55d41d556d3885e1df2b68c67f1e895b3e30b86190e995b360a9836ea99b53343af56cb8d223d12a66c67f29995b2681f8fc105763942b63d18b2bf95b1637a87190c2a1c92b61c58923721c7c44b56c1898645f424256bfa166410437090ac896f125c25b517ba2f6171ab5ec213042e0bb2b5dc291289a5acab5cc41f084a3142b5bc0fd048e0c92b5ad11f28364f9ab59c291051219ac89556558ef610acb2a85feacbf1decb2f56b180f219fc9d756af88ce1174215877cad5b08a4a524ba38cfe2e8a9b8c4c126e15aae0a983f8a59715e496556a98c925a6c8d256a78ca61a9435d56a5868a1172b51c65504795a8635386baad3f192ca10868aad3b1924344969b8c3e1aeab4cc6f70e995a5e30b86270e315a56aad9570ad271bdc3a686172825576621295d8ad230174050568f85d21b02b46c6170c4e1c5ab45c73b0e6a2eeab44d0a91f82097c6e0568794620ce45d550b1a07e42a436d90b0ad0b0ccc81f5683808e1222b40d55b2cd959fe0c7943eacfb0b8c36045578aae171ab3dc34108b9210e2f08842acf3483c5dc56778caa08fab3ac19725b959ce0828146ace30a941fd566f8cb208f2a24d449115159b63288716a22f1f6488b566b853e0c9ab34c29f0645599e05f8328accb10ac89b5663a55e228a9efd3df052159861578f02a7bf4f7c051565f885611829d0c42327415976114828aacb710ac9e1565982060812b2bc0ed09f159562ad93c2aca74e8c43556518cb21c6227ac4f509f2124c29054e7ab1e539c35d564f8bce1d1c8b683faac9b0d0422f44ab80f612aa258c68309610ea610983a8ac9719dc269422f845e0ecab24d17d0381591e8f18728ac8b106c2098b7cac87110c93488310b524824968520b8b1e1444905432f866e0cbc5cf5641866e0cc45cf563f865e1122b1ec419031e473488f8891113a45dc41b81fb023e111ab1dc417234f47848d34c858b0e32126afd1e30e9d355e38587091829347668e8d570db6357ab1cc2ab0c2e08fab1bc46f0a5615c2b1ac0dd01be008a9b3c58d02ea4d9a9a5c579269540ae1b19630a02f15542b181c09f473e8c80b82bd055e40aa80bd071056e405ab19c6170c3e1a3ab18c19902b150062ad9400ac5f06740374ec7a08e41442998ec6a6171564985562d8136580caf7562b89a61334b14c64d091147d63c391f4ac4f164c0e081c3013e0f1a95cc5792571589645a92b707b9248649089230045366633e8d98ac4705f4b0f56218e1647da421c1d7108543d62bc90f4ac3f0f0c9f944db87660ea437c83708217042c26d561d833a02340e04b778d922ddab0dc09f078606fab0cc4332a89538e10282070b66538a9cfc1050a264e7ab0bc70923ed58562c785110bf9584e10382050aba16cc2fe5611820a1b3c27b560f8a2a17f42ac855d09e6170c10051578c4a085410b862b0da20c8a3dcc5cf0f71429e8ab90a6a41b075c90654e9817e53a2a3dc19328f5578e2c39316a39b161c8e647318b0e1cc29d7c587275d4de62bf9378ab3f0efcaf1559b8562566a633c50318cd4fd620393f4a9b7067c100539d855e536a379c5872739149e29386f2a74719948d2487980be567a13cc03f04f1088e2bd93a28417082c1114857806621e22efc5df10ad58360cd927c912f162444b54d5874e53528d3c73f082e1d7a43ac35507c20a4c179838d05e113b62be850910ea222437744b78a52469a060c5c7018213b224dc063096e126ab05c1dd040158260cd81c7244e4af2b03c14b0286041428c55f788da11bc311861b0b1657dab02c70b0e1225eab01c6230c361a2a900c711240153ae2ba94eaac031ae44b355ff87821172afec5890bae1502afdc47108de145408284f2abf311b423786230c36163c28b95f78996133404e868aabeb0d3caf9c40708cd57c62178464a7ab11b4316861b0b1a150c2a0817d0e3143de9a78750a1eb1c249ea41b1836215c27f6c09f2bdd3e4e87a905d0dae43da6d5c67d11e521ae40b8fed10d63e4c12d8daaabdf11b4237859309a157b6aa1914e87e30fc42e355ebabd2408c15e900eabd30abc15b903eabcf11b4237809b0b261332af2ce391ca20acc7154fed902e36e47d782511fd9578e114834b05214f562e893d50a71225e2eb854287b7101414f823305d90f661ed85a907b11d662bd88968dd70ccc37547518ea2166c3ac46eb8d721baa9bdc57f26f54ab620f92aca83f03bca0f55e190de45dca0f5465a8ca17caa49c58729261cbaaefc3b30ca20ea437c8716978b4c845e255dd808e576e3298488972f1b245cb55d9883e28fa2f2c5e50bc61472434c20d10d1471e8e38360abaf085c1558629004552de02294b6abab193c022823aaba7) (ReplayFast.packedGroup 6 0x468c1538022af7f06640b981c0af7b059429c51fb831e47eabddc5cf25dd5ee6006801f03014c962c3867f264a4a9a88bd26b222d5ede05d80e8af6b107c61b57b3a4aa15242c5918aaf63142462957af856e3c52bd6cf03049e3c3abd5d63502855ea61608f28af4f31449078c2eaf4b150c38f9254af47056ca005415a82a20d2bd0c0f90176050abcfcd951e060944787502b82e640aabcec343053e0c82bcdc59302f65d72a53c343294d5e669619254af2f1c04b88579582b602aabc9c6dd1e855e461e48f3caf171e147ae51b99622059c5a151618432085c1fa4795a2c24a2a1b0c87123da51fa0d3c1a702da17841b091b9156a315c29287090af21e54629867d032e1c9c448921b10be4a1c245848d18b6315428a96108f2b1c242e8809b0a2e15e429285910bc2065c3ca872b0cee5e2abc7d15f264546e61b081a702da17848bc85170a2a2ad46298c550cfa160c24691b9032e1caca9188930b42165c45251b98b121c0438591b902fa3042bc5d34b112211cc42f848b0999019e193806704955e0e9b3802286c305b41b08c5902da15fcba3887310c21cac3858c1086c305b41b08c58ae13194c328854086c35e2c3c385d502da3d341b083c326374bbc5df4361834e05b41b08abaa397010c0c1485390a61f740fa4c8580e24c8a0d3d78b039a4b1cbc5978302da4c6c62b978b25da5e0c0b6978f182245e428b84fb0bae16240e68587031e069c629867d19921f6444381f50dde03b4195872f190a226c03891cb028606ac0ad9708834f1ad462981a7177e0d34bc3578f8bae16245f986c10d723d1c7ab8c11072e0e6492a531ba636315abc6c34302854c6e2c391790b12175c28b8c332636056c92a870126da22a46648c52a6374d4c8ee931aaf13161ca91578382da5e0c62c578784520a7c20282eeaf0717ac0d283610f0e3d321b0d78902da2ad4bc1978b2f0e15fcba3887324de063c0d681cd10de45dc0fa8053114e05840ae849d022e1e1c1e483d10afe5d1c4398861079a0934041879b0f3a1f243f0872b0e061c1c1b082251e760e1c78157838afe5d1c437917702da5e0abc5c16d16455e261b983c8af0f17b40b68c52af0b15fcba3886f22ee5e0e9f38c32a4ef107c93b4c3f8a12140c61f5781a7ee22dabb5c61d042618bcbb5577f8d724362bbec8ad2ef749344015779aa8e050abbbc6b52bca0ae415f900eaeeb1c243e352018ba24802048c0910285470603491c0aee74a1c45288b4aee322b4926857ca4ef173493b46e991121ba2bb7c5790ba21c2439591e324654c562c19314aedb075c0cb9177103620940fe83bd07be03b4120829306495dae38b83aea64f111499381ecaed30f0c7a6502b83be40aabb3c09502f206fa920c419032e4902895d4c922555d962e88709246505b68f3816d2e5e2ce2ba6d1e516395cce21a92e6adff186c01152e7880a5cca8ddc63b044d4476b7f950e893f4bac623416d893e0694ba683732376479c38485d10af214942f08419032e1cac9739383112211a401b91771036217c88e81fb2af605b29f2c5af27c946ee8dd963da3ce2cda8ddc49f2e9a0dcc0d2817d22f2175c2c8889724aa195cb6081bf07324d9c8da91e7073a0f0cb1e84c123755d8e21a9760a3773ccc6c68eab1dea3d540a680290c76097c0b791bb044958f63488d991ea918261b08609044d51661cc8f54a67303440f652db86621122404c6b90ea1127e8f385e114c6063c2c39339166e174438494592c7a127c4fb8b2d0b1e145c96d4171901205c2bb0c4052a695d7eaa680e2a673175c2c4818f083249ac99c575d88fa45f4aa68985009d5d6e2bc870916815d660ad92cb8ba24b2ababc5830cfa12342929522aeab478c3a85165a2ca1ca2ba9c5d124655d4634890b8978f19fc33e8bc6ae9f145c8bc574da4d2479c584574b8b2217f28cbc27b232d154e00f8552ae931ccc8f845998b4a166496857478b9a17c2b21c5cd297315fca5c526988321c2c221883310c25d14b21859d24d15d162a7872a8c1b150c3069254ae8710f40ea5741a5aa07b2b9fc88911555cf67978d9504b63c0a976c1cd031e161c97654098a9e5022b9dc67d1ef15ce62bc92fb8e1e4beab9bd2432acd5cd623984ceae670a7cab052fb839a4beab98c335088d5cbe2bf88a09aab3554a91572d861e0bc28b3c5830cfa459ab95c67f0cfa2ef2b6ac3c32da95ca633f8bb0ae4f08a417b572584520a42b91c72b2e43227441b8442ae2f067425b5657ae2e171a74bce451b76046474b44d7a2ee065c0eb841f108607f426b965688830ef4394825708815c7e24985132c551e363c687a8a80b19dca02571d8b1e14442fd571b8cfe1ca2b8cd1650e555c5e3a3964f07f61ac635884dca27b0a4c1ef412fa27a482c076812eae2b0cfc53f57138cfa4cfab88c58923715c3e2c784930a221332b86c2290799509608a8320a35f11bc8d74c2d8e1630b296dc5250b0e4b6c395848b28495c2e0ad8896ae131624aa696c2ae0f0f247a652db8b0e1cac449889b2296472c29a92db03595c163d3879cae0719f437753e18b8a4f8207fc51501fd5c0628a9178a403059c90041d58efe07c20e9c7350e7630ea0b6c05b03a607543c787bd02d95bfe3248688adfb20cc8c2c86124de207c99f911f2ace47541dc83bd0de205348c247eb90d2)) (q (ReplayFast.packedGroup 6 0x21aa446d815096e084c10a86250c3a026c1a7888d078a1a2c435894e911b084c10a86250c3a164c8a781bf051215b40ad868b09a621ac27d893106c2241225bd74f01360d3c25b95e72bde58b433b9623078a5ffc4ba888d127f26644c1920f127d223627d982490c7218c10544b781364d9c9fc9635033a4b041e2961d02fa056c064974f2b52609c44694f5161e483c25b8b1ca9eb175404d974f27f203249b396352c3a056c0be819d2582609c1e295a9111a07340f787cb0f9e206c4308c252b5253d4385809b26ce4fe406496352c3a056c0be819d25820f14ad49827111a5d3c25b971b177112de201809b26ce4fe4b1a819d01be5d3c1a79547053e109c2db832708c612dc3b5877c911b15fcc1081cd111960ae33b98298afe3eeac13c09b069e4d9c9fc80df09f6551c0a455a981360d3c9b393f92c6a58740be80df033a56a2c12c57f0b9a3eeaad4d2c1078a026ca949547029213ec28b8b930b9a1cb65b48b4f0e1619fc396545b8b9e56a48f688710be54fe604d9367069e050c9fc83c1078a516caa354f396a62d1ca798b48b047220411e864f09a160862bf85cd2c8617bc385887315d2607e43092f0a8b7026c2c9847d2b1205ec2a3969f2a8540ce0e6857f0b9e40ca9fcc09b069e050c9b381bf02f6551a952c70b2c850d862bf83609ba315fc9c74987961e208458e497588065aba3dbc09b254904b63db812c921b374422a90bc89df10c43ad8987121a1754277897527f203c49778944a7f315fc2ea940102b617c48a2d14526a52c2e79f8f1307a63cc24bac4ef0ab6066c21882030b6651f44ba90032802003c9ea818892eb1cec0cd8431040616cc8f8870912ea4f544bd4975921a13bc07884310baa066c10181cb23ae51f42bf85f110e221cc8f6886103d61cbc0ad8ba32806587404b8022921b13bc2ad951f033610c4101890d121e2c3c80185cd01e22ba42bf92f1113649342f7850f0a0627c40818b0a89df547c0cd8431040616fc2778975161e2c342e687090afa2c1c2c993591616140ca5c457d8afe19f49fc857c92eb10c43ad8975130d2ea6456924d28b525d62ea84ef08621f1c38492ef303e2ea2277c19b0862080c2e287790b7e16cc8eb947d0bd21634b24857109de25d48d7581f81e2066c8eb947d04066084c0f96050f8d6086bba8978b03f1714801855b0ef20c74c0f8023031201740df581f812a06fc024830b0511261e4c3819b040616cca3e898312fe2c3c9fe964929be30acb7fd36d2b1722a482ac8612919261e0cd82030b6651f4a8f884d0b22261c4c590032a524ff407894a308b628ccb248c2d175a1c6c19c9050a007071c0e1805d007a562a7e9c2132dfe08f26e8d0552006095c12a824f21d637447e9981d807e193c11e581ba7e602648cd8288b03314bc2948188a0cb606483686d920c9606636e86db21f1545e0cd9516ac9316340bd9648b02f1be41b55815833654a2c09c1d7032e107c0fe56db874e5b6ac08c053004e046404155858c7220f44344bc9ab0a2f22b2bc43703ba1d1c2f39656accf599c155513583ba1d1c89a9258aebb4cfc13086f28a8b16342a2526d8b165d72357c6af0555107639a841d088b49b4222580f8baa47b490493532f2e48cac06c7cb11464d4c9b6979782b65e5ac05c77b03e158e61c682cf07ce5fdc1b780192c7160261ce966eb00f0b3c1ca8236b00b0974ace58039f523efc12b8f8c9d6b3ad41bc8fc2ab0b600cac282bb1cbd600e16082bd1c752f267e68bc92b093a9e7808ea70a663be2a17c673285d60061a0840308b95ffe0cd914ea00b06bc8bb9004affb05440c05229a4520f22b07c1032c1e16bc2d984f30ada0802bfdc19b040d5fe6005800706da1884125483d8fda20f423a57f7801600241f382cf0556189c1b7406980ca01a42b881bb07915fd67a68f1f08b23cf2bf9c83725295fc619d92f9290548be9f3922f10055fbe2e785f08b4f06bc8bb85a6afdb17342f957eb8b9a5f3a91dd23b0791591620c9644ac3b164cb0e54db83b2536aa32c58326511a7634c869ca3a714a48e947c58a1a1f129f7c57727dd4f769ee8776a263486c9d04853832e44c2272c0ef10a61392939c50f28c917d693985f4afd310d4a0748a5914a20c2bf3c7352421384617996a305d92f2615f8e10830f008400781869437286c03d8bc8afcb0a7c1a182f29d231cd43aa4ded9bda049474857e38a5e14b41b6537fa49a5d1a2a8c34d052108be1df822e83f706bc8bb80ef03f607e42a8937ea2a30f0c8a8516ba2d60a42bf0cc3325a63042befc5cd25a55f76384971aafb71064223545f8a56517abecc50f0be91d863b0886eafaf14242878a40afab19f437357d39f4a3f8c15c8e1c875308641d45143a2861d52be8c52f0a5a0dc2be7c73b2f9b1ae43aa562f848e58ba8a8c09f22a1138e0d791770b521694271553782b654da2d3c0ef0b4d5f2e038959e8b4f169c2a884e68ddf1ae419986eeaf934cfc33b9438af8f01f425752bf886a4ad2802c0ef09c53f5e3879305257e1ca21b0c5cf06c217ba6e9cdd31fae09448025779868e5de2a0bc5cf282e56a229bc5790a4a19fc97895231126122c8a58536aecf0f0cbb352898ac60674944555d868655728a6d14d22315f16a64868aaf8715b4b15804b09995f068af889926294fae2ad93ea854f) (q (ReplayFast.packedGroup 6 0xddc76e4d5386f60dd48454863823a37e2400c13b007645623f9c14d02dd0896322837b006a0892302c02d10c6020a07ac0b10c0a03d43d887fe848b1fcc400824500060a62615cf5d089b3d9c2268f2e9263171410448238a2e163c2fd4821885a54123abc19b038e582409c81d904011cb628a960e8ce306fcb6091788acf3d9c8068f3a8a6f3b641ba90828973094412d8ff2896f3abc1ba8f3a892b372425390c281cb007400780e489130e4c8894361869e0d84201952109120d84201849508a254d2244c361080612541e2962d0782122425b809b0b2612e429b81c103320db430c862112622204a534537896e122424a83c1078a58b425c83610806054c0c48049294d12e606f91ab0ce10d8624a83c10e5a0d8425b84890972037c2b383c52c5a19c40ad85372a2a1d5a29bc3c52c5a0f0422893490a6d1d5e9c18c2a8a6f026c2c98b09184a2da461185d30a2e17840cb85368e5b122424a83c52c5a12e4338815b069e026c25b836101be1d5c22893490e5a145c0a480ed10424e0c623482190424e0c5c84757892a0f14244962d097219c40d995292a2a0d8425b872d96722e4c624882318e519c604d85932c3a07040cc96348acf164c04d83c517a6145c301962b0ef64c2c0ad8bd10bbe2f5225cc09b069e052c2898517028603b424a83c52c5a0f041b08489096e164c38d84b9266a587498581c1202e500c2ec85690332159c3388881304608d48049543001224c40f196a90c3e188433284dd0b8e1d34217877708ae537c828872d04aa3ffa396cddf0dae376a338c67110d6092c187969b05e119c626096a9009e51a417845678e5a2d4a25cc495036654a42b3809b069e052c28b8361172612dc04d834f0296145c24a83c106c2537c0a183c50e3603b42c9872d01fa19c46a98757097219fc6eb906b04aa401a6a9c86b2d520bda3abc049304519c612596e92011159e1b0849507820f141a7809b028603b40a5851702b62e4c39684b729be115c22581b30e36144c2c980fd01f2261c33885670092608c25c867f1ad919c6036824b0ce219bc3ab456781da1cb42b3886a930f05440f1472d975620845dc4567a9be176438d80ed0cee12e4b5482f105460c5c26e87570ac2159c2e387330e591d5e3bb96b91aa2354c2b8449586c2122425b809b069e453c0df97ff27d606640ce815b092a58b4b1a81430296145caa381790092012caa1875706265aa417847578d0e19dc076834f08ca5aa43be82f1062e1de43998b930e5b537c4c385d50b96313c9068c2a8d0f109cc0045cb8af250a224ac09b069e12dc8a7819d03324facbff8361091212540a1814b01f2145cb7289752a861a1c2e58229045624fc01144958136453c0ce819906c21224b1a95f913890d8625b809b069e17ac1b08819229e06fc0cc849501be062420395f52da6117224ac36101360d3c25b8819037e453c0cc93eb0bd6050c0a596e52a861a1c24a85cb85120c64187846527f20bc224ac229045606221b0c09b096e1224b168361033a0664b1a85650336063424a45658b96173c59b44958afe0d3c0a584fb0bde12540a584fb0afe17bc439886125e22d3a24ac57f069e050c0768dd110e62184978948d15e50d8604d834f0b26070424a80df0092052c27d85651a42026c2c981c102b64b041e085eb2a5215fcc1085cf06c217bc439886125e253ca2b2c5930136125400381c1009640241a780df029613ec0248d670b9e60ac04d85930382125402584d10aca157c9608007201201241a7886b096e056c06f8143029613ec6b386b5001600243ab840308960b5c2f585d901da54a419181e30e5a03023abc09b0b26070424a804b09a215942af8007201201241a7886b096e056c06f814301da052c27d85131ace1ad400580090bd60bb435384dd2a52529c0f185d90b8e1cb639987570e594026036824b0cd613426b3caf12d5221aa24ac4950136164c25b971f0382056c96083c11ace2cdc9bc8b089adb402483682551bb11d5e2e781cd0ead1256a948494911b115c7c0472da1ea2d4224ac4950c2a4b041e0809b0b26070425b81890026092c2e7872d069e056c2bf9419169e21ac44084cf09f619fcc144757abc217ca396d2c10782026c2c981c1092a186430b8615069e12dcb8f815b2c5a17ac244864f0c9219340c480190a5e05443ab888d097234840a580c909ba17ac2ec85c70e9a1cb46b3850318da45346104d678a062cd2690c4032ab91cb6087872c911b164c33b84cd09f60f04a2d98208eaf179c368877d1a4235b436b8d66892b4b041e0809b0b26070425b834f299e08f4446849509a2133433b866b09f653d4a6487573052172c5e854f58a5e0622a2dc5cf3051223696083c1047a026c2c981c1096e0624009888d0806112ca3e945a9f671c447d9545b81360d3c25b85eb2582092c2c981c1299e056c1e0868b10d6133c27d98210afe0d84a7953f9a9ce1df2446d2c10782026c2c981c1096e06240a8888d0192026c2c981c1096e533c0ad92c107821a2c26784fb026a0804396d8210b9e516c396488d847a0d3c17b96a11c21122625b809b069e164c30e8625001a007c9fc8489111a0f044988189038124c604d868b2a85223604d868b2bd912de04d834f096e4fe4ba7888d12614fe61098215078a0a22498c213042a189430e89570d16) (ReplayFast.packedGroup 6 0x215642a8bf4a277044cb0c485590aa2a323b1d1e10ec521562c788552276457457e8a2317e605b494f92a9106220cc5ae8bfb301e2facc329266a2772bf42eb929f17f521565fa8afd10aa2a34a8f8bff30ce4f249da8bf90d8e144489d58678b1e22d445b921b22964b245fd85d7301a619c5f5485595fa2a34c348b5d10aa61b4c35485590aa61b63bd8bfe90ab07c442a8bfab0d754545115869a6a22d72c33d27d30cb063493558638b6654aac30c515200d534e4c294d296b719f45ad542fa33250ba912c1cd0eb1209e39f9225104e1d8a244c6f90911617e1d1928ca3bb47740d45125903644929e3c03d278d58de05a9110a8eb4c140b59474a54f47749534ff9802e00840d196369fd33fe412e8fe8a62f16040c99316b0bb16342f4819b2a2e5924b7793fca463104c918585b83e220621f1c3e3070a0daac2cc1bd2de1615e1e88370ab0b16342a051ad894e00b4ac24037806e46b2ae9c14d2ba55ebebd78f56b0ab3c5415a8ef4af9b4654434577b93c6034453157698e1627c2baed6970d8537debae8df7055e37d2baec2bb05623bb2ba1cdfd05623c52b91c2ad0d815bf615680e6adf312740515223a4465bf2a18d26f2703161c92352ff906649bc923522383265be244ac87f111f21ec41b92a88a4f4ff4447435b8e0a0d6c2934441967610f42208acd253e31d4ba1922318ed110622092ff184d110621e844118ee1e0444a976917a911069c08440a447488ca148c4aa7031c04384943118e9488e62d8b3b034a488cbbd52ff8e161102911cc5b167610645ca81dd08222b3493c858110e621ec9378837032651ec9538c27089231d4101855d24d64b9c1988bfe912b316c59d9223172a07342e792ff112a110a97fcc5b244610645ca52f5a2fe151a911cb3b25ea488c56652f598b6066c43f92f910f60cd441b8a5325fe110a911cc5b167621fc43d883710e649bc430975d089147668b1872a888305b45ca844117aa5f348ec8c4b18ee4bd443f8411244511060b68b95033611049338c4a88834db420988a3115222bc40d8861106e5d1422051d982da2e54be68c4b23b210449c08c690b065c8a9c0c59102da2e540cd85d5087a027c0e0815b2702075463a57cd82da2e540cd936d082622a49c58861184e1cacbe6858318d1614e96992d526a550c62eb98532e22056c59d85d52862175cc29974318b65c6c5ea83c51e95614e380870b0a8a309ac28c17d2e21613e0c9926ab09b603c41855a78b9e074406895a6acbf0f04b2f47e98c8e11dc03bc7e90415001603b80048943013425047af9e4611647a7450186a202640a144e7891a140427347618ec249e23c5c78b0f5e03cac25c7092989612608093492a9a45f40a15505a24e10dc3a3856f2a0a0812c23c34f08b95ef60ee85c6aa67174cbde53ddaa664f72c22c5d72c2949b60bf926cad4b0efcb5258438f0e3d72c20c4072cf560fe00880e283d3174c0b281e8b07b16441e0817d0c1e06fac1dd2d503dd60e61a48464b06f02540e2583587ea0fec0ef9594a5f34be443f412d825a17ca997c19b265d60ce3678774acbf1004b2f583181320712c17c6b505dd60b608096188d671ad4359582b8e3642dac13c56b099953ce0cd94f2af8b193cbe256db8cb25b6ac12c571097a071ac11c1dd0e8e10dc1fd4f91b0463e4412c8dd2b047086c12f8dd29af300b46bc58218c921aeac00c43902261de42e085c509f215b410456178ba2585abffd7e322261bf42e357cd87865e9604f914eaf0353641768bf2a6ab19fc9aa577ba44649e2980c50726015c7e91f8b5cadd302dc07155a18d32567405795a0adcb1c6c7ad56d98432085c1ff54098dae1d429c5c73b0e160d5c414859d25a2523c451854f271520a61ee881d281220a2b41d64117e60cb41998a14ace337e408c8d88ac5b129c06a55c3833a45c2788cf111ddd537616086412b853e5e15c8f968d7f185435f4f119e220ad46fc539dad1a03aa944c76b06512dae3848a4e8d531c243858b6a89d3066494444dd8d5213a426e4fcd8cfe5b627cecf9d29ba4e748084f9d9f563f341598f9ca69f1c249b6934f259558ae0ed8200ac4b5e049d0561da12e0de4769560f9f7a0ddc83d5609811a025cafac023234659c22d3c5070b4d57be13995c084f30b6c13c559d8c820b04ace55ed830a3abaaf3c6c72cc945ae04a8179045a45aaaf0c5d52f9956de17e845ca6ff4dfc45655a9868221d281cc73f08420d5cb1291fc83931cec0e4444d889a115c2278459207148b62bf922caa87486c90c5521a6da056c1aa8701075d4cbe997884caa0b03043bc54f585e60e8417854f38b22514ea2997faa99f5fcc44e5453a006080aa0cd419252950a62e68581282a4a52a0cd77b106920ae39d882aa4f715fc93d53f9833a02348a7520da8a61de28e3c7930ffd46ae2c0947a9583493443f4a4ba2fa5e92307c5d722fa5b0a303c6070c1e471c1134a1b8b164f624f3c9e7143601fc03c8a4a93cf279c56051598d3256da806d18910cd401e2c886029fe715740364fb986ea0de47804ecf9e9e0f4c78a46098ff61f8c40686089d6f1934b414ddfaff208f26edc0af0d320a6a036c06d049601ac2b84dd7884e5d826e4c4571e5d20e61bd88389adb0adc41c4d679dea3c841278f069aa7354c75b8fcf06f23ee26a9cd531d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x58142c5944a8a0b23d447087010afe26ec23689690b16151c2a0815b0b9214142f7887324de517a282c50511b525a64dd850311c2003c010801d002e25a49b1c709124125a68a988f524f221cc937896927b6293a4b4d27910e649bc43085cf0802003c00e93db26c64cfc37989530cee01c440c959f12d203840688e4a91c32384a2288f4a93f10042368021293e150c1c9839f2b6e0fd2a4fd561259a0bf48da845ca88b162c2bf846d293e51142a1549f82b6527aa22c5c92889512e236800f00420604b79854691c32384a258923aa82248a470d15303ba2384a5c952b118152e62e789bb0a0a52e2a62c1652989454e43b88ed22a6525e4ca972710ee265488c887324de23b4a2fc57f248d454e476857f08da162c48b927910e621849379152892324f443b8491132526ce0cd9526892317a4bef8491292e26cca2f88f103ba15fc236891b24f248b4439841110c249bc101855d22a5525ebef849103ba550c497887f10f620dcc3e84430822525c497887f120621cc93788610afe11b48a95543aa8621bc401587d8bd2517e0cd858d2ddd1246c3e849128be1ccc908945d135961f6248945f0e665f7cc4591f0892312442ae926689231244bef85e913765bbc0cd86c9221f2734497929f12051246bef85c90c52188c368862d0c361c5c2f58781221e622c24893b4b0f71c244db57df8bd64a4a8a9d11f22a6491a92cd2590ade449a9f8c3c527e15dd6215877b2eea0fd417f845eaeeb1decb3247c38f86491ab93c165122d4c8e340932292170a7c21a87470bce11c4316852b0042171c973890aa86f0f042009596a7eb50dc1fa496783ba4b62485c36d07fd241e21693f490ef61f41e889bb2e4e15fc43b85030b9a17bc438887324122184be797df1216243c203862d0042186c9788907077e08a4aba84db0e021c5c0be911f11c121de4dd972730fa5dd42e7857f0a0617bc43892092f9e259c47a834110ed5dd6b9397752e4e173c4dd857f0a0617bc43891ed30f562562998f78aeeb5dd44e1587b8b1a173c0e8846d03d6056c2a387010f8d5c9e4e2891f2e4e11b4c3d89c2ae4f14c4316861b30fa1c5c4dd87092e4e540438489bb0c52188c368892f0d923e0ab93c7090e7614c4316861b0e2e4db4451921b278254044e349b58e12272a4bbd1ff0ea921de2e7887123da4b7c90483d108da18a400e89770e761f1cbba948926a61c043aa89c30192056c2a386b50b1626d443b895101e25c9c155977712cd5c9e2039726b1270f04c20589188624da24a6c67d0cfe2532c47c0ef094e2362c46c70911ed622e38489ccb1133ce47568f79311220647a55889801e186c11e8fb91745621e13e96dcb10b1c2475a5883866a4be2c3bc19b30ed62060cd92c0b0fb5dbcc3e5753a40e5d4a7f6c6771fd947668ec8448b0fb247c4e1987d138a11b4c3dc8972bfa056c380987ab0ff20c494a587d93563f0c48f587b8baa4d4cc3cc7d3115e48cac3bc4392a4d5e261cf83a51e794d063848f78a667064cbc4521f9fc639bc15a902c9d4b03bc7524fc3a43e21fa7d6d33310653e7e44b94d52bf93ad63a9920926811f3606887cc9c6f3f0c71b83771d6938be217964c9c270d04232498b9c5e3eb47cf82b11c2524d64c5912f1269583eb079096b0eb0d24af85873885a4da2c38c73b0baa52249a98755005e02bc06b87a519114bfe2c392ff252948062bd9200b09716342a1545f8bd20774a2f5055a0aa21cac0ec57f30955ebe2eb93d4ad5b101cb5648558b1a21527e1ce371dae0dd47e1501384fe607271ed7af1de938be71782bb056a404a717ce3d055e38bac37c7092449383e7078e2b056e3942c36d54d282161ae16d985eb0d3100c360586781a2294abe1c6510c615e8e02483a1046d5c7e31b84a7006d501e93c8163280d566e13d9808a8af1a64acd4ba98b9a2ea4a2b55a78a1e569a9ccc5d70b1e613a2bbc577273135c608d8d70a77338e470782af1c554b3e1e0921ca5234a4438493b8a43b05f49674491a43a12428f5d1eb0479595e6ce82551f1d564eac98ed4a40715d4901563b885a4a862f48101305a54aca948349254216fc0ed855d0ade01b430f866f05560c9a950c101305a54ac1a483210652076c95055bf8692085c10a8101085a0c82accc3512b7d445e210911723f9530e10085c324ad528633e9330a77b20645cf51678676459a9b9d3b10b594a6624684ff0d924ef2935c31709e147869358872a22f5284a61500783264cfc9b986f297f314a4b2b485582fa151a413d2ef173d1d8e0c791168b5b21545fa876315fa5f0c2d68a2317fe1deca8f980b2932401c5ae8bfb0b6214445fc80ef1d0210bc3ba8709297e0c2c7c38bdf08c60e6423245ada6a22d740cd960d0b5a2fac36493e308421f2c413935317be056c1e095988b5b2d74b068bf917d614448bc85ac8ec72fd442a91e10ec64d4457e476395fa4a64511876317e60cec5f9971f03ba58ec5f5571f86765c7a3b1d2992f4614445118bf30e6a2d745fc819b04060cec36484110ec55e8e3ad877f200d4d660898a24a53345742d99866a3c321548f08bf317fe2d7497e840b25322faa2d6c5910a22585480385ad0b662d745fd819b26d24d3c9ac84512f455f0eba785910a2e5454986809b08b6071cbe181beb0cf2d74c32c19b020208028f0c16d17e5) (ReplayFast.packedGroup 6 0x190e2bd9532806f190c01b4971871a5fda4b4d5fb01451ac601f959a85d30ba4a5b40c5818a1ac24a9c41f2ed921460f0964e88f300e423c44e78eba2144273494da3f24f9a49ec1cd267120d619d9241088e167441a924d290524d60cd95892691248e13e98089243617c97a490b8c8e4eec10543e98b221e1a0abc39107d2055c8c048ff857a0afc6fa48f791fe23dcc0148ff9fd23e3247bc24f04a640f247ac21728fa23d4aeb8017021a135247ac2170012007405f84d491e7293c632807b159100ae320802a91cf3ddc47386d70db63dd2473cf290da63c9a472c593012e0702470cbab15d22e8453d9281175923661ba8f30919718649ae48c3867e5e1a311c6cf3001141621c86cf02264f74c00876524190e4e367819b0872044cc0082090ad64e1a142c5752409061e0c48023033a22ca051c187032e247c14281871376028c1c944fd878660c21c9c1cd10fe21bc8bb943f0725132e3c387748727069c0b688d6850b061c48f80a3050a0e4c23684cb11e213f444b95fd02b61c04b3a44fd91e261bc4d644cb830e479c48f439382da26ba142c187123e028c14291e7135d0a164dd8187123e028c0f9862d003a186c00b97af0e2e069c08a91e7135a235c38480ef1cfd028e0c3891f0726028c14284cb039a2714b7981f3126a21fc43891ed08da45349718735260e14144e644cb89fa028c1e08401050a0e4c213877d08c10a1605184fd0856132ca1b80a3123e0a1443f887310c221c48f685cf0afe061c0e6846d2de61cacb02858d2586151a282c58d228d132e48f828510fe21cc430886f22ee15fc0518187039a26ec26592a3283e232a265c87f10e6218443791770b9e0734a0f857f08da4bbc46184cb0afa1c9c7f688d889971c043848855149d0a161c989c481470e4c0c3891f09fa26ec316861b01461c5ca6585050802132cc46818f136a140c43f90330c4621cc077881924de4f6c5278351050a50e2311c5cf10fe21cc93793db25de254a265c623099623fcbdd88e48c4718a42828401001e00840c1862d0c361c5c40c83b304521af4265977f11cd132e91284ca8a0b532cb0285050c46272c4bd85cf280d188ea6291fb1305141647f88f7229a23aa265c92313950a160519603103218b430d8717072613f431482852d5e1aec20184011efd0a161a2960281470e4c27e846d08de1414051858b28960dcc20084cb2c0603c4b5782850a3a1332265c58b072611b4237851d0995028e0c381f3002e007408a89bb08da003c05196ed0a3e27246c78f6d1cf6623c7b4450589fa141421588f308024d9427e88f30802141421586232b32580a311c4fd0a0a10ac2f3818703e611b42378623002e23d42c595f711c213440a0809d04964a247fc48f59376061c27e891f072623cc47a85dd121623fc4dc8587031e123467095229217140ca2d48f588020dcca88894d1b5615fc2e785f101e20d44aa08701287123ce27e850508561d1c1c9846d001e008430d96f30302512c2a4855b0b1616cca73851913925434b008f6e8a0b0e4c31486230c361df436885052896162cb76851913921aec87c90fd0da643fa282c4fd08020e4c3be84fd084e4d921c9c4fd08da18b430d88f30726109c1a48876872718b430d88f30e3211b438b889707260e7c27e84012f5e5dd428247dd8b0619f49fb84908a0b247c0c381cd137623d40c788db287e1f7428289c7117a4ed2479c9bb030e23cc485801703e60074afc81150e1224843bd8ea511b524864dd890b0e1218a431186d10a0a3e0a485c46d2bfa270a479c46d2bfa061c48f81cd09fa003c316802111e6242c89789cd0e8e1dec21596552cbe596c2d9960512f606241b694011d5a4b3479c83ff078a601c7dc490b88da57f4007862d00421c24485818906da5bb4c44490b89fa10047ad48f388da57f400780210306242c479987b136e0594756490b88da57f448587091385242eb76973a90ef1c5c38c889708020e7c22e45058d92271a0c3c877121614140c38999122e23b4236929f132a162444b95fd2f12512a485c187138a26ec49e850512d215740ee890b2a3e10a496c897111ea161c0078021003a005c4c8892f12421b245fcc7092aa9264694f89c292e311b4afe949f2895242e485893d0a0a25a40c6846d11e2246c94f92e9135a25c444b95fd0bae07c41d28bf90efd242e485850512d206344c84dd3912e0e7cafe490b887a24f44b4856f03ba18a430d84370e8e503c10286bb12160c5c89a960107fe103c4c9c3851e8d26464c897e71205264623697e7221e225ca9b95fc92d3499c49e4505927a499427e4491909e22dc94c4187927a12440c3960d09fb21dc4c9418790ee26ec282818711da264427e89690326142c467952b2a52245c2d9855d23c248d24b4c877030e525c476490f8326217a1d3c541074e150a347cbc9173d061e214846d24fa55142ae818728961004a4f85470a824b34ab083892b6d061e2149545305a141400b800f014617ac4dd86230c36061c1a2830306821a3c487894d0a3e140c11d8dd2830f003c00b80a30c46186c0c3840108ba2064125868f121e21ac1c397610475243e4a9943b11c9061e316861b0e2e15fc007802106da48ecb0281870d0e08fc71b897b11d653144874505a2a60774a95850491c311b423784cb02721342282c8e10a0a)) (q (ReplayFast.packedGroup 6 0x35a02cc2ad19ea3294695824f015a046c02c82d7043e34d43ef87e112161eb440380f323ce0cf218fc295055a0f5c14c807519960f5416b831f07320c446768d171942344c056811b10720e363f387ab01ad0a561eb829900ea332c14a83d506e60c7c1c283990622345c6838ced057634643228457044e2fcc3ef87c9132a104c1c6431f8622342214ac3d7053201d4665832b04820a5467a8d2b05760c7c10783f3075d0a5610b8529052a093c12a825719ee33f464183991cfe56346818ce10b710a56356821706e614a414a852319ee16ac653452386e614b429585290732148c2d58d0319fa199473f863119c219342dccea519f516ae02c811b015a0aec10f8b9f0fbe1f9c40c87ad0f562fcc07991e72351148e1cc838506e614a464f8ca3195a0aec10f8b9f0fbe32bc40c87c90ede2fcc4ca841319510a561b985290cbe148c1c28399052a327c6518cad0576087cae887df10321f245f9899508260c5618a8ca8852b0a5432f95b10fda1f844dc8cf3076a0c5467c452399ee329c15d821f236656c21ebc07519960c541eb8395070e01d466583110a45155612b878d2b55148e6928d3b076a342a1ebc075199614b41eb8d2d1a5658e41888d23076a34221ebc075062a332a1eac3111a150e3618a8d0c863f0f9cbe8420f851623dc5cf41e58a524fb203ac1e500ea083c1c6838519e9083e0f280751a560e1c67b407583ca01d41ea831f197600c410d8219056202bc14980c906e614a4695838b041e39fc1eb80d70f521f8c6b682270c8a35821ebc32b06760ce49de9780841f0e2c1588031015e0dcc296852f041e46ec11386451ab50c7e18f81e487ab086c0f2829306560324176831f870a335a14cc031005e32c214ac63b0c6e340a0f2c1e519a9088669c85331a5d083e3ef918930ae0a5203ac22103ca0ac40578373005e0a6403a838707160e146a18cf71a8a56d43228cf080eb0794017829900ea34ac1c88d3880eb07940178299052614a418f820f071a34fc03a93ed1a79083e01782b1015e0dcc69b95b50ff61f8c1078cf4863f00bc14c82b1015e0dcc695838d1a6e18dcada87fb0fc6089c67a4299856202bc6938d252b6a1fec3f18d2306e60e541cc8cf3041e34a2110c1e5056202bc1b98cb7198632e4ada838707161fec6588cc50fc616e2107c645044d079615880af06e615541e986070062079465d8cbd041e0e646628645044e1f7c8c495b519860c6c659824f04420c7c64e420f997207963038031056202bc1078373029a0794ada87fb0ffe1f8c10f8227049a0974127860b0c8a1e4c02883d505323424ae08d3285330e6414c43d59a16570469f42999ab657bc68b41e58c0e15543088ce707a6079414c8d2d063e329214cccd919be112c18f876f195d079601882b106e60794126825d049e34446848d0b0e3a345c32282270fbe46244db93a31a25079601883d507ae0ac405783730a46568c11087df0fce1f8463d91890f56201c14c91a9067a1a7c0f285aa8c23181c018855507a60f541eb82b1015e0dcc29182150c2234b46a78c7d1a760e646a88645044e1f7c3f387e123121eac403880d136e46a414c8d4d03ca39fc65a8d4a8c23181c2aa831b029a00c41ea83d7056202bc10783730a4631fc69b8d43073235a432282270fbe1f9c3f091890f56201c18c8cab2352079414c86110f120144af78d59196b0974158869f067a16aebf985aa991b113c205480d99520c746a747fd9376008a303c607198d182612b8cfc8c0f335c1ca8cd88aab0ac405786070c121ff465c8d2b0746155469c47fd872a0e7465d85551a89182667a8cf719620e6414a8d030ff620344ca4607856202bc1b9821b00620a6c0a687fd19710a6e303860905351ff615880af06e632ec65883990062331432282270ffa1f7a548cc8d072a323a3fed189052915564ca87910ffa0a521f9c52d0a5245a213fc5291d4909ae2948ea5190101d6327807504d6032466582b1065609fca7a80af1ed232e213fc529047601247528cb884d701d466582b104fe00cc057864f045209ac0928d3528ae1e9406b426b856214a45fd85331902466c647407599960ac413f80af042639fc03a824d04d6323469b83f31a1101d61098e7f199609fc03a8d2b074232e203ac2b1006611a405785290ac615540ad8533038a34ac1c682e715222e7c1078c8d1a4634dc03a814d238e56d2346c49d0d1909fe69595cf05b60e84173840704fe14cc65c427fab9e0ab413f8ccb015e14a45e88c571ed20cdc65a4f69a33a20ec8c48c891a691c761cc871c9e2312740544ead861213e273fc6651cfd3a962998bfa8e3b14b4294871c97c71c245f1476f8ede1dfa73fc52d0a561924a234e3180a6047c04145578aaa155a704d04d1c760ae48084df7aeee579415890229b575ddc81f4d799af20aec15f82b11f4135e66bc8e19055e38c26bcc2b3057a3822670c2bb057e33fa5d6d18b2db61502407c44118b51c76325871c87e71a6cad6880f05310fc61f983f094f74ee453d8fa905623e6a53dc2bb056a403a4e6cdf71e21272e0ee944288ef129c23b49c98ade3fca4e3c747257d242e01894dc807300e448549bb811658ba3f4c0390fd1183e2c4860e93730aecc0244798c8e11e24dbc2b322b126b6228985a932b0de4ae9499180e235e24bdc1351851) (q (ReplayFast.packedGroup 6 0x123c3a886990c1719b4122460987962bd483d8fb720fa103412e8341205d12ce29f874709662b949078b1c8c0f43bc84f8457217512ce259871b00b21c2ca8044b3b016016629f81a5004a1d0c3a385b108122ca45898059034a0614259816782ce2c9a29fc0250e8e14fc58994f7160914fe2d58747160616f429f8ad88b7b075c93b453f8326069429f87430b8a16c4218856104061c042ae860d0b73056c96e45ab8e165d222b0c5c50b62080ca3e855d2ac5157e21890812116115ca3e95252ac514fe0d287430e8e061438d836b247614fc385852d21020d5c58d453f8e665174586452d82ce1c3c76b452b8ef62132291c64d0c961502259c71b0812355c76e446988c211941a7840c844316042099586804b17141108523004a1da49b440258b62009429182210e8e10f4204884d0966173421c90bd13665fc423444b3981610e420990bc84431d1c01283f30a5614fc3b48747004a10f4204822109662c0a110c2210ed214b486f453f8e8e00941f9852b0ed2148c2d8884d004a2b643a383f324922db2296c7330baa48fc89487d724121b5c3aa452b8e8e10f42048f4e8a471d1c1ea44b38826479485e843915b111a62098a2887e7104c20c8b6283cb07947fe420da57a0702012c0250e8e10f4204820d1e9d0f5e385944925a10e362c4860c86b31634306431f8baa0744c1d936c862b22042a0402588221d1c21e84090e860dac918838d06b20c7c20c87470e860dac21e84090b7a16c42f3860d004a150423683150aa60f24ab183d72c1e053c32d867324bd0c5620883150b6215043a385c50b821ccc2de81f1036645042fe820309662b6c5b983ef9992175445492d0804b16c43a18359063e18341c684190e8e0dac21e84090b8a1ccc38094210e325944325802515b6175496888a9115e218441b872b0b062dcc8ae92a9140500962089369082210f41e483d728fa0092108c49d0fd100960c08025000e00f412583030521009683d821102b614fc012846921250e361c6874708221714101819b07a90f5e83d83b51fe90f5621e84092f210e3620c87470e664b8c5bd435988321d1c1ac8adb16f21ccc2bc920486b31d1c3a1836b082210f420485c50406066c0c283c90e36587483d433d914a4aa218fc4110b8a157410185c50e8e106418f85730e662b6c9028b78863f1574208858d0b12080c53794b316f50c56385909684ff175439985b123da48240f5933b0ea501662c4860d2d9a0f2402c42218ee21d9c85e40259d3241ec769835903020094021803d1c9636f4056811900a61e2a106c7691eb9079612f8f8e80eb02641a3829080b30d5c83d402f805e016467286d719cd00be106831500b201d466585bd0ac209fc3bc802f08021dfa017c05900ea332c0f28221005e0c54106827f05ae2e7c3538217065614b4295852f2cce092431883710ca20ebc22b840a84ff0b5c1f28c8c841b079403a8ccb041a09fc19e852d0a5259b41d8427f80ea332c01781e5044201642b085bd0ef20e3413f86150a5a14bc18f83b106e2092414f8b9e871b0e3402c855f0ac219d413fc20d00ea332c35382170a5614b43188651062a09fc117877e84ff01d466580c9005e0794110832b04fe2e7a1c6c07519960e34106433d8a5a14bc19e438d8d4e608219ec3ef06e10c7e29685290e2d0c566a4807519960c5416b86c0862b01646b586d71ac909ae261939a8443079403a8ccb055a338419e82bb03ca016468086db19f9079602c807519960c7c0f2826b059e0e8c1ca8d35057e088436b8cc2844314a41108bfa84d70c7c106c0591a821b5c6a1402f80ea332c126802f04aa083418a82d304d50c56106802f049e01d4665831519ee0b5c19e420d805e093c02c838d005e095c12a820d00b201d46658a9107aa32ec6958d411a860e1c1ce86970cc207946928d451a7a1bc431e853308d22194420885687ab0b3c1ca95cf1a650cf6324918684d75304548402f84d600bc68980590dae3452017c02f063f01d4ac18cca805f09ac2948ced0576097412d8d091a22321cac68d0f06e633b4659802f0c8e089c3f38841233a345c1cc8d0a84d7016403a8ccb04d60cf4335831f07aa096c13a8c950dae324a1eac66b063e0e3668086d719fd0c7e10b852d0a560c7a19ec26b198e0974671427f8a5a14bc14f827f2b010a66580842515ad09fe10b852d0a560a8cbe182f684d7093419e8c8b00ea332c19e838d049a0f5413f8c8f1926325c16782bf22fe09ac648427f87aa01d4665833d071a0a6412683d7059e0e548bf8d391a6a34bc15f827e87af00bc6a08d451a560e1c18781e51a4a329c69e8211029a02b402984690a661e2441d885687ab0e8c1ce8d2a871b085c296852b0d4e1954318433d8cd60cf41308d33072a34fa19eca910c2a093403a8ccb042e14ac297803f00c2572c11d429986e601d4665829919720e5465d42998a520a6465882bb04ba096c6608c81061e563464e8cbf015a046c323838d044d0c7e353931c80b301d466583d700b232c418f824f06790c7e1eb829900b232c415d831f193a0dcc10f87e70f56035a19ec31119650c7e03a83171995016603a8ccb062e016218ac24f0c110a5612b95aa80b30f5c14c807519960dcc14a831f00b2331c1568373049e087c3f387ab01ae329c1c28ca3076a0c5206bc0ad0236) (ReplayFast.packedGroup 6 0xf2c4c2954d29491d962e28025085e08143b287470e860dac259840d29d21e2a34bc747004a0d0420685c5085e12cc3a1836b040a0bf43c54107804a1a5c3b38107062e12cc21787430e8e0dac3c441078e8e1a5c18b830b020e1d0c1e980a3246e1d9c20687af07a6009421784690e8617142d882030ac254949c496510ca2183402182f08f5f009421784692476119234bc5c5004a10bc10246758aba07442ea860d2ac6056c38086968c8f0094a8f84ab08d2016425981d10baa191c33a4689abfa11ec28d46758e8616c41c68688895701642598469095619d23d5c7430e8a48dcaa4467583a21eaa255c6750956009425985b1184a547c2c492ad16d11dbe69895228ceb12ac012846900b212cc551951f301a45dc3b744ab88d22a7401280590966175493c8871241207448f6935302b648cc439926f108e19d42c584ab0b7a2da2255c5c50b621414a958a2d2b2212ac8ba43d388d212cc02c87430b625ee41e988e9236e25e4306838d0b1625fc2f6897287a712cca7b84b3004a11a43d784b3004a11a4bdc8059085e085c30e82190e86058c38c870b07a51ebe47d951f241e238a3d6c1d10baa5d049b647ab98464b1c54e47a9894e1fa23c6c5892ac51e2e7678f328f1342f4a43908c8ee3085410b83228edf4f9c5364769a6a650c43e7471da41e53dc53b4689a41e1c6c91d870b0d1253e453a468982c63b5a1e9cee11d860f4c76844d7ac8e4db2234c0590966009423484d70b6214ac2e298910e861dba26bc4b329ee11a602c84b3004a1e2423484d70d12107c2e2989116d11a263b385c531220744917873323e21ebc7b286a90dba1da226bc02508d21d9c3c48059096616c429585c5312217543a187450e6625fc5b689830e3a1dc43d78cdd1eca1b6c36e96870dae3d847af944d0eaa3d8c32486890a3e228c33484d68ee316c429585c53122107c5b6471d804a16c429585c531222db4259841f004a11a42d8852b0b8a62445b687670f12016425985d50e861ccc38e8be52f9e228c1a489528e3b0d8460e85830cfa3ad438094df0b1a15041ac804b02ea1c7407884572ea11c761b0898312fe061c06e871d01325de238ecc1d0cfa1a4484d44698f1212cc01285b10a561714c4884690e3a2db2234c789096611a438ec41f1ecd11a601285b10a561714c488059096607442ea87470e6611a43b8871d23e2163435444698afe11a40788b4725e219fc449982924121424bf58b6706c22d5a3c4c42f00491dc6287922f14011dbe3b794bf06b2483c5cc47698b1a1da23b7c5d502b6614a3b4c5d50be609fc438471d8e662db4bf691f110e209fc35446f1afd661c20f2c1e51b5119d613f95188cc305ac0b18ab88c6f5c2435d461180124eaa304d6512d8d00963a3840900b212cc0e880250b8a18dc3b486090c2219142c6827f0fae4da49f38b648c8b355cb7246118ed217543a187470b8a16c49b4870b25a652fc45687d126a6056c1ac871b17065ed485d460980b212cc0e885d5004a1ccc30886090ee21912308c0590966074401287430b622a649638c150c221e1c31bc7470812016425980250e6618dc37886750ede15cc2c5871d0ee22a6460b8661181e176c43788731a8e218493790068ee3058c9718aba8e3b009402c84b30c6e19d40e885d50e391dbe33a8733004a016425986370de207442ea87430b6218340ad871d83d647b4438866100b2175425981d103d61f3c93780250e161f1c9c08aba8de3355c37887c7182d1bc6a4e92e318b919d62d887470e86009402c84b3081218dc33a4697b0f207aa33ac36b0cea355c38d908b0f8e0d5c60b467586d607442ea835902b607ac8f68871247219864018c168c6f18dc304464782b619160f587d3115e4b4a31bc5b11099182602c84b303a200943a185b10c122a649638c150c2316241c6827f02b61f049c0460980b212cc2ea80250c1222b43e892df1569182602c85d5004a1d1cbf045abaee22dca259c0590baa00943a187470e6616c42598c050e161d4c45688a90fa2216c4309305186e16ac5b8860925c630e2304c5890e8e17142d885ff0ed24da488f8aa68b5730142ea92ed039a182455344b38e8e302402c85d50e861d1c2e287330b6216ac25998910a562dec38581cd0ea622b43e8885b260a313c304d2c306b112ce2d585d50e8e1ccc3858753115a22a43e8885b10c24c14259911f1562547c53744b38baa1d0c3a385b125da07345588aaf25860e3202cc747096601645818b1d0abf15fca68453fa28617ba247c5cd25dd016624784b3161e48bc02c448fa41e01662e2848f00b262442598ad929ee2b9202cc4b300b22974a7b8a648967123c02c87470b621deca8f884d14ae29749078a5e891f016401287470b8a2c4c5828a61091e1da4907936915b9123e0128b050e161d1c02c8a6108121d0c2d8848f2d9a0d64a16448f804a2c143a38b13081248e202cc74700b22c0c0128b050a7e2c3ca8f8ad903ae1dec2c381a52452107c2478b0d0e1260aa247c7430b625e541c640598a7e06943a187470b620164259951f163a1c2c247836b06ae42042af923a891f1d0c38c86330c96594429f874700b212cca8f8b1d0b0e1c2c4928929034a17143998505167e17741b5819306ae182412692a3291e2244449859d0b2e206c412835b121e48241f083bb1012)))) (q (q (ReplayFast.packedGroup 6 0x2f5638587350e52224490d93c118c6160c9a18b348edf5afc858969728421b423abc70b2e9e175c1b98cab193a45e4c0585890a52178c3b78bad0eae31a40a0834f18e25a245ea4757b0161dbcba785890bae0dcc5d68cab193e32744b491790a2a07c422b845b07961d5c6468bd718e22e54177920f053e312a5ebcca3179a2f5c5aa85830cfa12342ee81971aa9328e33f90671baa096c7ee4c718d722ffa634d6bf06e65084b62806d11ee2f523b7d74f0bae0dcc6558c9f301625a48bc85150b1214a42f1835119461dbc5668099030e0a448c586092bfa1bdcbd0476f8b0e31c463485dd032619f4246876e99470dcc8bc851530165d3c1e28caf0d7231c46348acd17fe177433e848d1992328c99988a91896165c9694caf878a602c566870b2eaa447a656d0a908ae433a655c5d70b12508c291863e92ef1cd44bb921499534f442cf93d2994f161403f9322994b03142e34ca39946175cba78c9d1a41328e8bc85150bae1624ba785290bc6462c4c28609112e3286afe86270dee21025d6c985175a59bcbd94187a7e20f1463f819902f6061a64fc61d2dee18fa3abc93508a21d5a64ec5892d2a5c2431f44798b22066c0e0407780ee11e264bc2170432468237ec5e906da0da4bf186fd2f7932561b68d52992753641768b9e97c71c2c5f1466190d63e745cf41678cc2059c5304c91829200ec0a345f1857237022b2c5650be11a5e34b90231c1e0ad47e04c8fa0f23f9412d8de0991b16340db8a4a990f14a4aa697b699071bd43924c7b98f6420a640d5c9064131fe1e293f298fb3e1c1bd8eae98f73f141bb90b698bb383471444a1894e1282627cef51e2a0abc7904c1dad722dec2108b9c96a302e45a841e9839a063c95381e897b338245ec8c1d0562397a60ed02717b30afc1598e2c955f00645574a7594ea3aca548c25b20d923a6bd68f2e83732a4447441b1837260640d84bb78026001c0c440bd817a171a5ccc3332fe92de635c8f4696cf4ff426a48e991d23ea2048d2a1020202425a3c51326192c9e35c8b47164e3ca25a8c03b01d12d1e35c8f18964f0abc77e48ff964e23fc77e82bb1c012c9e77797a91bf11e266bc87889637044c0514b0d884210945b14acfacee2b0e6fb8daa95730abc15d8e3492f325e47da47898f122ae41608f969573382c15b8e26952357ac5484aaf801603a2548cf9b05663f0253ac8e305663ae2534c2bd2b2514de29b8fc493cf0af472849cb86ae420a4dccfa91d8a0dd48174979a0320ad47224973817247424aace1d1f6a0ac47d24953a16e3b641bd8fc48cb31964a27490b807e08da47dc2b71d9123a6af4900e91c73b0475e82bd1d6122960788290913f0cac095811f1bd9220e195901b057a0aec737486588424a4242fc615274d210e15082f090831844bfe94fe90733e0422c8f289057193c34547238d9a1c8cbf4480d8a1e15fc97891e92fd9201e7828f4504a63bca3f8c013001602823f6c17d037d1fae00c957e8fd30fd4a9683fa8fcf186411e47938e16143cb214791a6d216cc426478f85ee0bb432896a08d3f023c0df4601a07a096c7df45258efe180202dcb4f00b62eca059d541267e057437980530f1e1e4c3c887f1132a21a41dd405b83e648bc57a87e723ce2f0c2ea895512b2107c02d8bd90a4a227c542817d129a1c049f380b30fae0d5495b81c88a4b25644aa805b17b2479c5e185d5083e075c39d819702b6253438087030e0e149444887bf0f96228c3aa93e70fae1f6495b881f03920f7c1aa835d0d3202cc54286f3267e0584a4483bd015e015432ec65f26e914968bb8825267a0724542835501670f042c687e880b7175420f81d70e76065c2f085250af21c249a7936d1d6a20ac0b4815f114622b41af9177104a210c42f885b30260f7c34f80b300b6197429a863926e91fa61d683af080e24823f3c7eb0fd21f9a3f5cba50fd62d2457591e7175e175438587ed3016541c5db47edad165dcc5dd47eba41e2b54907870b06ae51d45a885d703a21754a4795031056161c5aa841314d214ac5a547e78fce2eaa3f4c55f168e48bc5d047e7acf22d4a147c09906a2606c144864f051d02f62df8987017602f40a147e1878a3e9c0df47c18baa5cda3d7c74707fd1e266bc8fb1202a0ad472147678ba21d9639a9344887f10fc99c47458b9e4cdc88c47438daa1b7479443f787ee45ea38eceeb1dee0ed477846979c1e0ae41608f9a8ceb0f0cc1b46478baa4e1231fd5fd23265c422b0c437139512ce31f803308e912ae2558123025635f2255cd89024239d2250c259004e1faa234c6b91c023c6415a8efc87a710c4b2c436b8e2a495202cc5152725009602c84b3095606842598469095600942e285050c8e1c72012c647095611a42598059004a1c740d0c5d50b0e523a083c5730c1a532a012c1070e66016425985d50d6a1d5445687d1249a1d0cab8864709560094217846903a21d143a3836b0ac2061491d8e370caa1af417394272996220cba38ace820f041c2e28025085e06849e687768343041c34b85c5004a54ac051864709560f4c2178469096601643a187470e6616c4101947d040a15740d093fd0eca1d9c22b86752ca20b3c026822b094200fc19190090a3a45cc5618d8f240a279a33ac36b0cea061438d8e368ceb1714101947d0b6219d23b3c45d2476) (ReplayFast.packedGroup 6 0x19e49ba800503224752107c6090ef6083c62b468f966e1d3462b8c750d1e2b249db8c230b0e07f45c887570842311c0ee982d1042293c636850727c61b2444887bf110a1bac9aa872f0de62fec5e886772f951d5e3478ac903261d3462b8c75276e308c2c387350ebe4cc445a88b70cee19fc904881f17a257841de83bf17f609041a0965c8d1f1754304874d18ae31d439a81fd1722270c4df85910336583462381d123fa1084a8188b5184647b495b920907820f7caf0875529e6070c1498bfb0d6a114c0ad930f29e918263048c570d1e1d36bf38c748d1f07f45c8871f188e182462b868f0e4b104c7b3471fa24e15bc9e2468f83fa10e45c846098c122b240fe8b912a3e31d434786030aba163c93e8c65188e1abe33e94928d1f07f45c8951f18ea13ec21694e30202044c5278c6d0a364f8c3649499110a16c42d986eb17f63d9ca868421188d18260fe8b91109a16cc9b4860918ae5f9c21c8c748c1307f4c398b9083fb1a3c0fe955917f5167e35c8f8083fb07f4527868f2c7a315c3048c7506823cbc19c8bd1103257c224fc6b9066620e47ab41fdac7a315c24f8ac90b2217840fe8c750a561dec2e486032a2a13ec28a8c6518da065c357884f110e22a42cf8bfb0d725f3cbea95e7188d167e632848d0cfa160c1a795230b3e357468f84e12d3a1b5c6b146af999231920fecb372c7a315c24f8ac90b22073439a89c3137e065c90a8425116a22dc45d920910c21f6caf081fd17f603b41b08c650b064c549518bd118464fc404c85012f7e0674b1a449f8d5e2f4424f8a4f0e3e5454632807f0d064eba38fc6af17a258f462b877b18ea1cd42c3867f18791abeb1e8c5710323d34347d63d18ae1dec63a8609a6a22cda24fcb370c120734b1e8c571f9a2f4440c83450d1e127c3bd912f18e91a3e08b8bfb0d82039c35c867386660344721449f880e0d0422f8e2f084e127c63a4661966e18269768c228937058c0c984132246518cab3428b8bd60a2a1f6c4132b0e4a542a79125105d0a2e639828b2a8631d2145cc73100621ec41b9295188e58f45c8843d2525083eb1e8b910e5a31b42ee982d188e1cec209820f18ca12349088c75087226cc66e8ac90cfa4cca107d63d1722040428b96130872484463a41dba64231d20d1c4fb3051061e27f8795194d01aeba785890bae076c0358c1b175901ae1a4806a817b433c7e582c11cb901aeba785d703b61a440c391790a2a07c4c0585890a52178c145806b000e002c8be954d0286083c1f680bd0ede19cc08081a287e30bdc1f882ec87db175c22b83ed080e3274b9643ed8d221b041878789173e55f43008dbe841f175c2c4806b22fa55340a1828b2e9e076c34881870eae45e428a980b03e214a42f1886b017a115c24d86c1041e1e24062860908020fb2304c00b00121abc080950a8937602c20383ec817b324c05e82f707e35c24b5040bd8d821a3a035d74f2d860a2c0ed8691030e602c8bc806b027a55dc053806100c6456c64196c52d360e7c1d282f71792083a035d74f2d860a2c2eb81db030e1d5c8bc85153016162429485e307da0e7c3898715074a0fc422e806b017a1b04ac786bb23221a9c3c780b7130e07fc19240bd8bc614a4ba78589301645e428a818703b65b0c145875707da1c4c1d2839f08ba01ac34880bd093501ae631842d00d6535a24dc20f0cc24d5c5e440bdae9e5b0c145980b22f214543ab818703b60fb41d2839f08ba0fc438982ef22f21454062980b0bae14a42f182a3085a1d3405e43f1ae9e45e428a8757030e076c145871f30160fb43898715084e21da1f6c6910b1214a42f19697284248a4b6286d1184e01b4435849b174d0a2eb8883ed02ee162414591790a2a602c2eb974f0c7e185430b86d10c3a18642a0804b03b625a40f885290bc61c940369547064a050c19480c507e246fc228957489371b245e390aa87db16242eb974f0c7e5c2430c86170a825c4402581870eae45e428a980b0a52178c420874d1a422f7c92e8bc907da1e22145d1790a2a602c2eb974f0c7e18542c486190a825c440ed957709361c948ad41db8eae175cc05896922f214542c4974f0a52178c1a880f11506182460d8c6918e25c4431f81770c32148c45294f106a20a2c631887903b654aa638cc1b0e2a5b04b594c69ae9e16242eb860918360d443ab80f1301645e428a85290bc6225cafe8713074a5acc22e8c69085a21e2634cc6322560a2a60dd18b074d1826ba785890bae1d5c078835119561f74b618187301645e428a85290bc618241458c1b18c6053c0c04c63a85e19cc3924c1b8b12175c3ee96c30a52178c30c86270c7e504c4204609a2f25d3c2c485d70eae03c41a88cab0fba5b0c0c385150a52178c8c58ca10c11061eba7983d030e306a61ec4252661306eba7980b22f214543ab983d184e2f1c60d8c2117af51942484bd5af1e22620c3c3492e9e175c6558c9f12d216249f883c50132066403a87dd2ef2061c8c580dd1f3d1f764c293ce8edf21ac4e48c83285d1d5eba785d706e61d5c5ea8cab193a07c45e38cac8eaf2f543ab870b2e9e175c1b98cab193a45e428a980b06a21dbc1e2870b0e6a1f742c393b725621b2459a4bd5ae9e45e428a87570e162f5c35c8bd50cfa1b4c2d695550a9e161ca4d8abf187a0f1434347dd958e1f7455f4bd7978e)) (q (ReplayFast.packedGroup 6 0xf5c5b446b38e461d1c91b863105521acc5a04d0fa3460fe21ebc70b07ae058c2d486470f82224cba243ff88721eaa1c8c5d70a52178c2e380c507fe0fec1c7c38f07225c42686d1fd24366032685d8770efd34260ee95048f5f0404671984887f31d1c21a87af23920fe2683cf911b1d340e37c87f90c193406b2487e499ff47b490481eb2f2e1d42459d177301908360cd9227116616340be8545041a0e2c9bb420d8336489c106460988de11c43044cfd8336446a3d5c7ab256933ee1a697aa99f3040421c8347040a16ccc244cf785e60e8c1784835883220d2033c29f00cd33d68d18023054a1eba679c3f52a620fea678d351185d33b665497e889db10cc08984ed09e505de0bf817716cd06b6a3581ac8ec305d40bd93fc851711f42a341db9562540c55141ada4f221cc937886f2436206c2c0841b03260a2ca3883bd242e1d841dc81ad02ba076a563c5b303965e62378c5292e1246422f9c5d515962aac56381d108261cec28192510be6209443886f107bd339e27980a299cb49d46d043ed88f6151a110c3ed28e2058c11043ed95660fb45524ce3842a085c190422184423032670d18f0d79337e39a920099bb101466a4cd98146551a66bc3c301324fa266ac0fd2a8e58d411894a699970fe48e483fe998f48fc5b44cc58cca0c92661c19d010a071a19ac335234d33060ee843329511ec68948b7c81e71ec40794cbf842a084c1444cbda97a14e2641d1ed256e320a27ec55b0ade13f265dc747086a1c8c2029763053e45841b283fb039607b406483db05da32a4114806780ce59a265cc55b0ceb05e433a46138c261e6a65bc653099d32d621c862328fa028c5b346238872188c089856f040d14ce7558f510a663d6a01bcf511d5600dc7ad49318eee1dd42b78930996710e41934cb1a78a10dc2b793ac995f10dc0ee83fe995b0bbcb7a82f299531b3c0519236994f0a4c1914c83a412320a651d07b1fea0ed48484ca18b660802649d2d50ea124ce10c9763126530fe61f8c41187e13fc6264c8983a2104cc38873b07bd320e0e4952126a50f5e2ea83d698e7488c22147f381f601ba3ddd4050521033e954883123da4824639882f104a17540e884130e764d4c969948903920f7c3aa80cf015e32243dd87f28b37166c99c4c75b046496418b9618903b16cc101465d832617540e8873b252a104c97f881d105e20c4419816102ba0d7c40d882523da4824430926f077a0f7ca44936d0eaa4cfc3798055015e1c1c34c865c98e7175421f4c71886a145436796110ad6503a636c5dd0cfa13fc945848d11224ccc0d7956e98d311647214c6584c21cba631c4272b2d315e2c19342988f08a4b5685a38b460bba61ec19d038d1a7e0bc869e984710bcc194c1b800e60fa3d9c5110c0504c63d9813097f75154a444bd18da64cfa5d6c15b114d2e9e2e085c32a192e462c2848d0d9232a2280c0ed0a012cde36c904a959303447024ac1875a4c4417949c38baa1c2c75a49c188423c8a375d5e12e7e1baa4dfc5d52f9d26f639f91fd116a4824af044e78d92139a479c41f114b3d7479e84511e9d21e639d88778baa578496a933890171ad4b5647f58afe1fd229fc5cd0e7614fa3fad4512fb11f96a3e93fd040d1efe2e794828f7b4f9c39d91492bc11bc68f692090de11e3e0928d948edf056c3f04757958222b42e797ce8e9b049478f473d83a24ce235bc33b2442520a347c0950511198636396688c1313e40514565869a5c92276c56d275911162f5877c887f4ce42d495e086bb101419ec29f30450a2e20d858106b9076e39e8255101656b20c8c41b0b02110c145921082df1c0435a84072b520eb2002c19118ea00146398b3702de4cb4623416f800a31cc0b7800518e615fc59b843f149e1594439926f03b62e44b06927d15920634af191ab17a2308c40c833c887f10fc0edc00518e606440ed443fb05a2e421aec445088e0a2e2cd941484c749c498b419183222e441458ac90cc2001463985cd04c64bbc5e8426383222e44b1e8c57077e098c623833d88023cf2145c00518e606445c8963d18ae098c62385cd0856200c437887122ee47b41458c2308020f0459b81cd03da065c0fa80ed2b2e293c97780d1287e2f445fd913f18d90a2e002855f18e5098e0028c73032248bc5c8420f865a13b20c8c191166e083c623873b000a31cc2e68263159249e443891ed241252243aa80c90d6a001463994f71846173497797cf17a25ab45fd4263841e311c0028c7329ee308c2e68431138626fc0cd98910782081c801859318ca089e33e85093051083e0028c73041e2b24b06816e841f2cdc0028c73032254ec6118401000a31cc2c0856510e621849788bd103fb0efc79e4191800a31cc0b7c28b18ad030619d8fad08910016304868f0ef6315c0fe8b91000a2b2497e8c4708264e2c6118b3703a21cec0cd85d5041e4a54527882f106220cc19d843f067a20948f688610fea4c9c38381c9248a4a2c067835d02b605bc632847922a21ef40388bd10fca19fc1138262800b1824347877b18ae2cdc0fe8b910bc626f44e081a5041e293c954883310c249bc0028c4703ba1d1c21b912724b255142ae85630ada0304379933f0bee01c4b2588f2800b4aa4419926f10c220c490491ed0baa1cec19e8703248a52243aa816102ba032c35b933f0cf6) (q (ReplayFast.packedGroup 6 0x1a4c8fa85f307e61aa44648d1910fe21cc430948d000923262b783c324391a4e067869308362e52354c6a911912e6e38087090a8a0012464c8c92c824be468c48c98d260fcc68c887f10e6218406785f3002a1044bb08365080a4584973902b0afe10f43c38b9b0e8e47d489b855b0ad61b3c654872f014608cc33b8b4d1192134426986532aba14725cdc57f0e56106c3808545291a2e6a354d3191a311a4e9248d18888755cc29b43f3819e1a4c68c887f10f620dc22186a907e5349e65483268d53157c68c46939a3221fc43791772252346443f887b106e4c0c68c887f10f620dc0678443082221cc430887123da173c2bf8015087a349c01291f50ab61c84397872b0e021aa456383f92db20db488980210a8e1e1c89b87ab0d9e11ec32d86932b221464771837b1fb5349e2af8b6e9a3f40d41ba8fb49a33033c8f380151725033ebf380ce9a2f2f9481c8bee99af1c243d6489581ce39923fed86503b204040cd922719ae5d9c2ac87fc819f17cc0679265088261dc7e188951471033e2f99265088217ccc3b80cf002a2942067d2a91062482468b9765019d345e00a8c489a2b5624bc14cbd81a22942498c5d525a517ce498843d197a345c0d385f3195e29aa65eccbd251e345a685c7352bc132f66858d15197a32bc21c85f3002a10f455884130f0e102c85e4d159a1632bc00a843d25262b4a685c5f3002a2a4c54a843d1f864a4c5454caf90fe322643d883725b524c668b887f10f620dc2e785f325b65fc44ec45f3afce32bc00a816d0be6342c53b45f3995e005421e87871a2a345c92484111912045c08089310d9e00542f94c89995e345c43f8871241247b443788250b9e0ab4bf88c8913b9345e00a8aca9a2b32bc65e4d13880a3d72657c16d195d342e7e18a6e99ab1e1c84c4cbd802a2acc7e18ad2995f005421e8caf080a610a657ccaf197710f4b834caf802a10f43c0843d252629dc2af8a6c980f174c0024b1b980e5e945d041af8cfa06ba514d7fb163653ca00ad7e7002928262bc87091979276eb9092f091cb0d0c66a4015a3ce0052442c4ff2e05005600a8d0b0882276c3848579195e2214c3b84e10e565dbc44991ed16ea174c35c8b6916ba0d0c65d4885995e2824384857908724bf41c997530b224da42d985fd033628a4442817911ca146a4edc441002a4a7c6858caf13b629ccc168d1493b7276c4ea8d1306ba138435c89d89a2b5dbc5554d13aede2772649c6b919260292687c71b08124382685ccbf0029331e384857923b132fe2bc870906764762650cca11099005600a8004995f00545c7d4bf0009221646788cd0fc906be36486ed110a06bc90d9298971316242eb984e9393110c8b1911e8b774f1c30744698b7611a24b9c4551b91253e15b95a088ef18e423b4921af4624822b1c563139124f63a38cae8d3f0f0434f493b85aa25ca487c04726e124360c9918491934584b04483d804e20f2427c24d1219189665f96ba8b33164cc1244e9878645aa153d161054d13862e8975a89bb15a427444698b5e13721eac587121d0e46328975c814b175449e4015802a0e4421e80a5034e345c5ba40a58b3200560f8843d07aa342c1ea97af087a07c43bf8015072202942eb819b2c9211a4209938b119232d2234c8cd19690f561ea839108d245e428a80a30bae1624c2788330892110c19584110f5d11a668b8aaa87ab0f541c880a503e210f43bf91790bae347c3118cb524da146a1eac3d507230e4431297012e9e11a40b685d709c2588c2a2817d0d222d343079459037d13860b6917909f6175c64e8cab171205b42c18cc90cfa213c45493091eea1b5c5c78b69091a1382312c0a508d2343a1c8c43d03e205b4234877f0b3218941c88a728c4b11a46894599814a343a234c43d03e234a43bf42a9a90a59c408f8d70821715141cc921c814b045c0f8843d02da042c15497af0efe1664234801582fa225c0f891790bae16242f18529033611e4b24921d09860f0c05280152b8601743b684d48b33042c0b68469021610f420481f10efe0aa42eb819b2c9210e465a82190426085cb7b878b295e55aa154c10b02da0aa4234d2a9309a2dd2154c2a9022e07c48bc85d70b1210f43bf86230a3612749368cb50c3a006c10982170c561aecbaf84690b5a0bc419f86250c3a1a2c1098215087a0f34403894e85530f54085c16d03e245e42eb8589087a3454bd79263021615140be87150e26225c3bf96c112760aa2085cd15087a07c43bf926302da045c085859902b60cec9548cc71a3220c2085c1f10efe498cbd791790bae162428d8c9f1a4e1b3cbf4856f0ad61c84b24810b0c1a05d4011808b022258ba68ac16d03e210f43bf8d291a2a29ca693c3c71a4d34ae0738dfa9a53175c2f185291a11349e5a696ca9a4b1be41ac4d2381765d7a66ad761080a0a7c1b18cd5064d348608d8d829a3f233449988be9a331c2c3234d0fa3ce2822154c723086a33b4318856f055207141cc838b07e916662eb979b2f5e178cb8883592dee1c8437c97171a1d13862cc84e09267175c2c489332529345ec07987e9a2b0cec638c5890bae1124499d84f10651ace93a8f9e8723479c2eb85890b0e613c41987cf0892110c20885d50e8e162463880a30722072c2e18ac703da1c0438a871316821acc15f89329a27479c53991e71a23) (ReplayFast.packedGroup 6 0x508c75a8ba306821f745b3465d983e4a7c002806b276228ca273d82d081106ae083801509ce06ac60b93b718c1139e00a8b65276e2e1a0d5c1a5002a0f240d58005030a355c38d81651dad06ae00a85d70b1212bc0d593b7180a139c8fe41ab895e06948c685890bae07742198ccb0e661d241c6815b0baa161c0c981ab309e1e6445b88a9113a4ed45e8875489cf613c45b44af802a0f5c60c41af8cfa160c28684e7092212340d78847023e12ba235c67d17ad087e0ef91b482bb10b42314107802a041c5f9815d18062a4c5af960d17de074468b415d820e05742d6849d043e2d5c5b085830e6a2d6c4e1421f802a2fcc2d6849d24c610b4206821f0f2251f41a2845b06d255f43488a2912ba421a0aeca951512315c2d6410782ba041c235860716da2e74310d50316f5181e0c898730b66076424d985d000a181c3108865181518862ea816b1411181e62894f9185d126e4cb89cf2a0625fa235c015182e31840e9d5031871041e0ae829f03a60d04213840307ea0d540838b6d173a1c2c9a192130a9e228c40d921b07764ed40edc2410cc1041e14f842708060fd4ab085b7174e0774b068cc12ffe2b4c5518749020e4d0a0e9c015170a499455d415d83b6074c1a0815d043f11ac10f849b16c62c348fe9291243617cec0680048937540c2ea87350e1652fc9a18753000a160c45185d716e6486cb0a8b770eb9087e2c885e3033661cca8b842d0b6616fc0ec8113021a0da48ab8a2930ba0f14a5180050e365bc4384821e88d711045be894112862dbc0e8873b06ae24c42ea870b114622a4a4784d7103620941ad88150a9a153c2a583e106fe0eec34e863b04a6197c30544418b22178c0cd98732a2e10b42d985bf03b2044c086836922ae28a4c2e83c529461c6cb788c2d043f181c84583b51ffd05760ae821f0baa1cd409780050af251b4a3388a311622a5a097d17909f610b4a3e85d70f1a1c0403587352426228c45688a924361ed4430875d23fa04bc54b43f9885a20840898cd2825f1b1ca8193430e5227742c186770db64f24554812f1559087e216947d15662a942ea81d10e760d5ca5f8931291e0014451854f0b06175c3c6881b104a0eec56294212d2e0f8412096150da2329a0e9c1db002a07546ab877f1a1d01ce2c885e303365bbc00a8c19136230ec0e981d106ae01cc38588290bae104468041db8bc60a7c0ed8591043e0d0421384032ac20fd422e85fd2fc60f141f9911306da006400581991c22070409e80e287e70a7c31086270df6019c03686d109d60c82112d1130719087e00a92631701076e14f81cf174e109c201956107ea076c536918d171d076e93f86fc839f005455a41ad8b1a4f54801419183b62b4a0aeca7914da540c53740cf88a2114c81b40758baa47da039c015183252fc62f40558baa588200ad1e7002a32bc039805516b9005600a8b9300e701cc02a843d08160054c214073887a0054933856f23ea01cc03a8191088101ce21e801500ea499c2b791f507a2088420d801518ed01560398fc300e601d42c38015087a126c0c992ff252a104c0ad815d02c220bc41989c910362184937870107720ef4abd872f0de60d54120825900aa19dc03880cf035a08a41d8828d0f0e0b7c1648ce919d63c0c7028f1d07aa0894057846b274906b603a801512b21972067c075002a260432e407380e60ab403a8587002a10f40c981ad10fe51c4aa0946b28e621bc439887b02c2001440d886124de243441b872f0de6104433b8071039e0fcc06784490656319402d8229051a09041dd89950f921f7c10f87871e05033e03a819328e60014aa0870110fe21cc00a843d0f0e033c3b9855b0ade2074c2740cf8b621714067820287e701d40d28015087a0f242048cd4839f01d40c981a5002a10f48fa855b309e16ccb9983f919760d54224876b07760cac1209668835b01d48f38193002a10f40d6899713322dec1eb929f0872302c00281cf0f0e1eac1f98505040631342ae856f0ee61ddc2d886c70a8231b423d8c4087e701d494f80050b66072c2e287c10ee6056caa74221832631ca0e7c075253e00142ea85870e021c4c38a872b1682476465488930d6a0cac8f692090ea616a439981ed0ef2032492982a319ed06b603a8015087a4a4c8fa855b07ae4a7c5b68005080a5d8cb998f3d07165732067c0750aba06345d6925480e7005421e8781055a01d42c381a50326033c43f94712a8251ac0d6886f10e621ec0ad815d02c245dc40d886124de20dcabd933f0de619dc03881cf04421ec44cf899d133611241958c65177608a41468241048e0eec1aa899526ee20443e487a100e61f7c51f821f020258d470e971330223a220e7c015087a1e046898075002a10f43c081a51975033e00a80cf2fce3142067c0cf002a10f43c08d1280e721fc43891ed0b9e01d40928073039e07b2067c075002a0f5cbf38c2e80eb34647e18d1910fe21bc8bb912900ea1a4c68c887f10f620dc06792db16b101d62f988c91a3215fc43f887310c21aa41f983c30452554403a48c99a3221fc437917722521a4c68c85cf019e4bbc5a446a99a323f0c68c887f10de45dc89486a90d26346443f887b106e033c501963f16b11aa668c887f10de45dc89480cf0d260fcc2f98a030d522d241e1833f252d1aa6c418d188d27346498c843d002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c1fb80bf0bee051a1d0c3a307425eca22fc7353109114e53a88e3055e23ea220c5d32596217442c87d3115207bc2d4946c858b164416243ef8e1230da1afc8970b12175c33842c58336070a097c0151701041e0c097fd2d5501ce35c8f5680ab04bc2208055058a0fac1af810708a601ac1a4807307de118a229c2ad112a03445164441825e0b141f58055034a005460b81f1030a1a4c60a43ef802a10b460b42c5820e01541f5877d034a1dfc162806b07dd0b160d282c507df0614a978004858b0ab40d2877f07de18449df86b30b12175c1568ef51bfa0b04c2a82c51ead0fbe15686b30b12175c2f197110c1a5a5c37b86f901d6474c5e4926108b6114c17c8ca287d70fac02a83ef000a05940d295ec87df015408383eb055a103c22b800502ca06940c28ea887d70fac08382ad081a04bc0f88cf116da60b451880d10d950fae097810707de01cc156840f08b210342f185d70b1201ac35980e707d50fbe083812f07de0ab4207840d08ae60b451880d11a550fbe156840f081a49f42ae844f2a8a17a422c85d700d61accc3683eb8a520ab44e688ff07d65c2467042c3857e37ea0e9c2551f2904be1eb805580aa04bc6124191855a1032039ccf116d90156257819107de0b0c0e9812f00e6041c156849b00aa0f14a5f8441000a08742c685371fa2114422f8fc72d72188202ac60706a2117420880548c0f0ab4a5f80050b1a110410e8fbd0a6f4a346728236895f041c15683ef0819117e2c685e903365bbc49a4441aa062ee20c8c3ef025e064218fc2ad063d0fbe039812f03a60b0c1f7960d08be0b0c0e9812f00e6041c156870b2686484c2c188a317160d2490d8b47172e4ed21f7c055084a60b453b42c3825e01cc0838441025e0fbc5c981d3025e0b0a220ccbd0baa07343ea43ef825e2b2a0eac1810a6d074e097801503a62e140d3812f002a074c5c28073020e12bc52241d3825e005455d807324ca00540e98c16825f01cc08381d5088204bc1f78607000a1c6c5b482ad0d8255e4b06840d0e124362303cb8f07df0ab42eb806b03e21acc07386c10c0e0fbc500957904490fbe2eb81f1055a1acc03580e70d82181c8bc87350d725784451921b044a0fbc9e08a070a22282a112c0d106660892303c2ad03365834b24840d1792498422988f4825f04bc00281850e362a7415686c102d61c2c35c8ee48b371cd438485790cfa3ad2097c06b025e0ccc4f1412f80d607c4156977b01ce29cc156812f0b12175ca5184591c7104be8c6812f00d616242eb84291536259cc368e3a895f073495786a90f96166a220c5d50d7225da0eac1d5020d0d6600a835883ab07541568015081e19121acc0d114850c7e5e494d9058b5c248c34073820e01cc63b82c5184e2e3c18f806b055a039c36086b91c010c7e0359866858b005460c81a7148e1c2c6494073984e041c039801518c22e7456982c3ac1a181a039cb8f095e01cc16282ad081a175c035858908822df4507870b1262034435c8333063e22ac0ad880506b25c4416186190c4e534c14986bd01ce4982220c2ad081a175cbd781f103365924216844128fa1f9422d836904265bdcb0742c580e601ac2c485d7095e0ab455989e901a210343858931063e22ac0ad88050d720cccb88860d058a5a5c37c837501d64222257cb8f00e601ac257960d22f2283c27d870b01a21ae41998809115222ac430880511125c6c16286ef16aa086c33b867d078a0d14148809f171912be03585890bae0ab453c8903120227a44b3927f01a24ff43c6954d2d2e03ac35c8e512946397a112cc691cbd01ce00a8abd002a2e1c9318072820f041c11284af26a24bb45f344af820e4d442578107044a1dac61781cd258e00142c485d7034a48a4956868718191dae1eb8224895f041c9a884af04490e061508c81064d089611281070702300c22f8be487030e0400282250ed6041a280c0c90a011daeb9c8cf08703089408383812d725e9c02a8cf087031dac08382250f220e042018427053e55841fa879902b61e023ccc58d0f310e06617870b0baa163420181cd084e0a7cab083f506aa0e040ad87999a4a49523c8c225020e4d445694781839a1aa495787cb260d1dae0838225002a4d4463046a9884a214a2a9c5291a4508960839351184e041c2a98acd020e073411283f3a83a0012112c10717fe08949078c4a844b100c2eb91790a5216442f1842706821a1c14f83c507ea0fcc112463da26260322a9d351002a316a22fc42500a90d7e0d286a880ff0d7c50a807f14810d7e03d8079177906ae36c933e820f041c0d585530ed62db41af81a524510d7e617835f085a117c60584212121117e1af8be5085a611c0ee863d06961df422f463d946206945d580791b7a0a7c3f887e886bf30bc39a85d517ca25f44c084031816074421091fd116a4adc90481c907be484c3aa835f0c7a1a648fe88b7103e10840c99493077a113432f82570c151dde22d8f5c8ed70f5c08347498dc2410a354c005030a1a4e0b28ede8aa7154c688465d830a1c6c91d852c8aa70f5c2a9865d0cc34a7c002465d8b1e309c0d286610bae1972330c5d70f1a10b4a3e465d8e02484cc2788a88aa70f5c32e85530b5a4a7c00293b100d628b22a9c5d50aa648ac0024553834a161c21685d70b12154ca25873524521754a3e878d0e02) (ReplayFast.packedGroup 6 0xb242028aa117e50e3e87b92c882d305a41c2c4e7035e2c8a0b4c169000a175c29480cb035e1dfc27385e3034e0e141c785359a122e021c7c1af09ce30ca1c2c0cb02d200142eb83a12e9e06bc0d3838f0b121dfc27383d108162e0429a84d70e020e1229ac6770aa25caa1c2c3af237a05fc0bbc61d196905a606581af09ce05dc0d3829b02d20b2694f8aa6853721945c041778e120f448db934f09ae102c0ad86770cfe06fc2b28a7e82d310143d6415f82be1c049b688a9309e2ad20afd71102b6234c55a40cb835e139c0bb8399072e5c4406580050a6e17443d684051626562c91940cb87320e5cb888005253e14d41cc83972e2200143848579072a0e141b987ad055a101416f82c911ae2194a458a3516e207348f98f011e72380c78d816902be032c14d453587320e5cb8880050a6a2fcc20288d70eca522c51a48d78e125bfc55347658e120e641e1948b175e0ce47964535ae221d940024177835e139c0bb8b2285ab3c7c6c58b0b024a0b546fd417789ce06bc0bb853512fe0b8416d82df0592290c7a38d8b1de637ec7898079129d14d629a899a916701f46c845358a6a1eb4202895d154d1eb63b28bf28a6b1c241e884d70816257433f971482ef139c0d7877f0a6a4a7c002897f080a30cc3d68177082210e445948d3b09e1f3c9a948b3940a22cc99e417789ce06bc29a929f000a1eb44ce81772e221c041d184d70cee19fc1488a1482ef234c46b8176933b175c2c492ad14091eb68bc8f1f1b16049408f87ad1bf639dc380897b2bf925fe5f986c116f114d6273853512fe266e00287ed1569264e20f8f3e92ff1014384895d154e135c33b867f2e4a29fa4aec709037e0e947a5453597e6257400287ed0a6925765f986b90e121d44456885b2596056c0df853592fe277a0d7c401080e115c3bd81af00d600143b3853516021d9635c84e08a6b01ac00287670eca14d48db8c4a8a6b1c242e8857915662a54be784d7115a19dc33e885b158a14d428b9734835f1dec22b8459089e06ba357c67f292506be2038401035e257435789fd12fe2c02357c40708021b0435789f313de1ae4210909c8d5f101c36084010d5e1ae4b4246af95f61abc2d6495d89224a7c00285890bae257451386b930ce1b040738e50930351f45b3495dafea362c092811f1bf661b473b44918b0e257424886b91a16228c454921b10c24ed439786c70cee1b0485844918b5a288466484ad116e12444ff93b512ee28924aec97f26e506be20381af0eca256652d897f13a506be20381af0eca2a545cc89e88ecb06fc0ad817d0bbf4e0c00241af880e10042ef895912ba17543b280050bae06bc4ec8d0b114622a490d8cc927922784b0a89e4835f06bc4bfc6b906661b0481f41af8e6a16b466481af116e2a3c4bed3b512ef1b1c1fc495d93aa29ac35c833301a240fc3628e3892b317543b280050c7b073439a863d13ba21dc54545df837e056c0be85df000901ee199807a90630d4c72146e98cfa1ba2273c83109ce10f40d38941802a2b82273c43d0efe20c44a08831087a139a4a0c0151282101421b92592a8a12bc3608317132624f24a0c72d014610f420589410656250e21c8101082a338c06f84d4928310f42058865002a298c58b858708265dbc4ed9719000a2bc438085890bae0e84ba795fd2e2246f41a683972dc520c6418890d921a24c600a8ae124d22c22486c43d08121dfc00a92fd13ee20ce00a833b089220cc4308a63286a2c22480d18d053e24f2418c83111f700540b68ae0905f0054417929515b627cc19d97da905f0054417917715c24f9c58b4831802a21944808405095e298c47a8449106220cc90487510e1223ea480c01514c600544809295255227ca480c015162e20c490488332eca23ee5c4800491eb0054198833b13dd1f0e00a8337067627b2111c22313e101ee03d85ac8b0b16143e142238446293a471c70b23991056080978c8443105411048c9884a4d82458c055160a001439a92b923c6211a44ac123025235ba093c1271bcd17c62f88d7690cb164423c839727d1214e00a816d14ad17c62f88dae908f1744a364829802a05b456b481d8016010c64a4477805a11da307d5910c1d11be237847119cd1f060058368805f00bc68d40db81b61f047f5406180c206d4c2c46f58dea59423f8c7f11b191ece12f87b2902301ec6c64805893a14823f8cdfd023239e23f7c05f22e11f9601f966e8fbb0ab407040db8f82036c7d5416782ce2a62128c55b304d07960f2825104a609646ce42519f9637141288ffc8fab431c7e482c11cb518d605681190c69036e1288db281b3193c3f7400181b2000406d402f805e3262032c06502291f260958f528f83595c12d824f1b511ed624e851a8f67129c01c47b1893a121209fc13f05c6039a3d5c4c123151e8628787a081ab02b408e84a30c72035231ac6352c591e9635c8bf48f431424524479f8ca64f623c8c6bb304232da3c6ce310f3e52c2069c7a501a51e068ff946c8ed708f4177471180765a4237bc1010872538a349c6930826106c58f46ef855a0d4a359c3b521191a4e58984211655125624a90d48ce3163c3d9464583363282307cc6718dd10660be860e8443106411040f580a603d2310c34129d9181e38890e08a6f1c2400244af8d722bf224dc6b917f90aaeb4696990556)) (q (ReplayFast.packedGroup 6 0xe662bc812f25f630421a9c0a90efd042e054807b0efe042c0d38353002a61dc5704353834e1d945c092fd000a1eb4591410b81521dfc03d810b080a4bf43e5801511ea1f3c36084af0832027c1a980050bae15141cc903e8833106400a8425149e459c59847cf91ea331a3e5c0a90efe042c97e840500f62fcc35c80e70f9e2c8c2c880050bae45f40be8b9b2d861d4424e88ad0fa21f2a3e7c0e717e61ae43848751115a22a43e893ef16461f2e3608bf306b21f2c04f968310611f2e52080a516fd042e3e580150f9e042c58b976f0009042e0cd85d70215202600a8b31167a160c33e8bd50e5d1f3e41787cb81522c8c05487ad000a175c2a2839906bd1eb6a458c328f13253426a463d8cfa18f23b2c09b08310e0667183810045159635c83591c01135600a8c32893f005448f44919352005448e44259706005457143f7946a00544f942ab940a00544f540a98ef611642f580a900d6001415583eb16761c6c2bc87350ba21c2422f88470cfa228c90d93b527821b6c36c90630a2a145c59742ab8ef60aac59d82ab080e02a403580050ef601ec1d1c70917fe1ae43a888ad1152216c43083a325922b321d1c5790132026c2bb92f117990aae054806b000a1dec20084070af2116403d87350ba21c2422f88470cee19f445185ad24361ae49da86c70db61b643608d1d20e2417c1d1813d05561e221d0d3ef11510e462c192e086bf16442eb817d06d60d7a054c77b08ae01ec2f583f701520fac1d08403084a001438d8390884b178c29485bb0b12175c8bc917d2c2a130cafe88972d2e5a4c42043a18ef617ac05483eb08ae2022054c77b08ae116403d84070d82039c0548839000a175c1d087ce8153109420380e70d820fdc22b8459089e01ec3b380050b12175c1d0917d0eca16b424e80a927be4f2c54196ed09a9109620380e70d8210043bd845708b201ec2128839000a175c1d0876516022d8424f8a26884b101c36084570f96101c20083f70ef6115c22c844f0ece001436084910ac90fde3bd845708b2113c03d85eb07ee0fac4048403108610949b482c503365feca3e85b3007a0624b0a8c9f0359109621287ad0bae58546558c9d165a332433e88b7215240f436b93b49087210c432c7ad1675210e05185910bae45e48be851b0986027c9fc85910bc657f444b96f72d265a54b3781750046154c42148098d821f2e2578f4687ef1dec22b845900f6101c36080e707ee2024c1e80050f9620e607386c10f9e0e8cae787092d7d202624e96150a2216b42d78ac3281a0c5c89c47cbb07a1eb21fbc7cb080e039c360877b08ae116403d83f7214e573c3e7c76517fd0fde20380e70d8210043bd845708b201ec2f185f70a36127404f85ad15861d9435c8cef1a6a185cb6783f68f971f2c8bc87ac8f97101c22b84590bee146c24e85ad080e039c360876507421eb63b380048ecb1ae4b64474d800a355c91246eb834e2d2a362c1a714e118f639d8eb48be74f9c4a691770e1217ca2eec3330d8220e224fc5dd093e2fc22eec1cd0e7621dc5ff4565a2f213ec2b28a95093e27a22b2c5d70b121cd431e89d514d6034437586b90666390c363954d01c2504405c832689cf3624793825f1ddd0e5e3628f468197362c3a68dfa80f7032c273807b16450b56283900511225d141cb87288197139c065807b0bd60fac16a856508121774272464787ae2d922eec5d70a52178c0d385348acb10242f583eb0aa34bf41bac1a717010b56065807b05aa0dd41e444e59aae001492d94bf15310dd603d84e706ea290a1cbc6d309c90dd606585eb07d6139c03d840925fa3044a5f800526ce5ebc2eb870b0b22103c4d48b81072e056c989879928160dd4bcd843519e90dd60ad88971956314c8c5867d1df60dd479b4397839a175432381eb0fae224c3e787292e8a332433b943f18a6482c62a42d5819601ec27382d5072d108e6ab871b030a3b5a1cbcc1107ae2ad216ac4e7019601ec204840f0baa17ac1f592fd0b2206fc0e3815b031a0b5416f8a43170207346c581eb1bf604648ed42d5948606fc2c881c7031a056c2ea8b81039a362c0f58f1f0f96047c9c6407b819617ac22b877b00aa01ec03580050e360b541c8c1850ece30b453391b91dad0b560358005037e0a660ad938280f7032c3bd845708b2113c2f58055053201ec58889fd0e160b542018b0106661ae41c842d58bd601545338b110e16103458f873b240200142c485d705aa340c7a5407b853217ac02a807b15c251f41cb840324fa25642ae85870ece00142eb95630e021cac4499209095e1d421cbc5eb00aa0a6403d8ae11e7e51f42f580550ece00142c485d72ac61c042118587072e1caa211c42114bd01ee211840312b2161c03d976913de481c404407bafea01ec6c544239e7e108c5818a5f0e1650d42c3839791265554bfa920928110a662f580550b224fa40e3818d072e100c2b2829916022c442a889fc8acb2b644f58ad70aa31ae43858333072341041c8903e853317ac02a859127d2071c0c6839708060a64bb489ef2cc6202214ccf3f17320a621cbc397084b2c7c588920f15cd0e5e1cb8adb084a3cfa1cbc39729362b621cbc4231e7d0e1621094cc85370c5caa241af8b0652820b4c5dd2ead032e0d784e7019605a41c28399072e5c44002948b2e22001438481a70536) (q (ReplayFast.packedGroup 6 0x1d407386c100f600140d8845908ae08945118bfd17d6200c287886f22ee0b541accf430c46147216ad3e716b9089635c8673147229440fdd77d2fd506c603a86c101ce167c5118bfd17d6200c28787c710e23dcc38091ed0a424d4c2c5815b0a8e130c2448f4c815321cc4308749267d01ee20386c101ce100403d86b90b3e08941c789e280f72a348db8bea80eb07ec054807500d61c6c054806b09c501d6054807b03f606c403580050af2101c2008c072a2a1c2403a86b90f4a18f45f5407580ea02a420386c100f607eca8a806b221a0e949d4961f178e441a03ac0a9080e10040d881fb00d6001403d951500ea547c384852d0d822afc546867d0d72441c9d4910c83f707ec03d81f10e3612ea0fdc0a903f601ec1e08f4c83f701ec0f880750152547c0d880050af602a40d880050802101c03a951f03f661bc5558a8d2ef6335a0fdd29f14e502a60d8807506b201ec20480a90e3e00541ba40a983620d64204807500f602a42d285d5002a30445218b810e160e640cb81fb09ca31520fdd13309f60734a1f81fb0fae228c21282d50ea502a61e4845f002a14c4054842286b301ec22f81b106b2005438481a71486324c5f984050f110d6603d845f03620d64097807b08310d660d8812f00ea01ec99781b1002a0d6455a457b8af215ecc3792fb153915ee5b4857b14e50e6600a83988b4b01d497e840886b31c241ac457b834a14c432e4535a7ce30d2296d2c902ca489442e946f16e9106637b8074836314d40d8841900ea01ec03580052a2a547c296986115c22cb459a8169832e05a2296c06b0e3600140c2923b161214b453141b18a6a106403a807b08121c7c0d8454593e627c490789ea8a6b106403a85452a3e14d45848b170acb483c57045358832151429a807b08062be438586c1095e44340f8871a8a8b10642a284088aa32b7c9f38b148a8b27dc20c8b231262498c4194535855a27dc1998419161201d429a8b232a3e2b842a2920f162d151603d9869095e42d422a90728a6b106421e840e89cb10d4ab4441980f601d42728ae102da2c8c203841889cb07c4002871f2ede2c5a244c9730f1e38121acc64310ba1f4c0b280150eb2079c0e8835917e60e8e2028c3282cf34846bd40a98a6200540b2816680eb17ac054805500ea12242728401080e01ac00285eb00aa312c8db934f159a056c1e083a3037d139640784898ece01ec22fc1f1000901d603a8a5300ea01ec3b381f1149d06c60d38ae0815301ec0f8886480eb01ec0f885eb09120fac03d81b10152101c2448005022e039c03a8ac917fd01d61e087090af221342e480750e6a117c8ef84111146119490d8345178e19fc9e08671179d1226244871b09c701ec25dd5130009122605481b100f621342e4800508021c2459d8b172922477a0d8c1b1000a122494f8acc891306c46038005015217ac02a84010e12282403a816508422aaa0d8cb3b00f6122400285790e6a057c3848eb50ce206c2244c005166a1cd40af8781279102a624480a918b50e661cc8004815301ec0f8848909c612ec61980050e7e02a2271c4890bd622c225dc4891646045c2028bf306b201ec365448980f607c400a97e7197e2d0a20cc4af2aad0b562d282d483f707eca5685a686a7138c75a42c9ac8a3412111d35117ed08860e6887882ef1434425415f8ba20012085c73f07bd018e02f806322b503065678a7a8153562c423407b82be0b240608353002a088408580a900f601c40bb8409004a088c396843703ba551405183c928fa5b6407b8139269253c48bc80930d22366438d84190e1242b2111c01515b201c44714177818205dcc16822282ef0b242c3815f01820d4c00a807b04461cb40bb8b172ede12220bbc17700f5122600a80710832104c04e89db15e5106600a8809167a13fc598422382be08844a040c185920d4c0af80150442042c054807b00e21064060840f08121224bb4911f1126452c4808222818301ec038815f0592005425d840511ea03044f786b909c231c452744bb8152057c164848907ee5dbc4998a4e8913057c164807b00e2030220cc0c105550b260af810b002a298a0afc0a9164602a4110810b02be103c204877f05921394480864685931dfc538890109c9057e054877f0442178c20c815f080a2fcc35c838f000a14a42eb8d0901522e020afc15f01521dfc110807b17020b2400281778b12175c8be974f14960e940bb863e859302a408582c9083302a40858ab4859346dc164415f81521dfc110810b0bc6057c2028bf30d721b041ac80e719362ad41c780050bae14d21c7c709071d057e054810b156a4a7c00285d70b1202a40af84d4835315ec0b281a884431064110810b083207cc4294419883202a4591441980f602a408581cd08322ad42c3874d031e069c03891790baa16eca3b84c32e15106605481a7015212242028bf306a61d1c0e6810b00f601c42f18ab5031e106400285890bae1b048e98564891302a42f984d4884b175467f44198af64b5c0b291dc836319f4596410b821602a4204877f25fa06c400a8ae10152069c48641b18362042c0548409164617ac2a880548363042c054807b081e1024591877f25fa0e6400285d7036258546558c8d2556314a0d8c0a30b22178c2eb917d22f2146c25d808d098657f444b96f702ea12240d8876d19e9) (ReplayFast.packedGroup 6 0x5fc1458c3080ff200c43892090b9a1cec91988470e02001403f891914c227d465a850b02fe0a2c590407f8b9a1cec1f686b5100621c490492330e0221cc937886123da21bc41281d103d607b40ad80c907aa2ad499f86f30cee01fa1eac2190426085c1d782f1067e0f3203fc0710c46028c65a82310516013c03f847f067e0a3443a82f104921bfc8e7439786ea1e1c1ff4395a8924db2097c397025e005402b8ad7080a2b6ca0c8394872f015c097972f072b00541ca807515fe1014ba6439580ea2b92097c07b1702015c03d8bf3080a5e14097807b00ea07de0d38b84825f015c03d8bf3080a01d41ca880310de45dc0978b71146a2c4c0cb81cd1ba207dca1f80ed082214d4367878727b904be917812f15b90e5603d8082819b077428280a301990b56b978ad482c301d459c4057855a01ec03a840b2526058402b807502da2b94644880282c3015c03d8b22819b1d1c0ee84372db2066c81591f519724ff202bc07b055a102c02b92fd00f600545c0807500f60ab420591f5019a0b542bf80570baa0054bf7887123da51fc0ad84fd2635033616a807b055a102c02b8075019a47d4401887123da175400a80a528fe056c977940107862852059c01518b1015e16a807b055a102c03a878701664a4c0d381170bb6175400a86c5127224dc43f8ce90d725504437887307da1c0c383886124de1ce402b40b387a21c7c05980cd81220aaa059c87f10e649bc430887123da21bc40d91770baa00540e680a528fe07b446a88d113be0584066818f01664e4216ac07b041f0054041c07518b101ee03d8083072e083c203840100ea0b542ea8407080221fc1ca887112ca25845ac91ed086262440cd91d728fa4bbc0e58b9f0ede07aa1cac7c7173616ccc488b5c85ab25ac5f7896d16be089421898910336475ca3e85b30fc22e6cabe84d6841f101c10782d50afe062c43f961f10e655f499442d5880e0f04200807517de107c11287b72c3e1a44abe90af089e426a112c15b02fa4d3c002420f839a101c1e08401072a062c43f820f10de45dc9178a21032e4dbca1f841117da1b3ca008778841f16c43998b9b23e1062e0ad817d28fe062c00240918baa0b52041c083012201ec041873b07aa0894107432d82b605f4a758004841f1a7c39d8075124e24ac08786b915ca083cb0f8af5065a108a1eac73b044a1cec041807b078201d44fd86b9041e1094572819b243a0f5400244258666108e20f844c87ab01d42bc85d128da22a443093ef1666586c9788af4841f056c0be90f50009020e041807b0782100403a84230d3e0f5422f820f0862066c1039881243a040c00280a3187e4d24212937a841f01d42008083084601ec34f83d508be175435c8489000a05f4b1187b716922d341078b7289131c243a8857d115a2dcc42d97590f6d117e5bd8999132e043a212c15b04325daa211c0830baa01ec1e0840107aa108c21284313122066c10385b303962e6c21f88cf119a400c2c9857d146d10fe2ea87cd100510965cc8a0288470f04200807516f628f44cc8997086262440cd82070d720ccc2d985c520062e6c2ad85930ea21de462088ab0d8e1ba21eac75700f6020c1e0976f000a48740cd80751725020e0f9807b080201d404187bd07aa21fc438887323da2184a3f815b2c3e4bcc02d43d580f60f0420080750d721384002817d2c461edc5dc8bcb0d220cb481e8459215d0e96965800487330f04203840100ea1ae41cc800502fa1634b11921d0fda1edc490805b0d22017c5e588f7065a092c35f906687331ae42988709269e056c3db961f1796016c348832d20ce4e748354083839a1754200808310fe21c48f693390eae28e2041c40100ea1ef4624407b80f6020c1cbc40715f9020e03d808301210a2e2c5828a8123100458b40838e76020c03d8091044b173420c409180ea2b9403a86b9036227ec203963b01220efc1cb41b18d72101c2ee408380f6100403a808314ca07ec52f40838362045c03d8225080201d458e880310e649bc4308871241221bc2e68911122a178435c83ed0ea2168439b87390e0e015e977933f2e261bcc9c083d50cf200a402b8613010508962178423256506c603a818f00f610040d88b1d13e6200c439926f2bc62bac1df8b98836301ec2de8075044a27ea03dc1b100f6101c546407b80f606c42128407080201d41d2840708024a7c002843f12ca25841cc8b58887f101c93c887123da5224064809116b90e964b58bef12da2d7c8db963b2a520e9400244258362063c0e684070baa10041ca858124f24e3c437887110e6206c8f6886124de51fc0f68161015a16f44b1895f0165108e22b8992872b101c03a8bfc836306c41ca880310e2482420097eb1555106635c83eda286200a048c349085e56fc0488cb4873358ec1d29528836301ec1ca81b1253e0014203840106920e645ba95bf196a58eca94800f074b157467c4399900621cc937887123da16042ea81cd031e4e3c0f680ed019254240a141b1900621c490491ed0baa1ceca448755057e06c21cac40100ea312403d85d5072a0324a4487d3115e5f3a1cac39508ae37ec35c839905760ac47a38ef32b063c4a1ccc4572fe90e56702834930ea3cbc1ca82bb1e050e3e47b895686eb162c1f642d58f7e21c48f69209087d089619981b192e65fd203dc4070802)))) (q (q (ReplayFast.packedGroup 6 0x8be08095bf051632d4311800f1286024c28c41fb844210c401485cf04fe103c46088bf13b215fc35c974703f621c41f689dd23da4824983872303ba15843a8815b05260d94380822f0c61113e9778a7c8537496414d982283f707ec4ec444d885a4d92197c87310c20cba110c5eb04410fb62e683ec80c30f140304449805255d221fc02909b51096b60826a884701d479e4191805206421f5c02907d5033e22780ce82bb01d40ae441d80525b5220cc0750f0d103e0149598881b16d4234422f805208ba205c029287910260998710880f15a42b143b180520ec21d6c02907590ece01483b2875700a41d5440580521032200c029081d0f7e014840884f300a413c43a980520ea21eac02919b50ebe0148c46874700a427443998052577a1cbc0751e410a3e1e2828e871b175c1c6438f8d1214721a8d52b2a5216cc2ae818d114e51cc0ad925500090cbe01497c8844300a4110432d8226028c9fe42cfa5de284a149c74b28810a2e2378c91269109feb1d8225a5de275a0e4c7350052074411281c884670d3c1a8963a844b477c74883df06aa1c0435a8293158108863be8f5c841f00a4104c77d08c507ae0cd9452836324ac00a89ae825f08541c740cd887e28e2052c9791572255203fce3505823e92014c07f005201d405280cd18a2100409740cd805201d403f80a5025e033439d802900ea01fc052840718062d14af08225115221840d881f3044229541a4839883630f044e789d1173a10b44c08209037e025c63c857718d505c69f38b9c819b00a403a807f014a0334097cc61002a2d12066c0a500ea00a403f8ad30e760f442038c03168a03345ce95e1114645dcb5c933c819b0294014807500fe2d142ea840718061cec3be95e1115a1f4439e812f14a90296052817100fe06c411980cd041e07ac198841c846701fc052817125d606c20f5c075165106c603a81ab970a005457240a5880e10040b8873500fe00a403a877d03560f040d88b1d17de2dec68588a3115a486c3e8875f014a1044c1c8a3c836301d459c840700ea26f45fe41ab880201fc03a8c4900ea101c0b8807f035626f453284ad15c906ae54984ad16bd020e03a80830317005459c40cd80ea033400a8bf3080a30e20b8c17100fe062c03a97e71651062e03f820f02e3100403f807502e22c7403a8401080e2fbc68588a324361cd49e093b512ee31320b8c40700fe01d45fe807500521df4203807f025e26f40d889fa80ff01fcaa1807f002a00a40b88b1f080a2c0435c8075087a1e0caab4171805201fc0b885cd24f505c60b880152e5e2b9a0b8c0150b9a104c496892f0d6e15fc4ed942913fa2bdc3fe8a6682c34514ba3412f82c258ea03fc12f02e207ac01484010316101c0d593210e6a173456d8b5914de01fc685832d0f6e16aa0c5c4070802173458f8b7d17e206ac0488ab325de28fc0c58c7f177507ae0b8812f0052316c2bf87350b9a07ac202823283d72dc43dc8b1282e304bc01485cd03d6222c203873b0b9a10649178b60825f00a40978171080e10042e681ab04fe1cd420c87350b9a2a2c0cd83c1065a48740e180050b26166c5f4427f8b9a2c7c5f88ab30122066c1e08a3f243a4b040028c430e1215f20d5c27f0e6a160420384010b9a2fac35c8e91114622b4454921b249a21843ae81ab0bdd09fe2008c4a82e305c409780290b9a09fc39a8233025e0e8a13fcabd24ca30ea119c41917e505c609780290b02173462d8c33080a2fcc35c937f1d2104be01480750efa07ac203812f02e247f445a88b724122184bf592f3173d05c62bf963b17fe05c4bf580911152607c50e420983364872097c3bf068a04ba0f5c02929c2316a0b8d7eb114622a490d886123fa4bc457b4161868e0efc097c42d08c9033603a8b1d080a2bfa03fc091140501ee2d9855d0f5d015e9219380805304bc03f801502c201fc401887b106e00a4104814d087226cc03f801500f6015c03a961906ba03344f7832f0891053600a8b168053200c43d883700fe005403d805700ea07ac0a6807f100621ec41b81eb10e649bc430886f103600541ae8029250a297a0a6d29315f500a603f857f002a0dcc1ae8a5f267e447c92381930de6112433b8071005231941958aeb04520a3412083bb132a05340b84209900621ec41b81eba52a01fe03d808300f6015c5f9835d00fe01ec619407f8afe5d1c438920910de209403f85cd00f6015c5f9873b28da0fb435a8b230b9a482491987010e7647b421c819b00f601d40e89353291200140ad80c90b1a215413f8ac72df6082411981eb0426085c17842338616132a0f5c3930146066c21c88752c624ffc118847f05e20a8c666407f80f6015c5f980750b9a15fc21c974700fe21bc438887302020d0c41291ed241221849378ce303d61cec919946d07da1c0400286b500f6015c5f9834308720404671807528fa08cc48d8a612702056c1cb9713164108ce39d834319c607449a9948902b6032443a86ff04660bc41d782a1079a1cbc33b828b00e253c437988f085170a2c1ea423399c608cc1678d2687ab08a414682f1048e0c44150860900450a2e0078231009e0bc41d7847f05460f343188249051907ae1ae8aa7131e447c9c0870107de056c1cb9713186101fe401887310c2101403f8aa7131a28d4589929f223e32d428580050e02) (ReplayFast.packedGroup 6 0x62442d98259ac9232d2119c18d012258340cd825912de0f0490e823284b30634048819b025a10c410398910b6658342e7825910064bbc4398ba110c20f140d68b1b0aee001212cc091078209620c6c091033604b42188207031a0f0427798910b8607642d986fd059d105633f870b09ad0eb619c822592e608921bac93500090b3e1ab94b4831b02440cd812d0862081cc4885b30b9e0964277818d000a16340d696f729022b1a12cc0291e79071e2c68b8e82c310b44c0412d885a04b41a28091025a0f142f58350825b10b40e3812d06561154112412d8122071c1e0812d28fa066c10385e926d216fc030960d06d2058408b85eb0226455c287832d012e147c79a8f09076a3d7a096c42d0122071c0cd85e926d2081c2df837508b60c0c0968f0f2f3e365412c82cf1ef50dd604881c70336081c0b081130a1e045c2f5851d1ee63c946c784570f910d663be973c859f1a442c997c4854b3db47b886db1e49071e2168091033617a42f5936928fa081c8eb85bf059e071c02e82a506a20c0c0968807007e3f4a096c32b01da05842e7812c854b0a9434841c7859e02440cd820701da51f40b085cf0bd6071c0df914f0b1a1a440c4804906a20cac1818807025b0d045cf80d10a1e04b21a8c77d08c90b3e014844508c10a964658a9f0b310a6e181979e84ff04d483241bb8da641820b0c091033617a40b081bb037a5bbcb06827f030a0f1415285eb0efa10b4c39947d0b7e0da4030884f05361acc800429bb0e616cc216947d2a2e043408985eb0efa066c22a91570a4e592404b8b6b0e36147c3d09100837702442f5877d25065834202842d1c250586048960d0bd609fc0c2877d033605847ae83c505360a940cd85e903765bbc1e2844b08aa4da4a3e82070b660b3c08991570ec22dac38d8c8e859f5b6c44080491d990a9650894f714250a6e0e0858d0b2600145b5871b0d223ba4885816b17450586048960d0336173c0e3914f037e15cc2c6815b000a2dac38d8de10a72452c43885ef0b9612a40b08a2a851714847b9427f812217ac3be83c100524a0a119c2190c3a084c3178717075505862ba8160830b605404841619f66519c51f40918abe0584119827f2a7605840c28091145a143c91485eb06b102a62ad87210c19024613f927910e649bc2c0947b01520a2c21681610bd61df4914829b054a02445f342a5885a0584914829b03ba09fc410927910de486c39a809127822f8214dc4032c990a2e13f927910e649bc2c0947b03ba10b413f927910e24824437921b030a058451987351a16287c201829f0fd24f048968113145d02a613f927910e649bc2c0947b02c2309c145827f24f221cc93781610bd61df4914931711c20d142e7927910e248240548e90851709fc93c887324de16040c2816128f628b2142c2a50fd109fe2af827e831b05ac3a24185850a54ec0c2818d0bd60a2c14d81030f0e32c214dc185002a2adc142850325490a2e0c28015050a53dc553428582c20614119c015182106160c2953b031a188c0b0818524523084281927910e649bc438914b0bd63d0c28c92c92a824e04002870102b6162cc319254830b063431180a302c209fc1198005030a1c6c91d816b0e163b5a13fc161153908ce119807a839f04042198326831b073c2c0818d02c249e4439926f04fe51ec080927910e24824437921b02c200549408c050866005439a95e1276a2fcc36383432cd509fe00a947b1831073e0e7818db05a11142e7827f085a0404adf95292a560d24226828b031a072c20284fb246a4454438807123da493c20a427f82c210b408095bf06920a2c27d828515662a94481827e850b05842e7829b2a0623b439a807b050a001214dd5bf085a040414584fb11d62a5c03d84210e7e480c002427f9752088603d800483fb0ec4b8683ac82c3058401481fb8bd6610a0f6d3db0009079e0148f5c839308b41d9407b885a54a403d952a82df1cec3af88b523da4adc90481c882c305840fd850f2fda21c48f6920903ce07b40b081fb044200a40b7835d03fa08945d985810a1e173c14d853e83fb0ce4112416f83da058428797ed10e649bc0fd822102de0d7498b8bb283db058428797ed10e248248f681fb03fa079e11483bf0b9e079c06496ad0d6a1d543a8827f260d079e2e781ed03ce16a40ad82cf23e10cbea44873b0eaa032440541fd82c2143cbf68871241207ec11080290b9e07f41ae844f0e761d54112829b8dc260a2112c7771e4107f60fd82210b9e05bc1ae844e82df058428797ed10e248248f6886f104a07ec2e781d129124d4c9b6873b0eaa03240ad816e83f708840b081fb086200a414d809117d507ee0b080290b9e569c97781fd173d05860b081fb06820cbc1df8224865f08840b081fb065e173c9778a18865f0d0421895292a5656fc1a8855d031a16cc65a8701001e4cac3d78004859f1c041d941fb82c208840fd8293877e0d14112d2790b025504380832e83f710c411280290b9e07ec16791610e4607742b082930a0a0d94051863124f221cc937886110e2452c2e792c9000a1c5497793812e26056c1ba8a16844b103cb1d41fba4f221c490485cf25de26fc5cf4161844210c42e781fb06ba05844ee840f089d05860fd8225077e08a42bf87c702c209fe380815b076508960fd85cf044a0d0411084310bd6)) (q (ReplayFast.packedGroup 6 0x113425c81d28023100c07e8427192e2e9c14f834107ea018419e8065002201b40f0818d000a0d0414f8403084e0fd41c382ef0d6a1744116826d253e2bda036c403084e0a7c1fa8341174e325c07e806d00c3113c4b4806106c60e1c66e88e505da0bbcbce96350d4219bc07f86d080c303f42138403053e558403583f50682178c19e83cb2fc6164403085fd026a5f94708955b2a7101b62018427053e0fd41a0833d00ca07841c382ed05de01b4204821f063a594a10fd69b00cd078610f8065ac1a01920e4c57917f101b6193832118365722032c403084e0a7c1fa9561068203f42f1833d078216440f097e30bfa0724030806509d6019cb3486152d365fe43b54065822a0194ad28bb7038101861e08327064219bc03095c900da2edca014011884e100c14f95610682325c07e833d2a3e1d1c3bd8c230a564f0c3ba801107961c8465483d907b508b61168a86889f10ac3bd8462849f11346d2824f1b5911366dd84b91f69103eb0b8a8687db585c4f44389ac2e2c42142d61715ed07860f0801905090d9630c836c865f004c1b6426d86820a7c201818d070e001417785d104d9076e0c981da84db1ad4116426384c6200a119c3c100a903f607e82098806109c1a0820883b70eec0ed875c845b1cd43848d5f2919087e19e83ca820f2f6c5a9935115e900f601e81068023007400841df8b1a077a0f4c2571b0d077e197823280230044004801904d903f620187471982100c215829f07ea1d1ca8681df03c21c8c1a0821f000a458419e822d07820d941c58389070e019c65482ed05de1b3c30d80c92bba4e8c1ec80fd2f3a322c06783ed150a2d4c0f48af487db3a9c1eec4e704ba096c6c843d998365724a12422d88561d1ca8681df08060a7c1fa821f0e460d0419e871b000a0db4465822d019e0a4a116c22d29be3cb47bc826104ae364c6458f0c845b19fc11643b994ca5ac44fd4293975652fc57a42358a06143c4fc422d800a446443988610e121ca207ec0fd2a8e58d411a94a6843f1d1c215833d080608b41e0829f0682072410f956106c208ccac282ed0f3e0bba0c6c341031908b6116833d05260f2a116c33d079610ac116433da9560ee41e2833d08520f741a580f108060f645a28a650b0e064c38592a32aaa2244363881b053e4fd4b34433d88060cf21dcc3dd06960f14078840307720fb452b8ae515ce1604951870b0b9a1cd49b095551126104436392092cd21d3c14f8267305d0fb62af8b45297629921dcc40308561d1c1ee83c501e20efc40c829f043e55841fa8cf307721bec2c5940f0d8e1b3c2af8a65166631b459f43dd87b20efc1ee842b00a90f761ec83bf00aa1d1c201821f15a203c210fc403053e543410f83f487b3157c07843b9aaca467cab143afaebe0fc2197c8812db659bc2a1800b2b2a4b32119c58d110256142a392cd02f61f9c88941c98b1a16dc14f956107ea0724aca8cad03be1bc20e4d5610b1a561492a888100964f5cb7482ec831b00a4213829f1bae4b9c1c58389070e49542a482ef03920bb2096c5eb0052033c066812d04660a4c213818c8527109c0148ba7053e375c973834107160e241c38549041e495417680470e8e5ba42ab4233805203342138687031b0634119412d819a109c096426da2c257d2096c0cf019a04b411683bf005208ce2e788270d8201ca116c0291bae4b9c1c58389070e152492a94a72aba07263298a1a825b00a463180cd839204b4066805129ee2da20e4c12d019a014439d83ed0d72200c439886110e248248f6857f0b9e2d74978832f169d04b60288b75019b48bc066855f18110336917822d019e08cc0be81cd0b9e17ac2bf8803032e4bbc4378873271e2ecc8bb886101da07240668a3917d603bc1a0812d083a31141d787150d9e13d426c86ba846748bc43f887310c22aac2c092f105262eca116d351189507ee341972883f300a4aff412d87820d14096418d80525a92096c22d012a1eec0c64111822204b20e4c1cd18fe103c0ad8411282e14040fc4195adb61f940df40cf800a415488c4091819e4262028c09100a106360bc81c8825b12644dd40fb80fa12c2048d2650121014609684d50afe04b42e7801500a211142f7887124124b4c00a812d03f63042028c05103f615fc0e8812d0122066c2e78015266a62040c6815b078e0654002837d0bde21c48f681ef019226a499a8175033656240c680a3013662049138d15046603ec1368142876f0f7cc21437d8a0631520cac1fb00a2024499a815b033606342bf812d0b9e00540ca85030bde4de4437921b08b5065600a94bf1825014602881950b9e15fc00a812d2fae17bc6648872832b173c2bf8015025a5f5c2f78871241207ec9698c0e80a307ec2bf81d1025a02440cd85cf002a489c2268099089e00142c6958926ce33f40ad97b10bde21bc4388873103620948f6881310c233244d089a5134e268c6078023126a1cac382870d06ae014420881ef06fa0ee41ee83b707b21cbc01881950e82197c0579374889f02440fd812d0afe173c00a844f0bde21bc438921b22964c1422dd1fd30ee3062227c12d002a5ec2226c57f025a173c00a972b2f623eea0fdc029025a07ea222c50f14850b3e2d182f68467008c8d787f2831b040ca61412d831a04b4048960d030a08cca5f8005059e1e4c46642cf8336) (q (ReplayFast.packedGroup 6 0x2bc40e4806b0cc107260e4806b000a2a04a7c83c1174907261d78a588347042c0088bb282170024049806b000a042ca4581a30782042c0048093069e298c1c4806b000a1c24a4a8b3a83470f2c004809300d600142f5834f06c21c6c0d1838900a9068e3488b0900ea366438790d282170024049806b000a0d3c008810b0782068c1e080111556064c99241a380d600143848a5f0e62224490d8389163e1cd40e493b327920f6a085c009012601ac00283cb00d600441b086910e3607ec9a04103981607ec7eb40ab8f8247aa049c0090022024c06681030216016c05580548217040c008809300120d3c156810b015600440498103021d042e066810f00520f040ae810b0326068c5ce842108fe524c8fe8451116e11bc82941a3ad722292085c1d10baa23e447e8a7715a65ae40cb947922624e843838703114622d445b88bb1d224adc40f87db02160ef4c09869904861e5c43e415d96f64d44628410f819a0152081c01101260334004834f02062ee44ad805b021e0f0454291b70441043e2188bb91756256c4ab83cb29f20dd2081c009020605742188029069e188cadf952b2a52028c08785c50ade08c406f877905da0c446b3415d8022024c0668103189200a44798b928207002408198770795040e0088093019a00241e583610d2210bc62484150cfe2db420f90b908ae43aa049c009041e057404980ab869e02aa049c15d041e0f040048103069e2bd4495892714ca043c3118943167e024c0c38b32820717340ae8009069e040c051807b019d040e218810307a6081c2e1856d24ae13cc6cc81a282bb083c0ae801100b6075c1e08227168a1abc5324227844e16f43578ae6844f0f041c28a6683af083c008805b02ba00241a7822715ca10bc20f81d7078229942c3873b25e222448bb881b104a604c9ad80ed048244f419042278782298c2de8ae0841f0f2c004981502ba00440c6800906c21734a7b81e1844e2c1a0aec011163a123c57540ab885a083a004c1e1001220648bc89ad078a0efc0558011081a1182004c0ab03c20574004823308c20f041f9800504c60a143b44263878201d41318a8687e746dc5438421081d0a160ad97110e020e52119c1e1034b1dec03a8620801302ac0f085eb02ba00444a38949050a2eec1198193034a4a74002935116920d040f88451001106960d283ca846708cc53e4285802205740f080ab0ef6547c5a481cd14260a140d2819707964a740028dd308e6175c2c481970f8a613c5d887d92e3a59fc5da428594fa0f040f883f3174102ae0f080ab103245e44d683c501e20efc008918d050a0fe42069117167510362eb85290bc6547c3bd80250ee61dd40548611130e10342e343f986ae01d49078a57210a547cae342858bae162452f870b0b0e064c1428b1f0ec6555456d86c707f21b2458c428594be175c3bd80250ee616e405440ab82ba07840088aeb075e2964055951f15ee10848fe9493050a22dc6cc9399000902ae52c858701562b521d7c3c115d2483c56a951f089e2bda0f0c15d00220ab40f080cd075e0efc5e943af819a09641d780f107db058c0d2876906790ebe0668bab03422ee20f0c15d03c20efc57841e1855a00440ae825903262bc40f0858701e22064a4d8565075e53dc5a2870b2546523c012951d1126172440980a902b644821d7c3570022114422b947d06d23cca0f0c1e11639096612c83bf078229640668a8484b30ebc06683ed078a09645dc844f17550fb606688f911fa2a8c55885d50e76074438592d306ae135ca4788a30cf219ec2a6854f0a96206c412835b07760f8434e860a84b303341e28bb900b6255c5ed8bab03366244a7c85b304b200121d7c3af14ca2974a7b8a5e875f0f145758ae929ee2bd21c2c73f14ca15fc1c241fb849a07ea1d6c05100a909b64e984ad13d505761a083ad02b900264c08231001201d42c485d7075d0576008826d02ba116c23083c108d2122403a81f108c6001420891b707d91226008826d02ba116c23083c108d2114424483c104da01d44f1847f884247f40c9949308fe4112244c8dd11be27a42c3929f072a4bc4002870111225c448bb817f27ce2604507446993ba161c51f87350cfe4bc499888912bb2486c50193b527821b1c1fc8a3a88c317ac02a445b84da0e2603a877b29d905761a08389078209b4008846102ba116c1e0848908d2161c22f80ab883e075cb5a80ab0e021c240ad97110009122603a905288c30e241e0826d002211443bd846116760f044e08469084247f40c9949308ff22dc237c257263d11a619c89d288c3297c4f98b1f08b6161c19c867f25e24c044488b19243625f21ecd617163d0e2613683d90711117e19c89ea88b7297c4f98fcd15b50e2603a81f108c6001438d8411085e181c1c443d984da1dec00883dd07b21024226844f8842526c2a79360889b0ce44fe4409867227c21ecc26d0ef6114403a904508420f621eecb1f160619fc39a870b0e52224490d93b5250e4f041edc6c715b60fe458c43d9849a2c44385867f20a25a7c825433d95620f5c605426d891e0eb452841e183c227ca131c4211149093e52f826313e508b6066821f8abe2c0a0f0c7931605074e55896b1147906365728b1d241e2c3a07fca3d1462483c50640fd89de2c0a036c4e707ba36141308efa80cb0e6cbd94061849e) (ReplayFast.packedGroup 6 0xa41a7952b039640e4497810f044103e60668093001201ec008818508060d3c58f891714be337c11040cd80f66054008c0cd0012024c201802900ea0fac0d2400981f2024c03a807b069e10bc1178093080601d40148009019a063419e801113262db2066c093080600a403a80cd0346024c2018029021503e603d8361012600a40128075069e002421780f901324fac3bc86cf0d9a14649fd916e81f301ecc0a809300ea100c014836101fe24fc2178025069e0024348805b02ce056c08180050b1a05d40bd8cc3070203e40ae8fd3025d059e0df9401010a1de436795c90c1e14648528ff704ae40ea081c093080600a403a80ff031a4d3c08140ff8126100c0148075019a03fc085415d820a3362087cb1f14ce4aec588410b80f6033456c8b030b9a16f452e836103c103fea7b810a81fb27dc0288a508197163444089852cde561204ace9702ce047c0928dee81231b7c825407b81fa01ea045c08b187901ee065809500f602443be890680f701ec0d680cd01220254114834b0012032c60e815d1906090c3eb81708197065404ac07b012a043c104809580f606a404a8c2507ae2b2a008c1a1002102562178025012202540e981ad00f606a404880ff038e3094298834b00120934156870b1e7e3d2cc0b8f31076a3c140eb8ef305ca09a406541d780ee23647a091c51d51074e21780910696002422e41c7800a52fc5b68c0b29be25320d6c091069606b20d4c091069606b40664107968a2c3c3858735089e2c74201960d0852299488f81a9112101ee03d8107085a02441a5800906a101ee0ca807a821b0ecc0a983aa80f702440838227049a0ab40128095021a24944948b1d161e299439d83570e16161c0c99435291e2244449889b0b2a16742cb881b104a0d6c409920900f62112086c21f29ee2c2204ac42d06960024a8b819b072651f408697a501462a0c29381eb012a08ac2ad9395051106965728b45163a546c5874107820e089c048834b00121df40e395f303a6075c0d2818c820f089c0e38107032a075c0c681a30b7a2c0a0e3c091044e00240ed8229038e2b9458e93e70fae1f648a5886103f210fc0ad817d074907e60cc8173083a454438093971665071e11480090b9a200c437917703f210fc0ad817d038d07e60cc8173083a4544380857d0aa1076e113818d0a8a143c0eb97ed10de45dc9f3821e83af2b9456c94f715b5074e4f9826d13f9071ec0e800483530a7c40d921b07ea0d540ed41a5834a1cd4939859d0d5106963fa8b1e82df063c3ec926f0351041e52f8a6529ee065452e4091812203f603a809380123cf2048c00902de0d040e3809115ea069407e800906822bd40d28429020d02460048093038e05bc048800914b22bdc2c085cd25361a1c57541c782de0d040488009035a016c218845d0052071c5d58a8507da2bd20e3c0cd15d653dc57441ad801225d20d2c3eb08b905be0b780090efa3d320b7c227012205bc218947d034a03340e980cd28fa00241a098411e3e0da48f79686834b0ee412780090682610478f836923de10220b7c091044e05bc06680091e7a5fd4014833901fd0656004842f308105be24783b881fb10b402d40938d0e0332048c093001201d4048834108ce1dec22e84110bd60654113842d16922b545aa85d5048902460498091085a03f2048c227032a024c0b780fd0122069400485eb291608cc02a41a5834a024a048c00900ea280c19c809082df024c004822702de066c2c885e32a3e5bbc21694f3122624b4b7584210cfe426a0b7c009012601d40ca845f012203f603a80092cf5024e113809300b60d0407e80cd177217541a0800902de1044218824517b505be4ab895b03d607e42c68293000903f657a8aeb29ee2ba421681f88127089c07e80cd032a00241a081ad082210b42178b7b173a024c2ea816f16d906b61a080cd0012610402a81c703ae066c9b4947d2a2e475c2d9810d09de52fc0029649035a3f4cb75812e83af10545b641c79332265c5bd8c0b038e07aa07ec195044e03f42168ae081fb075c1a0800930821194bb7800503f61df40cd951730e603f42d994f7124e06b20ebc009163a2b6c2169841045906560eb8009032a0d0411381f300b601d422e842f044e17cc9a88bba83af2bc40cac259039a0024118807506821174208819703ae00141078195048253ec1de4259846201d4004834108ba10bc208819704b2098c1078195048253f41de4263800a1c24b0b844d0cfe41049af903c84b3002403a834108ba10bc208822707ba0f64119c35f000908c61138233046109160b78054848717540b74233819a0d040048233085e1df41f58466846703341a081f30012610407f83391e3d08c6113834103e60024118818d31265b4caf942318afe20340f989f30cfe1514b709893085e27f2113c0090d0d06562eb858d06be23dc0ca8314841f175c8bc858d11961a44b6b84c10a461fb438c854083f72b942e689eb15ca19fc287982883af1c240e685790e56506c9b741c98e8e468c1fd4093973a113c5bd407b87760f841bf87510cc61a6412286410cd90046558920f14ed0026156801101260934004881900d60964078807b019a0684624407b8022024c004881900d603c41df834f034601ec49594f7122d068e2af818c82172c742f68b1481270024049810b0346))))) (q (q (q (ReplayFast.packedGroup 6 0x8ae0cd83c30cea070c0458173065a089eb158022844711dcbe6883a84433d5c77a82bd1e41042635681b0801f003c084421f801e250a10ec00f130108660078d14841f003c1ff420d801e33ea104c00f19f107ee007820c83f3003c9ff41eb801e4e220f3c00f09b9078600782a683b7003c31241d7801e58d20eac00f2345074e00793488393003c95e41c7801e494a0ddc00f24bd06e600791548363003c3184023801e008a03fd21f2fa60adc03f41ad80121b040788073007906a612f8ef28347003c0e44195853e00f20c4c941170102ce24d8b39001202ca0c0c189030203c420082e7005210642214189830203c420082e70832254a0c0c0f108020b9c01484192ab65a548898c7a82d70b0c78f40f1830203c2096ced520fe0de485940f181e23e0422b8f4681cf0c3c0a1401d803a0024014957901e2223200ec01d01e2002401e84570b3d007600e812d01e2002401e81b91de60f9c0b5401d869203c400480e70039060600486b9007905ae0b5893b030240fc1608e3883030aec4f3416b94d226e2096c009080903c600486c081cb0394281850714a10396526850f18dd038678e8f03056a3812067cf031e760ddc7c340cd911e5f62060c33f0079007e00f84908147084c10b806b0c56187435d407b842e084cb5e94d9007901ae1778f9d0079007e03d801f08b2002401e821704262c9c315861d00121af200fc07b0146007c109821500d623a44a2406b803e03c400484650822084c01e82170199007e004803d0c5e085c10982150c3a0864067801f00d6262c62e816b076a0ddc38c8e331fe101ae03580cf00f618bc006801b0c3a03041e2871910da0392060c01f019e119200fc06b019e01ec0048213003e003400d82150432112c06080e1051e0752060c009007a085c00680c080d701ec004806b00f604b403a855f12ad05ae10b8213042a08644c58c5d076a3e2c7c482b11c0d04b610a8009007a087410c82130e390396004803d042e084c00f800d04323e647d183790302114a067c07b014711547a6407b801200f431582170426187435e8e3c8043003c10b9468802f305c00a8b0e801f127c4d5800f001218a430d86c32a96271400b846d00ea3e7c03d400f923e0024aa58009001e18a430d86c3004204b411f4021801201ec00ec009007a068c22c8010802f127c29b801700ea18b430d8717001e18a44b489ab0d76236c004803d06665804072819520e1005e06789ab019e1e1c30d86290d7618b438b80a308e2007400b9079221a0cec370910b11b64e7cb764017802a005a00ec16b003a00820b5c0cf0f0e186c31486bb0c5a1c5cb00816a80430d0c46d401d83121734a41887310f6218441b801d067e0014bee8950803b58fc01e4017801e008400e801726c506260d880cf819e247a0b5d10d2c0a00a486d40cf801200f406789b5000a18b430d8717001e00840d480290312260c11f930502d6216475d844111520b043a841a9801200f406789b50c5a186c38b86290d7a5dfa0cac19500f506961a1803c8347002447f803c8343128c6e74195868a08ea03dc03d031601ec5e4418d97b20bcc01e418b85ea498401e41858afe21220b0c4b71e0500f657e8161030a01540b08afd03160634298803c831b00545f9877b0e362f8c7c3418b97fa061657e81610afe5fbc439886125462f7a0b0c16117fa2bf400a812d17e5058657e801517e605841e081e7002a2fcc3bd8bff007a16b438485d526a219f42e5815b058a2d720b0c03d0b5a15dc01e889322964b2454640958e120e849b6406b884e101201ec005012a00f4035818b17e500f601e816117e600544f74161807a17aca8f816100aa27ba0b0c03d2a3e289c2d6867d22f213ec0c289d902c2524c5104161aa3e289c39a896717224d6204ac005007a175c2d688290b062fcc035980b13fe27bc513867d0e6a270c50f81611442061404a89d8830b16b424e983c82c31cd44e18a1f095a58945cd89d8812b00f403589ef012a4d445134095807a01ac4f792ed143e231c46285890bae1dec3a385fb184602544e3403d807a058456b8161030a00f42eb801517e614ac5b085ad0e6a19f424e8583138660f45ab4161830a175c0cd964902c214ac5f98015121232d20b0c1850bae066cb2493d50bd6062c5f98161259e01520b0c90902c1062e00a8afc830b16b49d88a8c812b1c541c7403d82da2fcc01e80950b5a12742c1818516022324c1e8af8830b4d445ff4095812a00f49a88a950bae1624c2787d9007a4d440e6967f18024ec4c228222812b00f42c485d714b61d8c580403d82da2fcc2eb852b0ef600f404a842f0be62a2c97696b117ba102c5cf40958b12175c52d92ad15f500f62eb8bf30ef614ac215965b2cca162408b80e70bae17ec03a872122c21d1c08b84e519520e3c38a983501520bfc18b803d012903fe19580ff020505c60c58c5882cf005459a412f92960054482410fa0ca41dc88486e521fd042e083905d20ce1b548344107820e1b7c36c906e820f06ec82f41039f261b74371910281ff1b6c37290fa81f30ddc77940cd9e0630ac1578f1c81270ae480c407b85fe0bf430440119e063e041608e0480130334004809307d603340088009012600a403a807b069e041a066c09300f600440c28029161203e40668093001201ec00881850806) (ReplayFast.packedGroup 6 0xd4480540c3802e012406140c5802e00a411b82d7018725c417640bb83d607e2034c39f078e0e7c38d853d004a14a42f380eb018603140b580bb00865a5c00f817b00d6099c37a83c902ea32d4011811100d20c8421a81e329fd05ee1a387dd018105ae0c5818d05820d6a062c39f2d29030e1cf9695073e009438d853d0a520ad42f3801f01860b0402486f5048a06541e481b302ea15c465a802303c6126465240c3873e1c6c29e80eb018603141e383c9018205ec16740c5832a09140d28529004a179c00f83c7079206dc0d9817530ee08640f18111018a171a061c39f004a1c6c29e82b50bce03ac06183c7068e0b9409440c3873e00942f380eb003e1c6c294853d2dfa04a417e82fb05fe1bbc3bc83c90ad605d40bd89bb0046030c8b640eb873e5a5c07582350422002422a816b11fd0846108839f079108d61cf821123620b641cf823504230e7c38d91c52d2e01d40db80eb05a606b4119878705260a8438d85311ed60ae4781973d0422508a169c53101e203f41e8807504661e1c0ca8f1d1f023dac70288670fee215a15ccf031ed65cf46ca87a91ef50a765e1801515e9099600186048473084c10b806a844717449a541918a365d2a07ec19101f9080662a80ef1701058e0cd8201060e4da2096c33f1785020684783791dcd014e1ae8a47002a27f2016c697062a2b0c096802d0be209e472582b9203900b6096822315861a5c01684a7069208e415c84b31fce20b480e82650f46005c16b8ebf06063a3408c80530c6a058c04042399c3e38ac1328e4b0052005c16982d7047208dc72a8df10c32002c1bc971f0606391c41d83051bd20dbc8c48e5307a20a721a4c12d235a088e561869704460ae480f83552039088e56186971c9a38ac1aa834a825b2b0c34b8e51212a09e41aa85f12146129c31c812d216661ac1328ffb107a21a2096d09506aa428c00b80290e02088c16b83490259088e84a801704ca3fec387822286c31ab4350806a86bf16242eb95650df21fe41c6435d86ba4b9400b435d80ea1d6c1f589fa86b70304b6d435580520b4415340f3936e047c02980f30ffd00be014802e86a30494250434f86862a621a6c17d30950d2e84a82b91c950d2611b823900160d921a2c34300aa2c12062c0c52aa601aa054c721222602a21a1c0151611087e0d2821e81f7143407d412b808a04aa112c2252fe9069e0d681a6866708cc0414109842e0422075c0eb010508eea6c823a84870ea400f412b86e62072094cbc90485048e02e802081cb03940918de3025239d2091c12310c5049e2558f251cf6047c6c7411d824e363c08e83331b01049e095812686831c4cc28433f80a22bb214ec69b01620a7219ec1d507f90ca60b5823285b746b471242b39c6a0acc737416b82d600a416d8457065238147c082bf1e5d05ae01482db065205ac7a34333913e2252084c66502110ca6014969701d50c7e13d82dc85ab005416a8af485e7157c00b40a7893a029a178cfd5094e368a15dc1bb0ef10ad629d871a823b048c08e8d748257048417841279bda04ac0934203a9ca38520abd36b0df2055c1f1820284bf3ed4765837b20f1073e0e7801682ab18040aa825f1f5103e67a580f91e610a8e0148234851700a41e34285805200241e3423580120f220c0cd1f1d95020e04182bb002e00a400484192d2a033a0aac2610c01020e00b81812ab6020c15182b5005201d4004911306da055411a87872c4e0f1c14580992c0d08d60148017079206020e7cc7d1e0503f600483de81cb3c946ff811b1cf5020e03a800902e203f40728015010608d2072c00900ea020c2228c58810701d400480e518b203940418285056a002417b807507be073c0d540e5802e060400483df010613ec15182b502ce5a6c082814505e609c464540838106039407ec4fb05460ad4287967300ea002407e82ab85560bdc52140838012020a0b3c50302ce0df2072c6a109f6005c014807500120c7c30780e5013a026c1e78180863f1e443074315a04242a415c8e4e85ef49a400b42f5802a299a179c32507ca0ca200bc2f300ea00a4078801685e700a417980f118210bce2bf82f3087a0f7c00a802900ea5f9c9498b1085e72284078802916ca005456c42f1913e37b408c8e3e839330e400a8b1c8217536c0e4410383d6080207fc10b01fe1b8408142ef87360e1c9bb42ed9c9237cc1bc8e70807b54d401e42cf859e00f2004c009007907f60fe803c843f087c01e42ad855a2d42175c2ad19dd0b9e15684ae85cb0ab464342e3883a00f2033c06700790836106803c85c3330401e42df86ba00f216ec2ad12150b6e156865885b30ab455742d7855a5e8a169c2ad30bd0b46156927481d70ab407542cdaec600f2165c8c300790b1e156967683af075c01e42c5855a573a161c2ad2ba90b0615694d4857b0ab48bf42bb85ce00f215bc2dd007908fe156823e856b0b8401e42a785b600f2151c2eb00790a86172803c853f0b4401e429385be00f2147c2e300790a2616c803c850b0b5c01e426d85a600f2134c2c70079098e166803c84b30b2c01e424f854600f2122c2a1007908a6114803c84730ab411c4237855a08da074c2ad01d1090e17b803c84830bc401e423b85da00f2119c2ad080108c61a6803c81bb037401e40df81be00f2117c31f07e200f2116cd9922c9)) (q (ReplayFast.packedGroup 6 0x2b5497e81fb08f203f43e184c3082608b20ddd69b0bc65a0432885d70376154a09fc1ad0fd604fc1aa95dd23961e1cb4082fb0696293a1aac5e5067e17dc2fc86f10b8a154a1a8c1ad0efd0d2e19d8396869300ec01f8128865f0cbc1254347862201aa0cec19d233107160cc817303890cd620b8334818b06b4062433f835a1e1a03fc1ad00fd08d6174802a8013002411a409180120242068c00901a106160048184814700240514239801208e219ec00906c10cce004833c8657002424a42e180120b820d1c00903450ca600487d486430024408407b801201ea01ec00900790c7e0048d6683bf00240ef412b801204aa18ac0090fe10c1e0048ec685f700242994037801200da05ec009017908be004822e831b00240c642f780121e2a179c0093045078600481e08253002409442ed80124582175c00910a108ee004823a85cb0024a5742db8012388216bc0091a7d0b4e0048e6285a3002486542cf80124302163c0091cb10b0e00490c28583002482342bf80123d4215cc009217d0ad60048e9c8567002486b42b180124322157c00921b90aae00490d0854f002473042a380123d62150c0091fa1062e004818a8537002477a429380123ef2035c00900d50a2e00483fa850b002481842818012412a13cc00921a5099e004905084bf00246e3424180123f3a11fc0091f5508de00490488467002472d4225801237f2110c0091db508360048e8a83ff002478341f780123c820f9c0091b1907ae0048e3a83cf00246d941e580123a7a0f1c0091bd5076600483f483a7002473c41cf801240da0d4c0091b790606004909082f700247474175801243520b5c00920a5055e00481dd08660fea0aac00903c904460d683c8821700247a940fd975e005457540f38012437a078c009205103860048f3c81b71b7c04040d3800a174c2e540c580125e2a061d4db060e51f2057c15b02e9029600480da81070b0c14f408180123d5a03fc009308501d60048c7480e700544fb405380124332028c0091ea900ae004807280530024627402780120882012c0091eb9007e2c6954d03cd00760aa816a802f3d140d48d8a801308fc004802b00a6005c014801f054e0a840854017847e0024153805303e6020c015801d02f6020400b9043216a370c0139024802f08fc1514009847e002401480170792044200bc051047e00ac0d2801d004a056c02981bf0102005c0c0815704bd0146029802b047e0cac03f8029003e037c012815b0012007403a83c905164c2c02881d280eb014c015808103e605ec812823f010642d400e8dc3004f01d40808e9a804b009411f800902f6020401480fd07a2029405783c9004e4092057c05301fa0774c32802a804f08fc041802b022e007404090b51b86410c01382931cad0296029823f001203f40ee80830056020401480c3018a029405790b4818b014c11f800901fa0774015801d010200a40578dc28187014c11f800901fa0774015817b005202040579024814b014c11f800901fa07740f9802b005201d405280afb0ca0f22052c081014a3a6a013c0af004e034c6ed40a580a604040154075816203ca028d86503b207fc4dd820c804b014c11f800902f6020400b802900ea0eb401280c31db2029420887730e42444c49e80508187014c014823f001200acc3b83c8814b005c11f800900a601d40408029075a428476c843724960142029c23f0012014c00b80a5018a2b72052c23f0012014c17b80c280a708fc00480750056005417981f6809307acb05402b805600740bd80811c0a3c746ca80fd07a203c40248119024a3a04797805301c23c0c0418f811bb61fec3f1829b2b39014e040802b1c0a00746ca80fd01e201240928f2f047e0a9a024c08100a61c7c155402b81fa0f4402480a5003a05ec04081cf0526020c78e8f032e7a3e04ad7802a839f012411940a584660a82024d6fd001100ae00e80811b2a020c0158f80803b044402481e3003a00a41e38049039e078c052817b0102005c014824d05020a1c78e8f2f1ef63abc7818161006a0abc9be981701061f7c1e8900d1f01073e02481e3014a073a0f1c029232d0126024823680ff05ec040807e814b06dc01483c9005205ec0408009063e3c74b30822480ff02940f1404982f6032403f8083009209040888281050901fe040804902f6032403f80f10665078e0418240809300fc01480c904f2012404190130102024e0f18f80809300a4163817b0102012483980931c8905ee11f817a840700c4101423f81e208ca11bc0811c0908d68248b37209d03460688e5e84330d0c60842118a2e12120fcc075231a00f20f1cf7b0dc23cba0e7c081039d06860d08dcd21c6129c87341a18342372c25490e4834312940d041b384f60baa0d5c2531fdd02460d586e3012106ae86286e120910616ba18f2082f7065407e41758b0217d2062c70b018905ae6df8db11b35042e0cd8101244e042c0a140e785f2039a066c1ad162615fc066405180a2272c0e4411181023d32075c0c10641031603a82f7030a06aa061c07505e62ca2040c07501e21e1a024c32b110601241598e6500520ca416880c50186399c11f864f1cd6395c18f826705b635ea024c32b057e0ac486d902d002e0ca488680eb009225c404040eb857e436c01482d121e608fc11b864f220e42d418f82671bba) (q (ReplayFast.packedGroup 6 0x944c48319040a010c03ac2d502ce3dca021c10300d50066035823b0c5600940058019067a033c2d9807501c608b41648327026a041402185d72bba0684081c3512a2a5a72071c00b0026067c0ae40cf8a5e01ac35186a5019e08b42f4953e819f08ec012833d064e04d4082810105920df4021c2d502ce43a2014c06b005214bc0a880e3008603168c785e3018901d63158989064e040c11640438c56189c035823b0052038c012801300861a8c0a98333029e0cf430b835100ea1c5c2ec80cf0bd606b4086815702bb04041134157845a0b24191832721da57bc13f413f820204ae0d3818881c718ac035823b0052054429786a30bce1a942e380130086054c199815b01c601d42ec40e38bae177a03ac5d7070900a6315833d00d608ec021802502ba0c9401481d72b72091c1da805a804b08ec03586a300fe055caee833d004a01d43f5862b06a204fc071832d0c8a557c09541578b120eda095c06b04760cf403f802500ea189c1a887eb0d46055c1b885eb025504fe035823b067a01fc01280750c4e0d443f586a302ae0dc42f58043008e04ae0b08897030606b203ac7eb0c4e1a8c0ab83710c565c8c30b820f196610e403a89892c6e30a419694e70b1e11e444b8251037604fc0fe812b000a08641bb925b069d009611d8c1b00d601fc35186a5067a185c0128327016a2624b1b8c29022a225cb8782970eea539c2b5940309e204fc002817705434a7c1ca429781fa01ac30f8351223903c60b582c301e20a8414b94c68523141c59a402584761fac313829106e210d41a88024852301ac11d807f05ca306c31586270d460a441168351066607c4021966d07610a4603f806b047610d40c181f106aa45e20c1c23b18361fac313806b0c3e0cf4b3684490762010c1488183078656ea172c7eb0c4e0db41a1969505c90ede2f185d70aa50ed630f91a500d90ece6ec8a911fbd0a46021862b016a0574888401d8522007402d429385263dba0d0c1a103210ad682b84a720b904866c782b502420464119422589a203f20b3c16702e103ce02986dd01e504960928224875f045cb7e42bf83e6014425382be8503079c1d7828080cb0e74032402d831609dc01642b9825219441d240e5828e039403942a9862608ea0a1c1430551039e073830f05530aa403942b18cbe094ca9e4235846a00a2149c2370dae0ac20d4c1a90526096c0e742218442625415c43af894e0b021d6c29b04ba0142113d4db044d07460e885d500ae4b1400243aba2f24fb21a1c34306c10ea614e822902210e9609496a104750e8624980fc86970e2ca00407380e60d2a1cbc58f01f90e565318393802a07221c8c28705390e3e002815f0e120d121c4c4792f7e05e401143458b9607240b28176835b06b41a24069835a01a21a7c1ad069d08060d68200831306b40c44167835a059a0b8c1ad02e10e160d683b683fb06b40fe42c9835a0b221c0c1ad09210dfe0d6869286fb06b4292437b835a203a1bcc1ad07d10dde0d68d5686eb06b41e3436f835a23ba1b4c1ad18b50d960d68c5486c306b4608435d835a2e021adc1ad13510d2e0d68a42866306b455e42fb835a30ca179c1ad16510b9e0d683ce85ab06b43c2429d835a0f32116c1ad087508660d68b04841306b4b6e800b047a60241c3963103f90816435828d00b5026e04d80fc8323133c07e409f813e03f20c3d40d01f9019e391843500cd05de0d68b2280eb06b40c38075032203f42c1867d123210e43118b2509fe05dc0cd9369196a16ccb248005251608249c14177835a061c03a8623164a10e407e8a6102ee290c0808207040a31b42b793e082ef06b40c3807514c2188c592817701f901d603a80fd0432087e002873b0742211a10cc0750e76064407e821f0b0619f40d685d70baa3ad44e18b9b0431087e0c885d70b1201d40c38057039306b455a40578baa07441ca933b00ad06460d6807507a20eda0c3c0fd0b0601d40c394cf0e5d061e33e80fc80eb06b407e822d030e01d41fb81c903222c4c10f93b1154d087e0d685d5043e188c61a421f835a03f433e850d033626342c18439196a4da42d9964907de30dc39385cb041322640ad915f190a11e20c8c1ad00ea08b40e4801501fa061c1fb84390c464ec452f93690b6606420c3d82d035a08b407e81c930ee06b410f867d0e5a30d4589898d154e4d340c38005175e1624104421f8e5a005458c848d0b0619f427f872f1132457c444839100e2087c1738331110908b62f680fc83f7063411d81f58caa1aea0d7c0c100b504b6910923c81fb03f409641978de20b2a097c6b92e460202096c1ad18a503f600a8b2c81df1a0428697c680b706b402d801501de2bdc20d812f245a0a72077c0ef035a04bc3c3812d01fa016c21c8724825b06b409787870e3e03be02d812f05a9016e0d6812f025a016c0d6812f025a0a740d78b4b15da21fc4379177039a065c0fa878709ca2f0407786eb142906be0d6812f025a2d2c5e2829c825f06b40978015177d04be0d68aed025e1dfc57b92190e6a106c45e9617035e20dc5798aef0bae208c3e18446825f06b457681fb15aa08b407e84132ede04bc21c8180845b06b40fd8ad515da4bf40ee82f3086e0f34c1687c325ed07ee0d6816d15d904be0d68af30bae2bb409783cd078e61441a6817d0e0207c4ba5816d0efe) (ReplayFast.packedGroup 6 0x13b201fc03f012e1c04003807f0b12175c92a95fd004f05fc03f85890bae1ec429180270182016c0a586811165025e04b810f000e030c0038c07002a19f41a28004818701fc2eb8589002a07440e44097800e01fc2f181dd007e16242eb86f10596016c03e8290811b07740cb403f800e03d2006c4330079001e0cd942b000e18740068213042e18acad986bb0315001e0cd807f2856164406c803f00de001c04b838880df030c0cd942b043a008c1968301011a047403740d980fe1644115805b0b0600bc0b185b30b865d2c11881132ff60c2427c848b0f2a03ba013d7090cb6009c035812900f70914ad9401b80360034ad9807a817f17f4085850d072d02c64a6810e8133026401b403f833650ac00c803f2f7e07040bc95b3065a050a01fc19b2856006404b808d2b660874113802305520bbc01f40a7ab660692050c2cb021d004e00981a88107059c0854045808e078201dc1f7024a07ca01bc05b005f07dc017803704aa07fa017c02f007601ac0f98045049a0364b6b805f85261d0c79586e31ef900ee022824d035a017c01d81f3008a0ce409e824d274602ac053403b849a017c0f9803b008a19246688ccf1e3e040c7928083029a1a2c33394c901561fbc0da80a08157026c14e408380be011432481f3049a00bc01b850d0d1a04cc662405f83ee0114126833900be4e8c19c8083014f5e4c7a4408383e600bc01b81390649017e02281f3005e08ec1268185035a026c1d4402f805e07cc01b81ff04aa07da017c02f006e0c7a02ec0b92b6500be01780e0807f05cc0cc81c2805f011480982c5007e0934041864f03fa00bc058805f029e04fc072805d024602fc17783a90412026c2e1926b0229017e01f80ab036a017c05340b1858a06f41d440aba0260f5432794c90d1900de022827501f2093401b830f016202ac070403781f20114126814301060384055803681f307dc02280f900d609348e140f986720114126830f0cd6322c07c81ad01e20cfcb9e40f9824e0522022c1f7075a0384126804501f2047c1748655031a061418781b302850636126826d006d047e07c804511ce0c6c188829681f303e40fb404583ee038412683870156074c01f82dd2d460112055c38704ae377a022c0e1070e0934022818d032a02aa022c24d01c20e1c0fb8045047a185408f825703a7074c13081e884af186430a832e83a73c2c12a8d90823f07dc1268c8b01f307fc12b805081630c6414b4037852e0c640e98297063606140fb82b503e6050c08f826104b6037c0a480371e2e3bb407c8f12806f02c4070805105460a6cada866b121e193cb6e89230ff61a3441f8036856b09d4028831b0db60a8a14bc2f703b2043a07cc66b0c9e5b74203829d0d1a03e2148c24d0d0206b40a58d9085170d44301427f81e245e20d0c00b04525b7a027d54d02fe45f44c281a1009d038e3ec886124de038a025c041009611e2128c1010285093e08080df0285023e0808148810b0214047819b0202089a07cc01901360702065c375019603e2096c3a109ed033600a850f067604b420980cc849703f4b1481a6846b0e842794117822e5be2118c1170f6908b608b88048143045c0504219822e147208ac1170229052e08b8f1080e7052c0394147828e01ca0a4c14900e505860b08072813b02740394089811201ca04dc09b00e506960d28072842314540394139827201ca0a0c14100e504ee09d8072827b04f40394105820a01ca080c10100e5083e1188072810f021c0394133826601ca07bc0f700e5037606e807281bf037c0394085810a01ca047c08f00e504de09b8072805b00b40c640e785f2039a0c2c2350309068e17681a283fb193cc4341ed893a12020ebc49d090d06ee24e8482835b127434840fd89a603f20d3c4cd01f9068623e80fc833f130407e4183898603f20b0c51301f9057625a80fc813b027407e41578d0a03f20a9c47b01f9053e25e80fc829b132407e4145898a03f209fc4c701f904d625f80fc8113022407e408d811a03f204bc09701f904ae2c580fc823b125c07e410f829a0bea086c2f50661040e14396d6819f033c29b40f5802a19f41c740f181fa145c0394099813201ca071c1ed223e5e5c9c040cf8bae00545cd870b06c102460488080818b04740a2807280430634010814280eb133c07e8075018a0ad46db40c5894612a46da4075899e03f482e8db9094a416202cc507052200541b24043861607da01ac51101f9002e127800a8053385c6f282951c0d0046b918010804b364ca778f2c8033164c07e401380da57bc052400b867a00940058013196604aa009c13f0049002e012806b067a18ac11d800b00265adcb9181d680270064009833d06a2043a00cc61f234a01aa009c025067a08ec09a8325027a01ac005862b2e46075c123805b0026145c07e96330d020d441d9401386b2016a005c06b0c56004c005852f00320754062806b0032004c00583d10476187c01480250d4a0cf434a861705b2010c09e8135064a092c1268059006a08442fb80f0806b0b5428c849d1d023cbc7818f1d1b2a3abc01a878c80b3045c26f805905aa3a047c28f1d01ea3652021c02500d61a9419e93930476004c00c82d907a2187c19e869500860c94125824d00ea175c1a8823b00d657740784043847601ac35180190026002c31581d50516)))) (q (q (ReplayFast.packedGroup 6 0x540058411008a016c124804b009206e41704045808a092402d4045882208540068017002a002c0d8804b00b6091c164819503b206e41b380450475012e0e382ba802f194c32680fe801b0034025400f860a0d1a006c015001a003c0cf8183049a0a7400b401d83b20072025c067001e01fc07881af0095019e00a800f026a01fc07880670182016c007807f01e2067c0c18135002a019c147815506060c52033c6530bc60e9402395dd2b6602dc2eb86f0801b038403f800f00e2016c0788183026a11cc03981c100f21c049b580672e3607c444e8351106e0034087802708265cc203cc07300fe01c402d84732e22019e33f806680e701fc038805b08e61aac33f807306866144033407386e60dd2038c07f001e03c400a80c10016012c032c6530d75017603595dd0475003e33e800f26e20142007c041001e01740d2400f8082011c0078143045a0414ade404b802a012a02ec67d0182016c0d688b2809704a4035804700b9003e0078026804b1ec402383a4801f005400780250f6207b402385d70b1206941174025802a194c32681a5025201ac00fc8e7027a006e1888204801f0cec007804104d61ec42eb85890cae49540ad801b0b0a0e5200dc1b701c1003e118832107020e5447d819b009650cc0dd95b326ce003c18a401580ca005408880e080130a9400486e50dba0aaa00ac06506862204026865b27da1ec404f807f0bae01c413b870b002a5d2c13f802512f600ea00ac065110201c413b93ed00fe175c32d804d0f62027c00a82130d56504c0e0801f2d2a006a038c0651102196c02687b100e21aac1a1870b1e9501c604f81be80cb08a403f805b27da175c1d580650f565b42033c0050a6e088a031d6e700b5001e00395c480ab001c101404f800e0352024c00706fd00060038000807b001c1794027800e05da010d723065100762b3810e8037502c0e081990041005600c858d03ad003621a803c800f0054003836100fe1c2c2ea800d0bae162409785e3003a020400d87512ab65c243789695115a22a41c681cb0fa220540ad911303de0e0c06580c9043603041d2401d800e01fc2f5801506c2015438585d5001a04bc35a801d021e4b4c45488612e36016c0608027002a001c1b0870b06ae135c3708284804f01fc2eb800706be492c3cc401d80fe001c00685d70b1214a409785e3032a10d4175801d03f200f40d18027015206748e080eb03bd009e006807f0b12175c00e812f0316029c035401d930a55340c5401b80fe00342eb8589000e178c04096950de25c440a8956c801b001c00a8b8f06c1001e097800d00b6001c017400d809e01240068007003601fc013809f0452007404f8397038a08a4bb3808b004609140d0982100d5013e02783928093013c00a81c9000e00341e1805b00fe033c19c867f09ae1ca40878899111201241a8907920da07c49af404980b60ce402480590d9e019a024c6ed0d8e019a01ac4f10b5e17f2003c07f004e013c003803507420e54031804909e5018e18584f1009316bcba540078092013c006800700fe0054002839506ca080402c80c100b6033c2bc867f00c62244a464063800e00541ae85d506a50126027807f0bae01241a683948093013c1ca802702a6001c03f8015068205f4c28870106ba02c4003801506ba0d6c9a8837b059a0d2c676402780920304024822900fe01c42eb8589009e003400a807302fa05fc1b785ff0016009c6e995fd0e261c541a881db038e018c08b402780e20034039817d004d01ce0278015039201c403f9711112e1c4c2c485d706d601241e1824300e50126006805b00fa01c403c817d009101e602d807100fe160c44b8473001a5f0407d4073845203041e1800b0362092434787b080e301c4114804f001a0054039815b03920f0c17180c107320e8c035807b057101ce00287090cfa034a038c05b0d0606b4028404f80fe0054027839700e20d9401a83a10bfa4f941454071801a001c00a807f06ba063c0e680e3287d013e9d8800c8093052c0f94037821e0654035400d80fe0034097821101e2001c00a835d06ca069401b80050b12175c017805b0452002c117863701920b2c5fd810e806f0054003816906b90036006812f034a01fc8bc80c9002a00dc07083c3000a11040b281c8801b04bc006403f813a00da006c1a500e601c40a380ed000e026403f9179000a00541ae839302de4e42003c007001a0124027812f007e037c0d281010472536c0a48023010a022404381ad053a429a01fc007009204bc0d2803e809f04bc07b80dd034a051a024c07f000e003409780f10422069411c8049196a00541b2846b06d101260d280df06920942006c07f000e00340978049009e0014b0c810f00fe0254078404f834a16242eb9709009e0e9c02bc00b0d75013e0d280f10f6210941274049800e0402006c007025e0694003808f000e003401fc101028d0036003807f22f204bc06e80df0266536c05180230092022410f810e800f001c35c9723075e0342003c05706f6030c002807f0e6a001c686810e800f01fc01f8397018600142eb804f000e0e5402b837b002a0d6c2f181dd08660b840ca800d011a17041b1805b012e0cb405d833900f201641b280c72782032409888b880af01fc00380c3000a175c01f8397072a0b7c02b810e8187001c1504097806a) (ReplayFast.packedGroup 6 0x93438086770e52226c926864b01be007c6d387b110be50846e98531067e00cc7f1807721e5007e00f871b04fe01fa00fc01b0022007413e82b901be01ac05c828701461c0433b8729112648241cf838b00fe192c38080f1072e007c389815f049648cc2b6811d0046012c0ac401f8212017a00ec01b0022192c0d6935f0d16016c01494210cd60e74055806104fe0cfa00dc01105065aa4014801380560692008c0290026004400d96950056083c048813d001a007c00e88e6803f08440b0833f06550076b4b94210e361b44034801c803700a4009839d025e083c00d865100ad006e0088029073a004c097820f00d6007c03f839d002600a4008812f041e03fc035839f0e02006c038867d1ba61ca40af8893241248cc050401b813a006a008c029002600bc1ce82b9041e5c8c00880bd005a0cfc021867d01e20082017c02900265a5438d94212d2e00ac10782b9002a024403f88e70422225c03486d08027004c02d802f02aa0e74b6d88810e36007644b807e8027016c33f8045003a0a7402d867f005e05d41ba839d073e0f5402d83790eda405c0ce83010025007602385e7053a016c33f8029005e0dd41cf839d07160b5c00e8379280606740248012808f0d44031401d87660be400e402f80b600a4017829c808b0d440ba4033900602ca017c6b1013600bc15c8141008a0ae434191792d0202f40d2402f827600ba018d723034900a600c802680075c8c014863b00a2097400180310db60a2402782a704660034163820b0fbe465414a831105b500c605680548007014436d8033008e04e473e8033008e04e4028802904ba18ecb91828903c600c402a800306220ac41064047ae460144014825d0512560c131867700b100ce027810a8053013c08580510db6560c77f86a700ca560c77c831100a25c8c144958300523bac0198df48053560c01481391ce500a602886db2e46560c1318029009a003402382f0809b014436d9583009e0132014c0510db6560c0278029009b01347ec402980a21b6cb9182892b06098c33b800d00a601741888817005235fc6cf8d731b2e00ce019855501ad00a633b89910052379474184a11d0900a6718879b0f3a46543d380d70051017636d8fd51b463a1c70d803304c238c4b8280d680a75c8cac18263040a0c7477f4051ae46560c131823f2e46098c02882891bf10146b9182630cee01440298075009a005a029c0510c76560cb9182630cee0034029405980b6039c146405380da079c14082c104ca0152028c63b2e46098c02880ad000e01541b9824d0d06026c17381ce80a35c8c131804f02f604e411b404f8dca013c06d972304c61a9c03282c0809b5c8c1318066808f19dc00d40438db21b7c15982ff009e1b9436f84fb020e416c18b80470252196c02682bd018a010c3d8809c808f011c05c80e8809f1b9436f84fb0cee11cc251819100a2014c02c8107062e3a5402782ad1c850166021867708e613ec25181911002014436c86df026e0bfc751804f1cd9014e02884a30c721b6436f800100a609641348e6d1c320c1471182530071014e02180510dbe1b9431c84a30002390c14f8fb109f6041c33b84730322027402d831103550146b9182890dca098c31c84a303d60006021803308ea460c000401980b2010c00c805b0cfe014200cc053053a00640d696eb00a6016c085802f02da5b5c0c4806f08f205e41ba4053884600660b8850f025e0cec0858219045a00341d0805300320174039809f27d2089414181f680e7066c02d802f0226058c10385c31d5901760c4883502e1014e02c817100a620d40c4405382e2016c287810b0432014c3118171066a01740864059825e030419d81f6808713ec287850d00b2009c0b8833b017e16bc0c38043046901c602381bb0f62195cb88406785120c5c062405d87a20332029d13b021d012e0ea810e809304bc0d24045867e543a020c33f02e900d600c809b034d009641581ad0cd20e5c0d3401780920094006801722f206ea00bc049002e010417e8045004a03040d2800d002a00d402d80590096341c4c4818b22f2576a025d1792c5100d60248397001a0e8401a4049802e0694024850f02e1012619f800d00a501060208017034a14340068048808b005c181800d034a012c020c00d0215009600b80c1034a003400a80470082009418182f90316012c6c7804500b5012e2868049825a0162022c26f0cfe3a8408c8e68804b00540068017034a03040128041008e0114b54818b05fa0482022c50d00b2057409684f105fa5a9c0c54025802e03040d2800d002a016c0208d070a1a143c02c83a101fa0e5c0b84017801a009407f8017002a015a012c025049a003400b81ad268e009400a8145014900960068017002a002c022877100b6012402e804b004a055a02ec00d06a203cc0b54049801a0022022c045001a005c0249461002a081475b800d002a04a402e823a8093011402d801500920034033805d00bd019e11d8325008e01c202ec28906260312024c00d002e00541d28041001a005c3d88989013a01ec1924045801a005c00a800b00ba0124022405d808e010411d830f01890116022800d002a016c033805d051203fc139818080bb01741938071816a56cc08291790105019e00a800d04760c3c06282710301012618686bb00d5011610a800d002e)) (q (ReplayFast.packedGroup 4 0x4436c801d068619fc33e805b0786000c00380190a6e0724afe812b0a8e064c057803c800f016c04e802f0321000e3639723002d000601480310016007cb9186b50022006c14483a50c66194c3858343000e00a400180270002417401086e6800300b40c8809d00b60cdc720800120b1001e00f800b00365c8c14483a50c6600a427d870b06865c8c14486b500061b9c00380270043221c430833700b60f0c99f8394800f39048348faf062e001c749401d8e16007a00dc23b004e006c00e80210216006409e800b057d008600e80270032002c010802f81e201fa00dd723004e002c00f8011003613ec010802d8a1205c4afe85368043006401f819080175c8cc1080212cfa5a3c0054021b0421a9cb54827d050608ea00fc01f0042016c016864904fa0a0c1d2402d80223de4010805b2e460304017801f006608ec008802d1e5a0c5c0f2811b05a500ce010805b003e09ec01d402f8042016c00f801104f25c8c107800303f61a84016c2670db60aba010c24d2d52004401040238cfe069483540218cfe09e200fd68f2cfa5c8c0088029003e0084133824104f20b3c37287b305a204f412f4021ad1e59f4b91800b3041007eb47967d003b5c8c00dc65300ad0046008801b00520074b9196950342608200ec01b0022007413e802b0572) (q (ReplayFast.packedGroup 3 0x19f436986e1013a41d40078204802b43c47f091050cfa00e2005c003002204bc00c805b066e1c240114009834a00da001c011000604bc00c80010022083c00295fd067e024a003c00705320004008800900b60cdc18380190091002613b8081060e1b841104007825e0004008800304ee08a41a1870b0102099c37082788007016c33f8175000e0cfa000c01f0a6e000c00081f50d4a5c8c00a8655003e0044004839b0e160d0a004d5fd2b1e151c2ac812b045a56f408284f88007000432a958f2e460adc005800880035c8c00086c7002e000a003d5fd0009000e00f80110a6e57f4001800b0081000e000800b003e) (ReplayFast.packedGroup 2 0x38403f800700220004afe85890bae00342fe4001804e006400380030cee00040af80050e124d2c3948473112648249198009004e0064001864f04fa06b434580f10cd2009401a8390800f00040154003805200040018013005600340484003804e000400880070006002c00c812f041e0934384801504f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34234 : (runProg 6 (evenMask 217) (s34234,get4 s34234 0) p34234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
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
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h38 h56 h60 h62 h64 h78 h80 h87 h91 h102 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s34234 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R (R Z7538 u30 30) u64 64),(R u1 Z4 1)⟩,⟨(R Z772 u80 80),Z4771,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1546,Z5493,Z1546,Z1546⟩,⟨(R Z2485 u80 80),(R (R Z6928 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z163,Z3774,(R Z7695 u28 28),Z163⟩,⟨Z1032,(R (R Z4944 u38 38) u102 102),Z1032,Z1032⟩,⟨(R Z1778 u102 102),Z5962,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u56 Z2647 56),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u87 Z334 87),Z4118,(R Z7842 u64 64),(R u87 Z334 87)⟩,⟨(R u87 Z1179 87),(R Z5101 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2056,Z6338,Z2056,Z2056⟩,⟨Z2946,(R (R Z7305 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z506 u78 78),Z4451,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5269 u38 38) u102 102),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2249 43),Z6736,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R (R Z7394 u16 16) u64 64) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R Z7592 u28 28),(R u65 Z32 65)⟩,⟨Z905,Z4802,Z905,Z905⟩,⟨(R u27 Z1585 27),(R (R Z5625 u38 38) u102 102),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2512 113),(R Z6950 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z188,Z3868,(R (R Z7747 u28 28) u64 64),Z188⟩,⟨(R u87 Z1071 87),Z4985,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1847,Z6114,Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z7158,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,(R Z4166 u78 78),Z360,Z360⟩,⟨(R u87 Z1195 87),(R Z5148 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R (R Z2101 u102 102) u120 120),(R Z6492 u64 64),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R u107 Z3037 107),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4553,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1350,Z5341,Z1350,Z1350⟩,⟨(R u45 Z2307 45),Z6788,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3357,Z7419,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R Z7650 u28 28),(R u65 Z65 65)⟩,⟨Z936,Z4859,Z936,Z936⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5720,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2529 49),Z6977,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3976,(R Z7780 u30 30),(R u65 Z233 65)⟩,⟨Z1114,Z5023,Z1114,Z1114⟩,⟨Z1875,Z6214,Z1875,Z1875⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z7223,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z398,Z4249,Z398,Z398⟩,⟨(R u87 Z1229 87),(R Z5178 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2202,(R Z6586 u30 30),Z2202,Z2202⟩,⟨(R u45 Z3125 45),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4627 u38 38) u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1451,Z5375,Z1451,Z1451⟩,⟨(R u109 Z2325 109),(R Z6844 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3433,(R Z7449 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,Z7675,(R u65 Z117 65)⟩,⟨Z1008,(R Z4911 u78 78),Z1008,Z1008⟩,⟨(R Z1674 u80 80),Z5782,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2588 49),(R Z7006 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4052 u78 78),(R (R Z7796 u30 30) u64 64),(R Z294 u78 78)⟩,⟨Z1136,(R (R (R Z5065 u38 38) u78 78) u102 102),Z1136,Z1136⟩,⟨Z2017,(R (R Z6273 u16 16) u80 80),Z2017,Z2017⟩,⟨(R u56 Z2853 56),Z7270,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z470,Z4326,Z470,Z470⟩,⟨Z1279,Z5221,Z1279,Z1279⟩,⟨(R u107 Z2233 107),Z6694,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3236 u59 59) u64 64),(R (R Z7372 u16 16) u80 80),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4742,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1491 u30 30),Z5436,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6883 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3489,Z7484,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R Z7560 u64 64),(R u65 Z20 65)⟩,⟨Z776,(R (R Z4776 u38 38) u102 102),Z776,Z776⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R Z5600 u38 38) u102 102),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u49 Z2492 49),Z6933,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z174,Z3829,(R Z7701 u30 30),Z174⟩,⟨Z1036,Z4953,Z1036,Z1036⟩,⟨(R Z1782 u102 102),Z5976,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7081 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z341,(R Z4130 u78 78),(R Z7847 u64 64),Z341⟩,⟨(R u87 Z1183 87),(R (R (R Z5119 u38 38) u78 78) u102 102),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u56 Z2066 56),(R Z6362 u28 28),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z7314 u16 16) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R Z510 u78 78),Z4467,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1336,(R (R Z5277 u38 38) u102 102),Z1336,Z1336⟩,⟨(R u107 Z2269 107),(R (R Z6767 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3317,Z7398,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,(R (R Z7604 u30 30) u64 64),(R u1 Z37 1)⟩,⟨Z920,Z4827,Z920,Z920⟩,⟨Z1601,Z5637,Z1601,Z1601⟩,⟨(R u113 Z2516 113),Z6960,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z192,Z3876,(R Z7759 u28 28),Z192⟩,⟨(R u87 Z1083 87),Z5003,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1856,Z6138,Z1856,Z1856⟩,⟨(R u113 Z2718 113),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z369,(R Z4171 u78 78),Z369,Z369⟩,⟨(R u87 Z1199 87),(R Z5152 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6526,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z7339 u16 16) u80 80),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4558 u38 38) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1354,Z5346,Z1354,Z1354⟩,⟨(R u45 Z2311 45),(R Z6797 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3375,(R Z7424 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R Z7654 u30 30),(R u65 Z69 65)⟩,⟨(R u87 Z969 87),(R (R Z4868 u38 38) u102 102),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5727 u38 38) u102 102),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6991 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3998,(R Z7784 u30 30),Z247⟩,⟨Z1123,(R (R Z5030 u38 38) u102 102),Z1123,Z1123⟩,⟨Z1883,(R (R Z6237 u16 16) u80 80),Z1883,Z1883⟩,⟨(R u56 Z2795 56),Z7234,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z404 u80 80),Z4272,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u87 Z1235 87),Z5197,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2206,(R (R Z6598 u30 30) u64 64),Z2206,Z2206⟩,⟨(R u109 Z3150 109),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z617 u80 80),Z4656,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1462 u91 91) u124 124),Z5384,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨Z2329,(R (R Z6855 u30 30) u64 64),Z2329,Z2329⟩,⟨Z3439,(R Z7455 u30 30),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7679,(R u65 Z127 65)⟩,⟨Z1018,Z4921,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5795 u38 38) u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2604 113),Z7022,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4070,(R Z7807 u64 64),(R (R Z298 u78 78) u102 102)⟩,⟨Z1140,(R Z5075 u78 78),Z1140,Z1140⟩,⟨Z2025,(R (R (R Z6289 u16 16) u64 64) u80 80),Z2025,Z2025⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7292 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z477,Z4348,Z477,Z477⟩,⟨(R Z1301 u91 91),(R (R Z5239 u38 38) u102 102),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u107 Z2237 107),Z6702,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3241,(R (R Z7377 u16 16) u80 80),Z3241,Z3241⟩⟩,⟨⟨(R Z693 u16 16),Z4750,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1498,Z5455,Z1498,Z1498⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6891 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3496,(R Z7502 u28 28),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R Z7569 u30 30),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4786,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1572,(R (R Z5609 u38 38) u102 102),Z1572,Z1572⟩,⟨(R u49 Z2500 49),(R Z6937 u30 30),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z179,Z3858,(R (R Z7733 u28 28) u30 30),Z179⟩,⟨Z1041,Z4960,Z1041,Z1041⟩,⟨Z1807,Z6002,Z1807,Z1807⟩,⟨(R (R Z2679 u120 120) u124 124),Z7112,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4145 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1187 87),(R Z5126 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2080,Z6382,Z2080,Z2080⟩,⟨(R u62 Z2965 62),(R (R Z7320 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u43 Z521 43),Z4520,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1340,(R (R Z5286 u38 38) u102 102),Z1340,Z1340⟩,⟨(R u107 Z2275 107),(R (R Z6774 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3324,Z7405,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R Z7634 u30 30),(R u1 Z41 1)⟩,⟨Z926,Z4833,Z926,Z926⟩,⟨Z1608,Z5708,Z1608,Z1608⟩,⟨(R u113 Z2521 113),Z6967,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3880,(R Z7763 u28 28),(R u1 Z206 1)⟩,⟨Z1098,Z5007,Z1098,Z1098⟩,⟨Z1863,Z6174,Z1863,Z1863⟩,⟨(R u113 Z2726 113),Z7189,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4190,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1216 56),(R Z5159 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2155,(R Z6549 u28 28),Z2155,Z2155⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R (R Z7343 u16 16) u28 28) u80 80),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z593,Z4586,Z593,Z593⟩,⟨Z1358,Z5364,Z1358,Z1358⟩,⟨(R u109 Z2316 109),(R Z6819 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3388,Z7430,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R Z7658 u30 30),Z88⟩,⟨Z992,(R (R Z4878 u38 38) u102 102),Z992,Z992⟩,⟨Z1658,Z5746,Z1658,Z1658⟩,⟨(R u113 Z2553 113),(R Z6997 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z261,Z4009,(R Z7788 u30 30),Z261⟩,⟨Z1127,Z5046,Z1127,Z1127⟩,⟨Z1887,(R (R Z6248 u16 16) u80 80),Z1887,Z1887⟩,⟨(R Z2834 u120 120),Z7246,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4284 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1244,Z5202,Z1244,Z1244⟩,⟨(R u43 Z2223 43),Z6622,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R (R Z7363 u16 16) u30 30) u80 80),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4708,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1466,(R (R Z5391 u38 38) u102 102),Z1466,Z1466⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6862 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3456,(R (R Z7460 u30 30) u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z7683,Z141⟩,⟨Z1023,Z4927,Z1023,Z1023⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5822 u38 38) u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2616 113),(R Z7036 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z315,Z4084,Z7828,Z315⟩,⟨Z1144,(R (R (R Z5080 u38 38) u78 78) u102 102),Z1144,Z1144⟩,⟨Z2043,Z6304,Z2043,Z2043⟩,⟨(R u49 Z2902 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z484,Z4432,Z484,Z484⟩,⟨(R Z1306 u91 91),Z5258,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2241 107),(R (R Z6715 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3252,(R (R Z7385 u16 16) u80 80),Z3252,Z3252⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4755 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1506,Z5463,Z1506,Z1506⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6907 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3505,Z7510,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3570,(R Z7577 u64 64),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4791 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u27 Z1578 27),Z5616,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2508 113),Z6942,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z184,Z3862,(R (R (R Z7740 u28 28) u30 30) u64 64),Z184⟩,⟨(R Z1065 u23 23),Z4981,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z1828 107),(R Z6066 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),(R (R Z7128 u28 28) u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z354,(R Z4150 u78 78),Z354,Z354⟩,⟨(R u87 Z1191 87),(R Z5141 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R (R Z2096 u102 102) u120 120),(R Z6398 u64 64),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7328 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4536,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1346,Z5298,Z1346,Z1346⟩,⟨(R u45 Z2299 45),Z6781,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,Z7412,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R Z7644 u28 28),(R u1 Z45 1)⟩,⟨Z931,(R (R Z4851 u38 38) u102 102),Z931,Z931⟩,⟨(R u87 Z1618 87),Z5712,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2525 49),(R Z6972 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R Z7771 u30 30),(R u65 Z226 65)⟩,⟨Z1105,Z5015,Z1105,Z1105⟩,⟨Z1869,(R Z6194 u28 28),Z1869,Z1869⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7198,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z386,Z4215,Z386,Z386⟩,⟨(R u56 Z1220 56),(R (R (R Z5167 u38 38) u78 78) u102 102),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2178,(R Z6562 u28 28),Z2178,Z2178⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R Z7351 u16 16) u80 80),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z606,Z4604,Z606,Z606⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),Z5368,(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R u109 Z2321 109),Z6824,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3412,(R Z7435 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,Z7668,(R u1 Z100 1)⟩,⟨Z999,(R Z4905 u78 78),Z999,Z999⟩,⟨Z1666,(R (R Z5763 u38 38) u102 102),Z1666,Z1666⟩,⟨(R u113 Z2557 113),(R Z7002 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4016,(R Z7792 u30 30),(R Z271 u38 38)⟩,⟨Z1131,(R Z5060 u78 78),Z1131,Z1131⟩,⟨(R u109 Z1930 109),(R (R (R Z6258 u16 16) u30 30) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2846 56),(R (R Z7256 u28 28) u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z455,Z4295,Z455,Z455⟩,⟨(R u27 Z1257 27),Z5211,(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨(R u107 Z2228 107),Z6678,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R (R Z7367 u16 16) u30 30) u80 80),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4736,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1487 u30 30),Z5403,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R (R (R Z2381 u78 78) u102 102) u126 126),(R Z6877 u64 64),(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R (R Z2381 u78 78) u102 102) u126 126)⟩,⟨Z3463,Z7476,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z158,Z3763,(R Z7687 u64 64),Z158⟩,⟨Z1027,Z4936,Z1027,Z1027⟩,⟨(R Z1756 u38 38),Z5856,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u87 Z329 87),Z4101,(R Z7836 u64 64),(R u87 Z329 87)⟩,⟨(R u87 Z1175 87),(R Z5089 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2048,Z6318,Z2048,Z2048⟩,⟨(R u113 Z2928 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,Z4446,Z499,Z499⟩,⟨Z1317,Z5262,Z1317,Z1317⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6724,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3263,(R (R Z7390 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R Z748 u16 16),(R Z4761 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1515,(R (R Z5481 u38 38) u102 102),Z1515,Z1515⟩,⟨Z2478,(R (R Z6920 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3519,(R Z7526 u28 28),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,(R Z7545 u64 64),(R u1 Z8 1)⟩,⟨(R Z773 u80 80),Z4773,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1547,Z5502,Z1547,Z1547⟩,⟨(R Z2486 u80 80),(R (R Z6930 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z164,Z3823,(R (R Z7696 u28 28) u64 64),Z164⟩,⟨Z1033,Z4946,Z1033,Z1033⟩,⟨(R Z1779 u102 102),Z5970,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u60 Z2648 60),Z7068,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z335,Z4120,Z7843,Z335⟩,⟨(R u87 Z1180 87),(R Z5116 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u56 Z2057 56),Z6342,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R Z507 u78 78),Z4452,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1333 u28 28) u30 30),Z5271,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6747 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7395 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R Z7593 u28 28),(R u65 Z34 65)⟩,⟨Z906,(R (R Z4805 u38 38) u102 102),Z906,Z906⟩,⟨Z1588,(R (R Z5626 u38 38) u102 102),Z1588,Z1588⟩,⟨(R u113 Z2513 113),Z6955,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z189,Z3873,(R Z7750 u28 28),Z189⟩,⟨(R u87 Z1072 87),Z4986,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1849,Z6126,Z1849,Z1849⟩,⟨(R u113 Z2712 113),Z7167,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z363,(R Z4168 u78 78),Z363,Z363⟩,⟨(R u87 Z1196 87),(R (R (R Z5149 u38 38) u78 78) u102 102),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2102,(R Z6494 u28 28),Z2102,Z2102⟩,⟨(R u107 Z3042 107),(R (R Z7335 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z559 u91 91),Z4554,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1351,Z5343,Z1351,Z1351⟩,⟨(R u45 Z2308 45),Z6790,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3359,Z7421,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R (R Z7651 u28 28) u64 64),(R u65 Z66 65)⟩,⟨(R u27 Z945 27),(R (R Z4860 u38 38) u102 102),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5724,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2530 49),Z6978,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3988,(R (R Z7781 u30 30) u64 64),(R u65 Z237 65)⟩,⟨(R Z1119 u30 30),Z5024,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1876,Z6222,Z1876,Z1876⟩,⟨(R (R Z2785 u102 102) u126 126),Z7225,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z400 u80 80),Z4251,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u87 Z1230 87),(R Z5182 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2203,(R Z6590 u30 30),Z2203,Z2203⟩,⟨(R u109 Z3143 109),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4628 u38 38) u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1453,Z5377,Z1453,Z1453⟩,⟨(R u109 Z2326 109),(R (R Z6847 u28 28) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3434,(R Z7451 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,Z7676,(R u65 Z118 65)⟩,⟨(R Z1015 u28 28),(R (R (R Z4913 u38 38) u78 78) u102 102),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R Z1675 u80 80),(R (R Z5789 u38 38) u102 102),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u49 Z2591 49),(R Z7007 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4054,Z7797,(R (R Z295 u78 78) u102 102)⟩,⟨Z1137,(R Z5067 u78 78),Z1137,Z1137⟩,⟨Z2018,(R (R Z6274 u16 16) u80 80),Z2018,Z2018⟩,⟨(R u56 Z2856 56),(R Z7282 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z471,Z4327,Z471,Z471⟩,⟨Z1286,Z5236,Z1286,Z1286⟩,⟨(R u107 Z2234 107),(R Z6697 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3237 u59 59),(R (R Z7373 u16 16) u80 80),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4743 u38 38) u102 102),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1493,Z5437,Z1493,Z1493⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6885 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3491,(R Z7485 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,(R Z7563 u64 64),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4777,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1569 u78 78) u126 126),Z5603,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u49 Z2493 49),Z6934,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z175,Z3830,(R Z7703 u30 30),Z175⟩,⟨Z1037,Z4955,Z1037,Z1037⟩,⟨Z1784,Z5984,Z1784,Z1784⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7086 u30 30),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4132 u78 78),(R Z7848 u64 64),(R u87 Z342 87)⟩,⟨(R u87 Z1184 87),(R Z5120 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2067,(R Z6366 u30 30),Z2067,Z2067⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7315 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R Z511 u78 78),Z4468,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1337,Z5280,Z1337,Z1337⟩,⟨(R u107 Z2270 107),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3321,Z7399,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,Z7628,(R u1 Z38 1)⟩,⟨Z921,Z4829,Z921,Z921⟩,⟨Z1602,Z5638,Z1602,Z1602⟩,⟨(R u113 Z2517 113),(R Z6961 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z193,Z3877,(R Z7760 u28 28),Z193⟩,⟨Z1093,(R (R Z5004 u38 38) u102 102),Z1093,Z1093⟩,⟨Z1859,Z6158,Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z372,(R Z4172 u78 78),Z372,Z372⟩,⟨Z1201,(R Z5156 u78 78),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6534 u28 28) u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R Z7340 u16 16) u80 80),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4560 u38 38) u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1355,Z5347,Z1355,Z1355⟩,⟨(R u45 Z2312 45),Z6801,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3378,(R Z7425 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3660,(R Z7655 u30 30),(R u65 Z70 65)⟩,⟨(R Z986 u91 91),Z4870,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1652,(R (R Z5731 u38 38) u102 102),Z1652,Z1652⟩,⟨(R u113 Z2550 113),(R (R Z6992 u28 28) u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z249,Z4000,(R Z7785 u30 30),Z249⟩,⟨Z1124,(R (R Z5031 u38 38) u102 102),Z1124,Z1124⟩,⟨Z1884,(R (R Z6242 u16 16) u80 80),Z1884,Z1884⟩,⟨(R u87 Z2828 87),(R Z7237 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z405 u80 80),Z4274,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1238,Z5198,Z1238,Z1238⟩,⟨(R u43 Z2210 43),Z6610,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u109 Z3151 109),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z618,Z4676,Z618,Z618⟩,⟨(R (R Z1463 u91 91) u124 124),Z5385,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2330 45),Z6856,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3451,(R Z7456 u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,Z7680,(R u65 Z128 65)⟩,⟨Z1019,Z4922,Z1019,Z1019⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5810,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2605 113),(R Z7030 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4072,(R Z7811 u64 64),(R (R Z299 u78 78) u102 102)⟩,⟨Z1141,(R Z5077 u78 78),Z1141,Z1141⟩,⟨Z2032,(R (R (R Z6291 u16 16) u64 64) u80 80),Z2032,Z2032⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7293 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z478,Z4350,Z478,Z478⟩,⟨(R Z1302 u91 91),Z5241,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u107 Z2238 107),(R Z6706 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3242,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3242,Z3242⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4751 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1500,(R (R Z5456 u38 38) u102 102),Z1500,Z1500⟩,⟨Z2435,(R Z6892 u30 30),Z2435,Z2435⟩,⟨Z3498,(R Z7503 u30 30),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,Z7570,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4788,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u27 Z1573 27),Z5610,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u49 Z2505 49),Z6938,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z180,Z3859,(R (R Z7734 u28 28) u30 30),Z180⟩,⟨Z1042,Z4961,Z1042,Z1042⟩,⟨(R u107 Z1815 107),Z6014,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7113,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4146 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1188 87),(R Z5138 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2082,Z6386,Z2082,Z2082⟩,⟨Z2982,(R (R (R Z7322 u16 16) u28 28) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4524 u38 38) u102 102),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1343,(R (R Z5287 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u107 Z2277 107),(R (R Z6777 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3325,Z7406,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z7639,(R u1 Z42 1)⟩,⟨Z927,Z4837,Z927,Z927⟩,⟨(R u87 Z1612 87),(R (R Z5709 u38 38) u102 102),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2522,Z6969,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z207 1),Z3881,(R Z7764 u28 28),(R u1 Z207 1)⟩,⟨Z1099,Z5011,Z1099,Z1099⟩,⟨Z1864,Z6178,Z1864,Z1864⟩,⟨Z2731,Z7190,Z2731,Z2731⟩⟩,⟨⟨Z380,Z4194,Z380,Z380⟩,⟨(R u56 Z1217 56),(R Z5160 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2175,(R Z6550 u28 28),Z2175,Z2175⟩,⟨Z3105,(R (R (R Z7344 u16 16) u30 30) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z594,Z4588,Z594,Z594⟩,⟨Z1359,(R (R Z5365 u38 38) u102 102),Z1359,Z1359⟩,⟨(R u109 Z2317 109),(R Z6820 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3395,Z7432,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,(R (R Z7659 u30 30) u64 64),(R u1 Z89 1)⟩,⟨Z993,(R (R Z4882 u38 38) u102 102),Z993,Z993⟩,⟨Z1660,(R (R Z5753 u38 38) u102 102),Z1660,Z1660⟩,⟨(R u113 Z2554 113),(R Z6998 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z268,Z4010,(R Z7789 u30 30),Z268⟩,⟨Z1128,Z5050,Z1128,Z1128⟩,⟨Z1888,(R (R Z6249 u16 16) u80 80),Z1888,Z1888⟩,⟨(R u56 Z2841 56),(R (R Z7248 u28 28) u30 30),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4292,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1253 u120 120),Z5203,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R u43 Z2225 43) u59 59),Z6624,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R (R Z7364 u16 16) u30 30) u80 80),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4733 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1477,(R (R Z5392 u38 38) u102 102),Z1477,Z1477⟩,⟨(R u45 Z2336 45),Z6869,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,(R Z7467 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z146,Z3760,(R Z7684 u64 64),Z146⟩,⟨Z1024,(R (R Z4929 u38 38) u102 102),Z1024,Z1024⟩,⟨Z1731,(R (R Z5823 u38 38) u102 102),Z1731,Z1731⟩,⟨(R u113 Z2617 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z321 u23 23),Z4088,(R Z7829 u64 64),(R Z321 u23 23)⟩,⟨Z1145,(R Z5082 u78 78),Z1145,Z1145⟩,⟨Z2044,Z6306,Z2044,Z2044⟩,⟨(R Z2916 u59 59),(R (R (R Z7297 u16 16) u28 28) u80 80),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨Z488,Z4434,Z488,Z488⟩,⟨Z1307,Z5259,Z1307,Z1307⟩,⟨Z2242,Z6716,Z2242,Z2242⟩,⟨Z3260,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z724,(R Z4757 u78 78),Z724,Z724⟩,⟨Z1507,(R (R Z5465 u38 38) u102 102),Z1507,Z1507⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6916 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3506,(R Z7511 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,Z7584,(R u65 Z29 65)⟩,⟨Z883,Z4793,Z883,Z883⟩,⟨(R u27 Z1579 27),(R (R Z5617 u38 38) u102 102),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2509 113),Z6943,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z185,Z3863,(R Z7743 u28 28),Z185⟩,⟨Z1067,Z4982,Z1067,Z1067⟩,⟨Z1833,Z6086,Z1833,Z1833⟩,⟨(R u49 Z2694 49),(R (R Z7136 u28 28) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z356,(R Z4152 u78 78),Z356,Z356⟩,⟨(R u87 Z1192 87),(R Z5142 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R (R Z2098 u102 102) u120 120),(R Z6458 u30 30),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7330 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4550,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1347,Z5302,Z1347,Z1347⟩,⟨(R u45 Z2300 45),(R Z6783 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3351,(R Z7413 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7646 u28 28),(R u65 Z62 65)⟩,⟨Z932,Z4852,Z932,Z932⟩,⟨(R Z1621 u91 91),Z5716,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2526 49),(R Z6973 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R Z7774 u30 30),(R u65 Z227 65)⟩,⟨Z1107,Z5016,Z1107,Z1107⟩,⟨Z1870,(R Z6198 u30 30),Z1870,Z1870⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z7200,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z391,(R (R Z4222 u38 38) u102 102),Z391,Z391⟩,⟨(R u56 Z1221 56),(R (R (R Z5171 u38 38) u78 78) u102 102),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2197,(R Z6570 u30 30),Z2197,Z2197⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z607,(R (R Z4624 u38 38) u102 102),Z607,Z607⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),Z5372,(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,⟨(R u109 Z2322 109),(R Z6828 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3415,Z7440,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3713,Z7669,(R u1 Z101 1)⟩,⟨Z1001,(R Z4906 u78 78),Z1001,Z1001⟩,⟨Z1669,(R (R Z5767 u38 38) u102 102),Z1669,Z1669⟩,⟨(R u113 Z2558 113),(R Z7003 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4020 u38 38) u102 102),(R (R Z7793 u30 30) u64 64),(R Z273 u38 38)⟩,⟨Z1132,(R Z5062 u78 78),Z1132,Z1132⟩,⟨(R u109 Z1931 109),(R (R (R Z6260 u16 16) u30 30) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2847 56),(R Z7260 u30 30),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z459,Z4296,Z459,Z459⟩,⟨(R u27 Z1258 27),Z5213,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u107 Z2229 107),Z6682,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3211,(R (R (R Z7368 u16 16) u30 30) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u109 Z659 109),Z4738,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1488 u30 30),Z5411,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6879,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3465,(R Z7478 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z159,Z3764,(R (R Z7688 u28 28) u30 30),Z159⟩,⟨Z1029,Z4939,Z1029,Z1029⟩,⟨Z1771,Z5899,Z1771,Z1771⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7062 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z331,Z4102,Z7837,Z331⟩,⟨(R u87 Z1176 87),(R Z5091 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2049,Z6322,Z2049,Z2049⟩,⟨(R u113 Z2934 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z500,Z4448,Z500,Z500⟩,⟨Z1327,Z5263,Z1327,Z1327⟩,⟨(R u43 Z2246 43),(R Z6730 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3300,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R Z749 u16 16),(R Z4763 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1516,(R (R Z5482 u38 38) u102 102),Z1516,Z1516⟩,⟨Z2482,(R (R (R Z6922 u16 16) u28 28) u80 80),Z2482,Z2482⟩,⟨Z3521,(R Z7527 u28 28),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3531,Z7552,(R u1 Z18 1)⟩,⟨(R Z774 u80 80),Z4774,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1550,Z5598,Z1550,Z1550⟩,⟨(R u49 Z2490 49),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z172,Z3826,(R Z7697 u30 30),Z172⟩,⟨Z1034,Z4947,Z1034,Z1034⟩,⟨(R Z1780 u102 102),Z5972,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2664,Z7075,Z2664,Z2664⟩⟩,⟨⟨(R u87 Z336 87),(R Z4126 u78 78),Z7844,(R u87 Z336 87)⟩,⟨(R u87 Z1181 87),(R Z5117 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2058,Z6356,Z2058,Z2058⟩,⟨(R u60 Z2950 60),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4465,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1334,Z5272,Z1334,Z1334⟩,⟨(R u43 Z2251 43),(R (R Z6764 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3315 u120 120) u124 124),(R (R (R Z7396 u16 16) u64 64) u80 80),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R (R Z7596 u28 28) u64 64),Z35⟩,⟨Z907,Z4806,Z907,Z907⟩,⟨(R u27 Z1591 27),(R (R Z5627 u38 38) u102 102),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2514 113),(R Z6958 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z190,Z3874,(R Z7754 u28 28),Z190⟩,⟨Z1076,Z4990,Z1076,Z1076⟩,⟨Z1850,(R Z6130 u28 28),Z1850,Z1850⟩,⟨(R u113 Z2713 113),(R Z7172 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z365,(R Z4169 u78 78),Z365,Z365⟩,⟨(R u87 Z1197 87),(R Z5150 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6498 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R Z7337 u16 16) u80 80),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z565,Z4555,Z565,Z565⟩,⟨Z1352,(R (R Z5344 u38 38) u102 102),Z1352,Z1352⟩,⟨(R u45 Z2309 45),(R Z6792 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3372,(R Z7422 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R Z7652 u30 30),(R u65 Z67 65)⟩,⟨(R Z959 u23 23),Z4863,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5725 u38 38) u102 102),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2531 49),(R Z6981 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3990,(R Z7782 u30 30),(R u65 Z239 65)⟩,⟨(R Z1121 u30 30),Z5028,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1879,Z6226,Z1879,Z1879⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7228 u28 28),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z402,Z4262,Z402,Z402⟩,⟨(R u87 Z1232 87),(R Z5186 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2204,(R Z6594 u30 30),Z2204,Z2204⟩,⟨(R u109 Z3145 109),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z615,(R (R Z4632 u38 38) u102 102),Z615,Z615⟩,⟨Z1456,Z5381,Z1456,Z1456⟩,⟨(R u109 Z2327 109),(R Z6851 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3436,(R (R Z7452 u28 28) u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R Z7677 u64 64),(R u65 Z125 65)⟩,⟨Z1016,(R Z4916 u78 78),Z1016,Z1016⟩,⟨(R Z1676 u80 80),(R (R Z5790 u38 38) u102 102),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2602 113),(R (R Z7008 u30 30) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4060,Z7798,(R Z296 u102 102)⟩,⟨Z1138,(R Z5068 u78 78),Z1138,Z1138⟩,⟨Z2020,(R (R Z6278 u16 16) u80 80),Z2020,Z2020⟩,⟨(R u56 Z2859 56),Z7288,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z472,Z4328,Z472,Z472⟩,⟨Z1287,Z5237,Z1287,Z1287⟩,⟨(R u107 Z2235 107),(R Z6698 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3238,(R (R Z7374 u16 16) u80 80),Z3238,Z3238⟩⟩,⟨⟨Z689,Z4744,Z689,Z689⟩,⟨Z1494,Z5438,Z1494,Z1494⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6886,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3493,(R Z7488 u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,Z7567,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4779,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1570 u78 78) u126 126),Z5607,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u49 Z2495 49),Z6935,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z176,Z3833,(R (R Z7704 u30 30) u64 64),Z176⟩,⟨Z1038,(R (R Z4958 u38 38) u102 102),Z1038,Z1038⟩,⟨(R u43 Z1789 43),(R Z5990 u28 28),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2677 u120 120),(R Z7097 u28 28),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4138 u78 78),(R Z7851 u64 64),(R u87 Z343 87)⟩,⟨(R u87 Z1185 87),(R Z5121 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u56 Z2068 56),Z6370,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u60 Z2961 60),(R (R Z7318 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z512,Z4514,Z512,Z512⟩,⟨Z1338,Z5284,Z1338,Z1338⟩,⟨(R u107 Z2272 107),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3322,(R Z7401 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R Z7629 u64 64),(R u1 Z39 1)⟩,⟨Z923,(R (R Z4830 u38 38) u102 102),Z923,Z923⟩,⟨(R u87 Z1606 87),Z5642,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2518 113),(R Z6962 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R Z7761 u28 28),(R u1 Z195 1)⟩,⟨Z1095,Z5005,Z1095,Z1095⟩,⟨Z1861,Z6162,Z1861,Z1861⟩,⟨(R u113 Z2720 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4186 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1214 56),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6538 u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 (R (R Z3076 u28 28) u59 59) 60),(R (R Z7341 u16 16) u80 80),(R u60 (R (R Z3076 u28 28) u59 59) 60),(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4568,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1356,Z5351,Z1356,Z1356⟩,⟨(R u109 Z2314 109),(R Z6805 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3382,Z7426,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R Z7656 u30 30),(R u65 Z71 65)⟩,⟨Z989,(R (R Z4876 u38 38) u102 102),Z989,Z989⟩,⟨Z1653,Z5733,Z1653,Z1653⟩,⟨(R u113 Z2551 113),(R Z6994 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z255,Z4006,(R (R Z7786 u30 30) u64 64),Z255⟩,⟨Z1125,(R (R Z5035 u38 38) u102 102),Z1125,Z1125⟩,⟨Z1885,(R (R Z6245 u16 16) u80 80),Z1885,Z1885⟩,⟨(R u87 Z2831 87),(R Z7238 u28 28),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4280,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1239,Z5199,Z1239,Z1239⟩,⟨(R u43 Z2211 43),Z6614,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z3153 u126 126),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u45 Z622 45),Z4692,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1464 u91 91) u124 124),Z5389,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6857,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3452,(R Z7457 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R Z7681 u64 64),(R u65 Z130 65)⟩,⟨Z1020,Z4924,Z1020,Z1020⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5817 u38 38) u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2613 113),Z7031,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z4080,(R Z7816 u64 64),Z300⟩,⟨Z1142,(R Z5078 u78 78),Z1142,Z1142⟩,⟨Z2038,Z6294,Z2038,Z2038⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7294 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z480,Z4352,Z480,Z480⟩,⟨(R Z1304 u91 91),Z5242,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2239 107),(R Z6708 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3244,(R (R Z7383 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4752 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1501,Z5457,Z1501,Z1501⟩,⟨(R Z2456 u64 64),Z6895,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3500,Z7507,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,Z7574,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4789,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1575,Z5611,Z1575,Z1575⟩,⟨(R u113 Z2506 113),Z6939,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z181,Z3860,(R (R Z7737 u28 28) u30 30),Z181⟩,⟨(R Z1063 u23 23),Z4965,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1818 107),Z6018,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2681,Z7114,Z2681,Z2681⟩⟩,⟨⟨Z348,(R Z4147 u78 78),Z348,Z348⟩,⟨(R u87 Z1189 87),(R Z5139 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2084,Z6390,Z2084,Z2084⟩,⟨Z2992,(R (R (R Z7323 u16 16) u30 30) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4532,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1344,(R (R Z5291 u38 38) u102 102),Z1344,Z1344⟩,⟨(R u45 Z2297 45),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3327,(R Z7410 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R Z7642 u64 64),(R u1 Z43 1)⟩,⟨Z928,Z4849,Z928,Z928⟩,⟨(R u87 Z1613 87),Z5710,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2523 49),(R Z6970 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R (R Z7765 u28 28) u64 64),(R u65 Z221 65)⟩,⟨Z1101,(R (R Z5013 u38 38) u102 102),Z1101,Z1101⟩,⟨Z1866,Z6186,Z1866,Z1866⟩,⟨Z2734,(R Z7192 u28 28),Z2734,Z2734⟩⟩,⟨⟨Z383,Z4204,Z383,Z383⟩,⟨Z1218,(R (R (R Z5165 u38 38) u78 78) u102 102),Z1218,Z1218⟩,⟨Z2176,(R Z6554 u28 28),Z2176,Z2176⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7347 u16 16) u80 80),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z599,(R (R Z4592 u38 38) u102 102),Z599,Z599⟩,⟨(R u27 Z1371 27),Z5366,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2319 109),Z6822,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3397,(R Z7433 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R Z7666 u64 64),(R u1 Z91 1)⟩,⟨Z995,Z4897,Z995,Z995⟩,⟨Z1662,(R (R Z5761 u38 38) u102 102),Z1662,Z1662⟩,⟨(R u113 Z2555 113),(R Z6999 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4011,(R (R Z7790 u30 30) u64 64),(R Z269 u38 38)⟩,⟨Z1129,(R Z5057 u78 78),Z1129,Z1129⟩,⟨Z1889,(R (R Z6250 u16 16) u80 80),Z1889,Z1889⟩,⟨(R u56 Z2843 56),(R Z7253 u28 28),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4293,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1254,Z5207,Z1254,Z1254⟩,⟨(R u107 Z2226 107),Z6673,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R (R Z7365 u16 16) u30 30) u80 80),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z4734,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1483,(R (R Z5396 u38 38) u102 102),Z1483,Z1483⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6874,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3460,Z7471,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z149,Z3761,Z7685,Z149⟩,⟨Z1025,Z4931,Z1025,Z1025⟩,⟨(R Z1754 u38 38),(R (R Z5827 u38 38) u102 102),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2626,(R (R Z7056 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4092 u38 38) u102 102),Z7833,(R Z323 u23 23)⟩,⟨Z1146,(R Z5083 u78 78),Z1146,Z1146⟩,⟨Z2046,(R Z6310 u28 28),Z2046,Z2046⟩,⟨(R u113 Z2921 113),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,(R (R Z4438 u38 38) u102 102),Z489,Z489⟩,⟨Z1315,(R (R Z5260 u38 38) u102 102),Z1315,Z1315⟩,⟨(R u43 Z2243 43),Z6719,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3261,(R (R Z7388 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R Z746 u16 16),(R Z4758 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1513,(R (R Z5473 u38 38) u102 102),Z1513,Z1513⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6917 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3510,(R (R Z7522 u28 28) u30 30),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3574,(R (R Z7588 u28 28) u30 30),(R u65 Z30 65)⟩,⟨Z894,Z4798,Z894,Z894⟩,⟨Z1582,Z5620,Z1582,Z1582⟩,⟨(R u113 Z2510 113),(R Z6945 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z186,Z3864,(R Z7744 u28 28),Z186⟩,⟨(R Z1068 u23 23),(R (R Z4983 u38 38) u102 102),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1837,Z6102,Z1837,Z1837⟩,⟨(R u49 Z2699 49),(R Z7139 u30 30),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z357,(R (R (R Z4158 u38 38) u78 78) u102 102),Z357,Z357⟩,⟨(R u87 Z1193 87),(R Z5143 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R (R Z2099 u102 102) u120 120),Z6478,(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R Z2996 u124 124),(R (R (R Z7331 u16 16) u64 64) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4551,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1348,Z5306,Z1348,Z1348⟩,⟨(R u45 Z2301 45),(R Z6784 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3352,(R Z7414 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R Z7647 u28 28),(R u65 Z63 65)⟩,⟨Z933,Z4854,Z933,Z933⟩,⟨Z1625,(R (R Z5717 u38 38) u102 102),Z1625,Z1625⟩,⟨(R u49 Z2527 49),Z6974,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3886,(R (R Z7775 u30 30) u64 64),(R u65 Z231 65)⟩,⟨Z1108,Z5020,Z1108,Z1108⟩,⟨Z1873,Z6202,Z1873,Z1873⟩,⟨(R (R Z2782 u120 120) u126 126),Z7215,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z392,(R (R Z4224 u38 38) u102 102),Z392,Z392⟩,⟨(R Z1222 u23 23),(R Z5172 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2200,(R Z6574 u30 30),Z2200,Z2200⟩,⟨(R u45 Z3117 45),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z611,(R (R Z4625 u38 38) u102 102),Z611,Z611⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),Z5373,(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u109 Z2323 109),(R (R Z6839 u28 28) u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3417,(R (R Z7444 u28 28) u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,Z7673,(R u65 Z115 65)⟩,⟨Z1002,(R Z4908 u78 78),Z1002,Z1002⟩,⟨(R Z1672 u80 80),Z5774,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2578 49),(R Z7004 u30 30),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z276,Z4046,(R Z7794 u30 30),Z276⟩,⟨Z1134,(R Z5063 u78 78),Z1134,Z1134⟩,⟨(R Z1939 u102 102),(R (R Z6261 u16 16) u80 80),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2850 56),(R Z7263 u30 30),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z460,Z4318,Z460,Z460⟩,⟨(R u27 Z1266 27),(R (R Z5214 u38 38) u102 102),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R u107 Z2230 107),(R Z6685 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4740,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1489 u30 30),Z5432,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6880 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3467,Z7479,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z160,Z3765,(R Z7692 u28 28),Z160⟩,⟨Z1030,Z4941,Z1030,Z1030⟩,⟨Z1772,Z5923,Z1772,Z1772⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7065 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u87 Z332 87),Z4103,(R Z7839 u64 64),(R u87 Z332 87)⟩,⟨(R u87 Z1177 87),(R (R (R Z5094 u38 38) u78 78) u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2054,Z6330,Z2054,Z2054⟩,⟨(R u113 Z2937 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z501,Z4449,Z501,Z501⟩,⟨(R (R Z1328 u28 28) u30 30),Z5267,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u43 Z2247 43),(R (R Z6732 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R Z7392 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z750,(R Z4767 u78 78),Z750,Z750⟩,⟨Z1517,(R (R Z5483 u38 38) u102 102),Z1517,Z1517⟩,⟨(R Z2483 u80 80),(R (R (R Z6923 u16 16) u30 30) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3522,(R Z7534 u30 30),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3546,Z7559,(R u65 Z19 65)⟩,⟨(R Z775 u80 80),Z4775,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1556,Z5599,Z1556,Z1556⟩,⟨(R u49 Z2491 49),Z6932,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z173,Z3828,(R Z7700 u30 30),Z173⟩,⟨Z1035,Z4951,Z1035,Z1035⟩,⟨Z1781,Z5974,Z1781,Z1781⟩,⟨Z2670,Z7079,Z2670,Z2670⟩⟩,⟨⟨(R u87 Z340 87),(R Z4128 u78 78),(R Z7845 u64 64),(R u87 Z340 87)⟩,⟨(R u87 Z1182 87),(R Z5118 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u56 Z2059 56),Z6358,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z509,Z4466,Z509,Z509⟩,⟨Z1335,Z5276,Z1335,Z1335⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6765 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z7397 u16 16) u64 64) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R Z7601 u30 30),(R u1 Z36 1)⟩,⟨Z908,Z4812,Z908,Z908⟩,⟨(R u87 Z1600 87),(R (R Z5631 u38 38) u102 102),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2515 113),Z6959,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z191,Z3875,(R Z7755 u28 28),Z191⟩,⟨(R u87 Z1082 87),Z5002,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1853,(R Z6134 u30 30),Z1853,Z1853⟩,⟨(R u113 Z2714 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z366,(R Z4170 u78 78),Z366,Z366⟩,⟨(R u87 Z1198 87),(R Z5151 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6522,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7338 u16 16) u80 80),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4556,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1353,Z5345,Z1353,Z1353⟩,⟨(R u45 Z2310 45),Z6794,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3373,Z7423,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R Z7653 u30 30),(R u65 Z68 65)⟩,⟨(R u87 Z968 87),Z4867,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5726 u38 38) u102 102),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6982 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,Z3992,(R Z7783 u30 30),Z244⟩,⟨Z1122,(R (R Z5029 u38 38) u102 102),Z1122,Z1122⟩,⟨Z1882,(R (R Z6234 u16 16) u80 80),Z1882,Z1882⟩,⟨Z2787,(R Z7229 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R Z403 u80 80),Z4270,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u87 Z1233 87),Z5195,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2205,(R (R Z6597 u30 30) u64 64),Z2205,Z2205⟩,⟨(R u109 Z3147 109),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4648 u38 38) u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z5382 u38 38) u102 102),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2328 109),(R Z6854 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3437,(R Z7453 u30 30),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,Z7678,(R u65 Z126 65)⟩,⟨Z1017,(R Z4920 u78 78),Z1017,Z1017⟩,⟨(R Z1677 u80 80),(R (R Z5791 u38 38) u102 102),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2603 113),(R Z7021 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4064,Z7803,(R (R Z297 u78 78) u102 102)⟩,⟨Z1139,(R Z5072 u78 78),Z1139,Z1139⟩,⟨Z2021,(R (R Z6282 u16 16) u80 80),Z2021,Z2021⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7289 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z475,(R (R Z4340 u38 38) u102 102),Z475,Z475⟩,⟨Z1299,Z5238,Z1299,Z1299⟩,⟨(R u107 Z2236 107),(R Z6700 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3239,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3239,Z3239⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4745,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1497,Z5442,Z1497,Z1497⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6889,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3495,(R Z7491 u28 28),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,(R Z7568 u28 28),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4783,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1571 u78 78) u126 126),Z5608,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u49 Z2499 49),(R Z6936 u28 28),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z178,Z3854,(R Z7729 u64 64),Z178⟩,⟨Z1040,Z4959,Z1040,Z1040⟩,⟨(R u43 Z1801 43),(R Z5994 u30 30),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2678 u124 124),(R Z7109 u30 30),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z344,(R Z4140 u78 78),(R Z7852 u64 64),Z344⟩,⟨(R u87 Z1186 87),(R Z5122 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u56 Z2069 56),Z6374,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u60 Z2962 60),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u43 Z519 43),Z4516,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1339,(R (R Z5285 u38 38) u102 102),Z1339,Z1339⟩,⟨(R u107 Z2273 107),(R (R Z6773 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3323,(R Z7402 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R Z7633 u28 28),(R u1 Z40 1)⟩,⟨Z924,Z4831,Z924,Z924⟩,⟨(R u87 Z1607 87),Z5646,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2519 113),Z6963,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R (R Z7762 u28 28) u64 64),(R u1 Z200 1)⟩,⟨Z1096,Z5006,Z1096,Z1096⟩,⟨Z1862,(R Z6166 u64 64),Z1862,Z1862⟩,⟨(R u113 Z2725 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4188 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1215,(R Z5158 u78 78),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6542 u28 28),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R (R Z7342 u16 16) u64 64) u80 80),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4572,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1357,Z5363,Z1357,Z1357⟩,⟨(R u109 Z2315 109),(R Z6808 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3385,Z7429,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z87,Z3683,(R Z7657 u30 30),Z87⟩,⟨Z990,(R (R Z4877 u38 38) u102 102),Z990,Z990⟩,⟨Z1655,Z5738,Z1655,Z1655⟩,⟨(R u113 Z2552 113),(R Z6996 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z258,Z4008,(R Z7787 u30 30),Z258⟩,⟨Z1126,Z5042,Z1126,Z1126⟩,⟨Z1886,(R (R Z6246 u16 16) u80 80),Z1886,Z1886⟩,⟨(R u87 Z2833 87),(R Z7239 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4282 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1241,(R (R Z5200 u38 38) u102 102),Z1241,Z1241⟩,⟨(R u43 Z2214 43),Z6618,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R (R Z7362 u16 16) u30 30) u80 80),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u45 Z627 45),Z4706,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1465 u124 124),(R (R Z5390 u38 38) u102 102),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2333 45),Z6858,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3454,(R Z7459 u30 30),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z139,Z3758,Z7682,Z139⟩,⟨Z1022,Z4926,Z1022,Z1022⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5818 u38 38) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2614 113),(R Z7033 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z309,Z4082,(R Z7817 u64 64),Z309⟩,⟨Z1143,(R Z5079 u78 78),Z1143,Z1143⟩,⟨Z2041,Z6296,Z2041,Z2041⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7295 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z483,Z4426,Z483,Z483⟩,⟨Z1305,Z5246,Z1305,Z1305⟩,⟨(R u107 Z2240 107),Z6713,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3246,(R (R Z7384 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R Z696 u30 30),(R Z4753 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1503,Z5459,Z1503,Z1503⟩,⟨(R Z2457 u16 16),(R Z6900 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3501,Z7508,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,Z7576,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4790,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1576,Z5612,Z1576,Z1576⟩,⟨(R u113 Z2507 113),Z6941,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3861,(R (R Z7739 u28 28) u30 30),Z182⟩,⟨(R Z1064 u23 23),Z4980,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u107 Z1819 107),Z6022,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2682 49),(R Z7117 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z353,(R Z4148 u78 78),Z353,Z353⟩,⟨(R u87 Z1190 87),(R (R (R Z5140 u38 38) u78 78) u102 102),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2093,Z6394,Z2093,Z2093⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7327 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4534,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1345,Z5293,Z1345,Z1345⟩,⟨(R u45 Z2298 45),Z6779,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3328,Z7411,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R (R Z7643 u28 28) u30 30),(R u1 Z44 1)⟩,⟨Z930,Z4850,Z930,Z930⟩,⟨Z1614,Z5711,Z1614,Z1614⟩,⟨(R u49 Z2524 49),Z6971,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3883,(R (R Z7768 u28 28) u64 64),(R u65 Z225 65)⟩,⟨Z1102,Z5014,Z1102,Z1102⟩,⟨Z1867,Z6190,Z1867,Z1867⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7193 u30 30),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z385,Z4213,Z385,Z385⟩,⟨(R u56 Z1219 56),(R (R (R Z5166 u38 38) u78 78) u102 102),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2177,(R Z6558 u28 28),Z2177,Z2177⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R Z7348 u16 16) u80 80),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨Z605,Z4600,Z605,Z605⟩,⟨(R (R (R u27 Z1382 27) u28 28) u59 59),Z5367,(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R u27 Z1382 27) u28 28) u59 59)⟩,⟨(R u109 Z2320 109),Z6823,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3399,(R Z7434 u28 28),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,Z7667,(R u1 Z92 1)⟩,⟨Z996,(R Z4904 u78 78),Z996,Z996⟩,⟨Z1664,(R (R Z5762 u38 38) u102 102),Z1664,Z1664⟩,⟨(R u113 Z2556 113),(R (R Z7000 u28 28) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4012,(R Z7791 u30 30),(R Z270 u38 38)⟩,⟨Z1130,(R Z5058 u78 78),Z1130,Z1130⟩,⟨Z1890,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1890,Z1890⟩,⟨(R u56 Z2844 56),(R Z7255 u28 28),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4294,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 Z1255 27),Z5209,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u107 Z2227 107),Z6674,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨(R u45 Z634 45),Z4735,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1484,Z5402,Z1484,Z1484⟩,⟨(R u109 Z2356 109),Z6876,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3462,Z7474,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z152,Z3762,(R Z7686 u64 64),Z152⟩,⟨Z1026,Z4932,Z1026,Z1026⟩,⟨Z1755,(R (R Z5831 u38 38) u102 102),Z1755,Z1755⟩,⟨Z2628,(R (R (R Z7058 u16 16) u28 28) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z328,Z4100,Z7834,Z328⟩,⟨Z1147,(R Z5087 u78 78),Z1147,Z1147⟩,⟨Z2047,(R Z6314 u30 30),Z2047,Z2047⟩,⟨(R u113 Z2924 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z495,(R (R Z4440 u38 38) u102 102),Z495,Z495⟩,⟨Z1316,Z5261,Z1316,Z1316⟩,⟨(R u43 Z2244 43),(R Z6721 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3262,(R (R Z7389 u16 16) u80 80),Z3262,Z3262⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4760 u38 38) u78 78) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1514,Z5480,Z1514,Z1514⟩,⟨Z2475,(R (R Z6919 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3517,(R Z7525 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,(R Z7590 u28 28),(R u65 Z31 65)⟩,⟨Z904,Z4800,Z904,Z904⟩,⟨(R u27 Z1584 27),Z5624,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2511 113),(R Z6949 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z187,Z3866,(R Z7746 u28 28),Z187⟩,⟨(R u87 Z1070 87),Z4984,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1841,Z6110,Z1841,Z1841⟩,⟨(R u49 Z2700 49),(R Z7143 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z359,(R (R (R Z4160 u38 38) u78 78) u102 102),Z359,Z359⟩,⟨(R u87 Z1194 87),(R Z5147 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2100 u120 120),(R Z6489 u64 64),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R (R Z7333 u16 16) u28 28) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4552,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1349,(R (R Z5319 u38 38) u102 102),Z1349,Z1349⟩,⟨(R u45 Z2306 45),Z6786,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3353,Z7415,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z7648 u28 28),(R u65 Z64 65)⟩,⟨Z934,Z4858,Z934,Z934⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5718,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2528 49),Z6976,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3974,(R Z7777 u30 30),(R u65 Z232 65)⟩,⟨Z1111,(R (R Z5021 u38 38) u102 102),Z1111,Z1111⟩,⟨Z1874,Z6206,Z1874,Z1874⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7217 u28 28),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z395,Z4236,Z395,Z395⟩,⟨(R u87 Z1228 87),(R Z5173 u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2201,(R Z6582 u30 30),Z2201,Z2201⟩,⟨(R u45 Z3121 45),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4626 u38 38) u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1450,(R (R Z5374 u38 38) u102 102),Z1450,Z1450⟩,⟨(R u109 Z2324 109),(R Z6843 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3432,(R Z7448 u28 28),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,Z7674,(R u65 Z116 65)⟩,⟨Z1005,(R Z4910 u78 78),Z1005,Z1005⟩,⟨Z1673,Z5778,Z1673,Z1673⟩,⟨(R u49 Z2579 49),(R Z7005 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z285,Z4048,(R (R Z7795 u30 30) u64 64),Z285⟩,⟨Z1135,(R Z5064 u78 78),Z1135,Z1135⟩,⟨Z1996,(R (R Z6262 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u56 Z2852 56),(R (R Z7264 u30 30) u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z466,Z4325,Z466,Z466⟩,⟨(R u27 Z1267 27),Z5217,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u107 Z2232 107),Z6690,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3234 u59 59) u64 64),(R (R Z7371 u16 16) u80 80),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4741,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1490 u30 30),(R (R Z5435 u38 38) u102 102),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6881,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3488,(R Z7482 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z161,Z3773,(R Z7693 u28 28),Z161⟩,⟨Z1031,Z4942,Z1031,Z1031⟩,⟨Z1777,Z5943,Z1777,Z1777⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7066 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z333,Z4104,(R Z7841 u64 64),Z333⟩,⟨(R u87 Z1178 87),(R Z5097 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u56 Z2055 56),Z6334,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2942,(R (R Z7304 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z505,Z4450,Z505,Z505⟩,⟨(R (R Z1329 u28 28) u30 30),Z5268,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6733,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R Z7393 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z764,Z4769,Z764,Z764⟩,⟨Z1518,(R (R Z5487 u38 38) u102 102),Z1518,Z1518⟩,⟨(R Z2484 u80 80),(R (R Z6926 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3524,(R Z7537 u30 30),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34234 ok34234)
