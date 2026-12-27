import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s22602 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870335600754742) (lf 57349) (lf 57349)) (node (lf 1053936882281627786) (lf 8855355989767643299894) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912858267791) (lf 101167015591986) (lf 114912858267791) (lf 114912858267791)) (lf 141303419363537)) (node (node (lf 7379454317793297612932) (lf 8264898033328603856920) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3959873587) (lf 140751649669156) (lf 3959873587) (lf 3959873587)) (node (lf 974919) (lf 7674674287159932289060) (lf 974919) (lf 974919)) (lf 17248952545)) (node (node (lf 10671546503) (lf 819741997492781086) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 1153022668803866632) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457348688) (lf 846777896827027504) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457359)) (node (node (lf 1026913085091496068) (lf 1008900880973807660) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302198343) (lf 9002803822876323872788) (lf 5302198343) (lf 5302198343)) (node (lf 16175145189) (lf 140753059151976) (lf 16175145189) (lf 16175145189)) (lf 1008895936929988632))) (node (node (node (lf 1597587) (lf 123158389325882) (lf 1597587) (lf 1597587)) (node (lf 12685025453) (lf 1008922871206674490) (lf 12685025453) (lf 12685025453)) (node (lf 6510223439) (lf 15839232108) (lf 6510223439) (lf 6510223439)) (lf 16846332147)) (node (node (lf 1679533) (lf 1080947480969199640) (lf 1679533) (lf 1679533)) (node (lf 7852204053) (lf 6124958618387998687240) (lf 7852204053) (lf 7852204053)) (node (lf 6510288921) (lf 1153055656032239652) (lf 6510288921) (lf 6510288921)) (lf 3358995)) (node (node (lf 119309428007061) (lf 7600959365160463040542) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638576082975) (lf 101164599672846) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990887) (lf 8560172052492199690288) (lf 1990887) (lf 1990887)) (lf 3490145)) (node (node (lf 22542605918217) (lf 8265006130714777223212) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 1153051256911921172) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 1153052362329145452) (lf 16040943819) (lf 16040943819)) (lf 954852741804097566))) (node (node (node (lf 13221798021) (lf 1008916280780783688) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810471) (lf 8855392024062220468288) (lf 61026049810471) (lf 61026049810471)) (node (lf 132505178595529) (lf 134155988795496) (lf 132505178595529) (lf 132505178595529)) (lf 16443449529)) (node (node (lf 5436219407) (lf 8265006119719660945432) (lf 5436219407) (lf 5436219407)) (node (lf 101717107957911) (lf 12617580552) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007691) (lf 882808892198256678) (lf 1007691) (lf 1007691)) (lf 3211559)) (node (node (lf 12684845205) (lf 7600833269868454576168) (lf 12684845205) (lf 12684845205)) (node (lf 106115691421873) (lf 8781695092272004923406) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315693605) (lf 855787295239290930) (lf 7315693605) (lf 7315693605)) (lf 3506545)) (node (node (lf 57727649128457) (lf 116553870164014) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262138234951729288) (lf 93469628776486) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1067481769849749676) (lf 918826693899681832))) (node (node (node (lf 1677795333) (lf 1080987066810892384) (lf 1677795333) (lf 1677795333)) (node (lf 4362477613) (lf 950349690455752712) (lf 4362477613) (lf 4362477613)) (node (lf 1728659) (lf 6567833613938326896676) (lf 1728659) (lf 1728659)) (lf 208915397509212)) (node (node (lf 10268876947) (lf 774706000413687838) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558553) (lf 8560036922513145774088) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820749) (lf 8707664936990316838954) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 104464276177038) (lf 8265006128515753967656) (lf 104464276177038) (lf 104464276177038)) (node (lf 1613893) (lf 6272631656766815633428) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 1153049060304551992) (lf 16040927463) (lf 16040927463)) (lf 774708756306296856)) (node (node (lf 128104447385737) (lf 864791188308705334) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980293) (lf 127554758180906) (lf 13758980293) (lf 13758980293)) (lf 62129856946225) (lf 10939220014)))) (node (node (node (node (lf 1106053) (lf 1080971125167358006) (lf 1106053) (lf 1106053)) (node (lf 59926672416811) (lf 900825483422728250) (lf 59926672416811) (lf 59926672416811)) (node (lf 1071971074416656582) (lf 129754318340146) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 132507057856689)) (node (node (lf 1171595) (lf 7084324427007554584600) (lf 1171595) (lf 1171595)) (node (lf 133053122240658) (lf 1062965522348212272) (lf 133053122240658) (lf 133053122240658)) (node (lf 1777875) (lf 1153022670682914852) (lf 1777875) (lf 1777875)) (lf 3252619)) (node (node (lf 1253401) (lf 8855256897381701435422) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957843482) (lf 1071960074534895624) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140752589652184) (lf 8707691961886615994416) (lf 140752589652184) (lf 140752589652184)) (lf 3424597)) (node (node (lf 88858040197222780681601030) (lf 7822239236948668891180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503843527) (lf 7674647256766074994708) (lf 15503843527) (lf 15503843527)) (node (lf 16175145129) (lf 1153055657777070142) (lf 16175145129) (lf 16175145129)) (lf 756694358199435294))) (node (node (node (lf 4630585349) (lf 900827140743299136) (lf 4630585349) (lf 4630585349)) (node (lf 15906349229) (lf 7600959383852160712768) (lf 15906349229) (lf 15906349229)) (node (lf 5436448841) (lf 129755123646526) (lf 5436448841) (lf 5436448841)) (lf 2007157)) (node (node (lf 5301854223) (lf 8264961083723387158552) (lf 5301854223) (lf 5301854223)) (node (lf 1387172460662915092) (lf 6789041405042750504968) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1777877) (lf 846773498109362214) (lf 1777877) (lf 1777877)) (lf 3522841)) (node (node (lf 7969822186296669536392) (lf 7822338308443889827870) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575583) (lf 129751902421006) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 8707908134668730171440) (lf 1925315) (lf 1925315)) (lf 3309923)) (node (node (lf 57727649128487) (lf 8265042159511796252716) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311039013061) (lf 96768029491236) (lf 119311039013061) (lf 119311039013061)) (lf 1941613) (lf 1080953531370700830))) (node (node (node (lf 2617368583) (lf 954875284275494988) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 8855355999663247949896) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 17181802604) (lf 132506252353737) (lf 132506252353737)) (lf 15638143161)) (node (node (lf 149538950479886) (lf 8265060162915189489688) (lf 149538950479886) (lf 149538950479886)) (node (lf 105015642841255) (lf 17180983304) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810643) (lf 140750106181670) (lf 1810643) (lf 1810643)) (lf 3195179)) (node (node (lf 14832607381) (lf 92362869424168) (lf 14832607381) (lf 14832607381)) (node (lf 141300197744817) (lf 93468420816916) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443580645) (lf 7674701316454277955634) (lf 16443580645) (lf 16443580645)) (lf 3375485)) (node (node (lf 92919941079177) (lf 927847081589604398) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893214411) (lf 12617826342) (lf 13893214411) (lf 13893214411)) (lf 13503521126143666995278) (lf 1080956280485314600))) (node (node (node (lf 40134926082057) (lf 6346391613663047041048) (lf 40134926082057) (lf 40134926082057)) (node (lf 62126769446953) (lf 14161182740) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632852) (lf 7674638258362913259556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17249034479)) (node (node (lf 14295408773) (lf 7379472335485979164702) (lf 14295408773) (lf 14295408773)) (node (lf 3825541145) (lf 7010528434717234380808) (lf 3825541145) (lf 3825541145)) (node (lf 15101305037) (lf 1153022671085568042) (lf 15101305037) (lf 15101305037)) (lf 3473729)) (node (node (lf 319523) (lf 7600977385056530694184) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 846766899831537684) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 1062953978281427006) (lf 16040911015) (lf 16040911015)) (lf 878301993096364056)) (node (node (lf 8560118009301034123428) (lf 1008906378532044854) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832771277) (lf 17181261866) (lf 14832771277) (lf 14832771277)) (lf 62129722695761) (lf 112163272884270)))) (node (node (node (node (lf 1138823) (lf 109964249595962) (lf 1138823) (lf 1138823)) (node (lf 11879686315) (lf 1008911876090232890) (lf 11879686315) (lf 11879686315)) (node (lf 1712209) (lf 107764488110136) (lf 1712209) (lf 1712209)) (lf 141303419314353)) (node (node (lf 11476787339) (lf 7822194189957278826520) (lf 11476787339) (lf 11476787339)) (node (lf 3825623077) (lf 116012436914256) (lf 3825623077) (lf 3825623077)) (node (lf 1728663) (lf 1062952877159186468) (lf 1728663) (lf 1728663)) (lf 3514795)) (node (node (lf 10330573011789929414664) (lf 954849988058759198) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356244535) (lf 1153035862943596552) (lf 35738356244535) (lf 35738356244535)) (node (lf 876647) (lf 882808892869345328) (lf 876647) (lf 876647)) (lf 3359067)) (node (node (lf 819747502366670982) (lf 900814488306401324) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120437257) (lf 7674674278363839266836) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 1153049061915164752) (lf 7449976939) (lf 7449976939)) (lf 819744752982736926))) (node (node (node (lf 10000343173) (lf 954868685058244672) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349391) (lf 7600977398250670227520) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192777) (lf 134153572876356) (lf 62128917192777) (lf 62128917192777)) (lf 16443662549)) (node (node (lf 113810124955783) (lf 918817891968040984) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638441930775) (lf 9002650693891923230728) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272217) (lf 8707655927592038826022) (lf 15101272217) (lf 15101272217)) (lf 3473695)) (node (node (lf 3959644179) (lf 8855392005370522796062) (lf 3959644179) (lf 3959644179)) (node (lf 35738356228145) (lf 7674611224670521081870) (lf 35738356228145) (lf 35738356228145)) (node (lf 1597603) (lf 1153051258790969392) (lf 1597603) (lf 1597603)) (lf 3309929)) (node (node (lf 31339370061861) (lf 100059450884142) (lf 31339370061861) (lf 31339370061861)) (node (lf 119310502109321) (lf 104464611000356) (lf 119310502109321) (lf 119310502109321)) (lf 62129722466349) (lf 107213658374184))) (node (node (node (lf 13355786375) (lf 954876383787122766) (lf 13355786375) (lf 13355786375)) (node (lf 62125695688749) (lf 8855392028460266979400) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080987069898670280) (lf 846768000416923684) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 134155989614776)) (node (node (lf 10134659219) (lf 6346436652957855711262) (lf 10134659219) (lf 10134659219)) (node (lf 828762948696850582) (lf 846766899026231304) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1728667) (lf 6789194546121779052586) (lf 1728667) (lf 1728667)) (lf 3391797)) (node (node (lf 10551960965571011592206) (lf 954855485616799784) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197695665) (lf 12617678868) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676933) (lf 855787295641944120) (lf 15906676933) (lf 15906676933)) (lf 3473789)) (node (node (lf 101716168335497) (lf 927851479636181038) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 130853024677926) (lf 1679437) (lf 1679437)) (lf 16175194343) (lf 864785697394393132))) (node (node (node (lf 110512261111943) (lf 7822131139562495524888) (lf 110512261111943) (lf 110512261111943)) (node (lf 132504104607913) (lf 14161477688) (lf 132504104607913) (lf 132504104607913)) (node (lf 9003002018649834406036) (lf 1153018272636338212) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17181917374)) (node (node (lf 3691192343) (lf 8855211861385427648542) (lf 3691192343) (lf 3691192343)) (node (lf 101717107875993) (lf 7231916385199915925512) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810637) (lf 140750106214442) (lf 1810637) (lf 1810637)) (lf 3178821)) (node (node (lf 1400995) (lf 8265069178910537269288) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 1153011674492731412) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282160193960349040680) (lf 1044942878306795588) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 878307490654584856)) (node (node (lf 8560118009301034107016) (lf 7822284278442500816950) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15906611405) (lf 104465416306736) (lf 15906611405) (lf 15906611405)) (lf 13577312605488510795824) (lf 131952334995502)))) (node (node (node (node (lf 1204363) (lf 113262784528442) (lf 1204363) (lf 1204363)) (node (lf 15906218155) (lf 1008916274136809530) (lf 15906218155) (lf 15906218155)) (node (lf 5436465229) (lf 12752224318) (lf 5436465229) (lf 5436465229)) (lf 9445818464107210014896)) (node (node (lf 1417355) (lf 864774695634190360) (lf 1417355) (lf 1417355)) (node (lf 7852154917) (lf 1071986467847127148) (lf 7852154917) (lf 7852154917)) (node (lf 6510288981) (lf 1153025969217847332) (lf 6510288981) (lf 6510288981)) (lf 3375377)) (node (node (lf 10330573028832560971784) (lf 7527136360068471586846) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356211743) (lf 91268994875406) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990885) (lf 1071960077219250224) (lf 1990885) (lf 1990885)) (lf 3375457)) (node (node (lf 1035927981061849222) (lf 7379562415175108132908) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877768) (lf 1098981673104474132) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 9003083079038570184784) (lf 16846266603) (lf 16846266603)) (lf 864780749256523806))) (node (node (node (lf 1351813) (lf 1080969474624847936) (lf 1351813) (lf 1351813)) (node (lf 61026184060967) (lf 7822347334334842257472) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858317001) (lf 130855843250256) (lf 114912858317001) (lf 114912858317001)) (lf 7986798647)) (node (node (lf 113260302033034) (lf 1080947480969297944) (lf 113260302033034) (lf 113260302033034)) (node (lf 93696104730989123407855638) (lf 91268592222216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 7010564480006927826982) (lf 761931) (lf 761931)) (lf 3195173)) (node (node (lf 1269899) (lf 774711498777133096) (lf 1269899) (lf 1269899)) (node (lf 175926223028272) (lf 8781532962685419290638) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 7010591508201761865778) (lf 7047258181) (lf 7047258181)) (lf 3162479)) (node (node (lf 57728185999397) (lf 1080963973643681838) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035209) (lf 129753378816036) (lf 128107132035209) (lf 128107132035209)) (lf 132507057627309) (lf 107213658472488))) (node (node (node (lf 11208417415) (lf 1008922871206674499) (lf 11208417415) (lf 11208417415)) (node (lf 4362477615) (lf 8855392030659290234956) (lf 4362477615) (lf 4362477615)) (node (lf 679955) (lf 6494019616045590200356) (lf 679955) (lf 679955)) (lf 2056435)) (node (node (lf 7748434236364146507923) (lf 7527028273677414498334) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 6494001586253917896712) (lf 4362543159) (lf 4362543159)) (node (lf 1126020867216195738) (lf 1153018273038991402) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3359031)) (node (node (lf 86441664369572064459407374) (lf 864783491727310888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 127553281785876) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1153025970560024632) (lf 15369543845) (lf 15369543845)) (lf 123156241842243)) (node (node (lf 97318121808009) (lf 1008918473160097838) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947140) (lf 97867943788586) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1080995317913796814) (lf 1008900885470511148))) (node (node (node (lf 110512261243017) (lf 756688303369289752) (lf 110512261243017) (lf 110512261243017)) (node (lf 131954281685164) (lf 15839420524) (lf 131954281685164) (lf 131954281685164)) (node (lf 974937) (lf 8707664933691781955620) (lf 974937) (lf 974937)) (lf 2105569)) (node (node (lf 10268893319) (lf 900806791724908574) (lf 10268893319) (lf 10268893319)) (node (lf 12953526441) (lf 1153018270757289992) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 7010564485504485965872) (lf 1843297) (lf 1843297)) (lf 3293511)) (node (node (lf 88255274378863047984037892) (lf 94561892679724) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 6567833605142233874452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960214593576) (lf 1071971073140834384) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 918841536568459288)) (node (node (lf 90068884478223274941366282) (lf 8265042165009354391606) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465358) (lf 129754184122416) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507192107217) (lf 864791194952532022))))) (node (node (node (node (node (lf 90117) (lf 1008906383028650038) (lf 90117) (lf 90117)) (node (lf 128654337392778) (lf 8265096208204882935862) (lf 128654337392778) (lf 128654337392778)) (node (lf 131405666967695) (lf 12617924658) (lf 131405666967695) (lf 131405666967695)) (lf 141303419363505)) (node (node (lf 900812294652502150) (lf 774702701878804504) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 63225610002451) (lf 950360688256548912) (lf 63225610002451) (lf 63225610002451)) (node (lf 581655) (lf 8560118002699601379364) (lf 581655) (lf 581655)) (lf 17248952513)) (node (node (lf 12282224791) (lf 7084369466302363254814) (lf 12282224791) (lf 12282224791)) (node (lf 11584834533905444192282) (lf 882808890184990728) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1585320401457315920) (lf 7010591507102250238000) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490127)) (node (node (lf 1026915284114751620) (lf 1080958476085477420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 1153018271562596372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 140753327587436) (lf 15638241481) (lf 15638241481)) (lf 1008913529116033048))) (node (node (node (lf 7158066364012550996100) (lf 131952334995514) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906250925) (lf 1080980466318344250) (lf 15906250925) (lf 15906250925)) (node (lf 7583965263) (lf 15973449838) (lf 7583965263) (lf 7583965263)) (lf 16443662515)) (node (node (lf 112161729888388) (lf 819738698957897752) (lf 112161729888388) (lf 112161729888388)) (node (lf 7852040213) (lf 6272532570977943535624) (lf 7852040213) (lf 7852040213)) (node (lf 5973286937) (lf 6567806593440074252326) (lf 5973286937) (lf 5973286937)) (lf 3375385)) (node (node (lf 828746454143238280) (lf 7822320294045380313118) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638307647519) (lf 12617629710) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892547) (lf 8560226095687728234544) (lf 1892547) (lf 1892547)) (lf 3514795)) (node (node (lf 57727112241189) (lf 8855301941074556616748) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 1153055654958497812) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 1153055660864077932) (lf 16040943787) (lf 16040943787)) (lf 954870333990141982))) (node (node (node (lf 1105927) (lf 1080973874818842696) (lf 1105927) (lf 1105927)) (node (lf 34637770743823) (lf 8855446067257749012544) (lf 34637770743823) (lf 34637770743823)) (node (lf 132506252353743) (lf 17181769832) (lf 132506252353743) (lf 132506252353743)) (lf 17248887001)) (node (node (lf 5436219401) (lf 8855301930079440338968) (lf 5436219401) (lf 5436219401)) (node (lf 105015777091751) (lf 114358336749576) (lf 105015777091751) (lf 105015777091751)) (node (lf 614427) (lf 936852087726800934) (lf 614427) (lf 614427)) (lf 3227943)) (node (node (lf 1548443) (lf 7822194198753371848744) (lf 1548443) (lf 1548443)) (node (lf 141300197744829) (lf 1153049057485979662) (lf 141300197744829) (lf 141300197744829)) (node (lf 7852564549) (lf 1062952878098710578) (lf 7852564549) (lf 7852564549)) (lf 3449251)) (node (node (lf 57728185999369) (lf 123151745237038) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769480) (lf 96768163708966) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1080994217999302828) (lf 927848736896958504))) (node (node (node (lf 2751668233) (lf 1080987063388209219) (lf 2751668233) (lf 2751668233)) (node (lf 62126769446957) (lf 950356287525617672) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 6789194542823244169252) (lf 1744981) (lf 1744981)) (lf 208915397443676)) (node (node (lf 14295408787) (lf 6715389548831227346974) (lf 14295408787) (lf 14295408787)) (node (lf 31339772715033) (lf 1153012773199069192) (lf 31339772715033) (lf 31339772715033)) (node (lf 761941) (lf 1153019372550635562) (lf 761941) (lf 761941)) (lf 3375425)) (node (node (lf 855771350710796430) (lf 8855301938875533361192) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 46734412161093) (lf 6493992585651732906004) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 1153051259327840312) (lf 15638257863) (lf 15638257863)) (lf 878296495538143256)) (node (node (lf 101716705222793) (lf 900819985864540214) (lf 101716705222793) (lf 101716705222793)) (node (lf 15906480331) (lf 129753781469226) (lf 15906480331) (lf 15906480331)) (lf 62129856913489) (lf 13086703662)))) (node (node (node (node (lf 1204357) (lf 105564055535674) (lf 1204357) (lf 1204357)) (node (lf 59926403964965) (lf 918839882200645690) (lf 59926403964965) (lf 59926403964965)) (node (lf 936862535504150670) (lf 134152364916786) (lf 936862535504150670) (lf 936862535504150670)) (lf 141303419347153)) (node (node (lf 1269899) (lf 7379472332187444281368) (lf 1269899) (lf 1269899)) (node (lf 1089971177395601554) (lf 1071972721602969648) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777863) (lf 855787294299766820) (lf 1777863) (lf 1777863)) (lf 3293443)) (node (node (lf 31337759301641) (lf 864777994169171998) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559213) (lf 140750105935880) (lf 12953559213) (lf 12953559213)) (node (lf 140752589652176) (lf 9002839867066505691184) (lf 140752589652176) (lf 140752589652176)) (lf 3490133)) (node (node (lf 88859811084653856798556166) (lf 8264961094718503436332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 9002812830075578630164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789159081) (lf 9002947964452679057476) (lf 132506789159081) (lf 132506789159081)) (lf 774708756708950046))) (node (node (node (lf 4630683653) (lf 918839888039215168) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 7822320312737077985344) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192781) (lf 134153170223166) (lf 62128917192781) (lf 62128917192781)) (lf 958579)) (node (node (lf 5301985295) (lf 8855256894083166552088) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 7010402333927667777544) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 7010555472807673069606) (lf 14564368537) (lf 14564368537)) (lf 3359007)) (node (node (lf 972878684850667656) (lf 8265060166213724373022) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292319) (lf 130851414065166) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 8781695110963702595632) (lf 1925283) (lf 1925283)) (lf 3342691)) (node (node (lf 31338833174537) (lf 7822347323339725979692) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 97867541135396) (lf 128107132035269) (lf 128107132035269)) (lf 7584194667) (lf 774711505823563816))) (node (node (node (lf 9597689991) (lf 1008918477656555596) (lf 9597689991) (lf 9597689991)) (node (lf 26941189365801) (lf 7822347338732888768584) (lf 26941189365801) (lf 26941189365801)) (node (lf 1008921229322191048) (lf 17181868148) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 140753864818904)) (node (node (lf 1225023082331226120) (lf 8855355973274968883224) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 105015642742935) (lf 6125057697579801018376) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 8560226090190170095654) (lf 2056413) (lf 2056413)) (lf 3244331)) (node (node (lf 1810621) (lf 864783491727212584) (lf 1810621) (lf 1810621)) (node (lf 106115557171377) (lf 96766955749396) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638241477) (lf 1153025970157371442) (lf 15638241477) (lf 15638241477)) (lf 3391869)) (node (node (lf 101716705222823) (lf 954868679756480558) (lf 101716705222823) (lf 101716705222823)) (node (lf 15772262603) (lf 114360350015526) (lf 15772262603) (lf 15772262603)) (lf 110620845065368920025317422) (lf 107213926809644))) (node (node (node (lf 79791760605869319544422404) (lf 7084261376612771282968) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7583703081) (lf 14161313828) (lf 7583703081) (lf 7583703081)) (node (lf 134704470204565) (lf 8560081973902582349860) (lf 134704470204565) (lf 134704470204565)) (lf 17249034431)) (node (node (lf 954846693886673028) (lf 7527046288075924013086) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953443865) (lf 6789194527430081380360) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843421) (lf 936852087995236394) (lf 1843421) (lf 1843421)) (lf 3506497)) (node (node (lf 352291) (lf 7822338313941447966760) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 7674584206371291693076) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 1098982775300456510) (lf 15503777959) (lf 15503777959)) (lf 89620398686232)) (node (node (lf 8560081976655523119240) (lf 1080963973643714614) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15906513101) (lf 97868346441776) (lf 15906513101) (lf 15906513101)) (lf 62129722695729) (lf 116561319460910)))) (node (node (node (node (lf 1204359) (lf 112161125400634) (lf 1204359) (lf 1204359)) (node (lf 130304007577771) (lf 1080969471201902650) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535523156041) (lf 127555697705016) (lf 44535523156041) (lf 44535523156041)) (lf 132506789224625)) (node (node (lf 13624270987) (lf 8264916047727113371672) (lf 13624270987) (lf 13624270987)) (node (lf 3825623061) (lf 1062977069569114216) (lf 3825623061) (lf 3825623061)) (node (lf 1630359) (lf 1071960076413943844) (lf 1630359) (lf 1630359)) (lf 3547567)) (node (node (lf 10330573028832560988180) (lf 1008893184392511518) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356244527) (lf 1153049057083326472) (lf 35738356244527) (lf 35738356244527)) (node (lf 106994141370981130044981282) (lf 936852088397889584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391835)) (node (node (lf 1035927981128999074) (lf 918828887084318764) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259970569) (lf 9002839851673342902292) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 8781713142954398154832) (lf 7315742763) (lf 7315742763)) (lf 878301993499017246))) (node (node (node (lf 11074084997) (lf 954870336271843392) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060971) (lf 7822338327135587500096) (lf 61026184060971) (lf 61026184060971)) (node (lf 6510223433) (lf 17181474884) (lf 6510223433) (lf 6510223433)) (lf 16443547861)) (node (node (lf 86871016292486) (lf 927825091356999704) (lf 86871016292486) (lf 86871016292486)) (node (lf 34638307680295) (lf 81372987424776) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777865) (lf 9002803832771928522790) (lf 1777865) (lf 1777865)) (lf 3490079)) (node (node (lf 3959644171) (lf 8855446048566051340318) (lf 3959644171) (lf 3959644171)) (node (lf 1441187619047669808) (lf 7010555459613533536270) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 1153052358302613552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342697)) (node (node (lf 26940786647049) (lf 864791188308672558) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 107763145932836) (lf 128106595131529) (lf 128106595131529)) (lf 7315497005) (lf 819747502097350696))) (node (node (node (lf 10134610055) (lf 1008919579315667022) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622121) (lf 8855446071655795523656) (lf 35737416622121) (lf 35737416622121)) (node (lf 1080987069898653896) (lf 7674593222366639472676) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 140753059381432)) (node (node (lf 12013707411) (lf 756691602709479454) (lf 12013707411) (lf 12013707411)) (node (lf 855785096552431766) (lf 8560027915313891016712) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 2056395) (lf 846773498377797674) (lf 2056395) (lf 2056395)) (lf 3424565)) (node (node (lf 10551960982613777399830) (lf 1008898681950552104) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9445602264933595545776) (lf 104463537258516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676901) (lf 882808893406216248) (lf 15906676901) (lf 15906676901)) (lf 3506557)) (node (node (lf 128105521160359) (lf 1008916274136809518) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551710789) (lf 134151559610406) (lf 59928551710789) (lf 59928551710789)) (lf 16175194319) (lf 878307491996762156))) (node (node (node (lf 92919001325701) (lf 8264852997332330070040) (lf 92919001325701) (lf 92919001325701)) (node (lf 105564995944616) (lf 1728700) (lf 105564995944616) (lf 105564995944616)) (node (lf 9002984002601856041108) (lf 6789203550022498926628) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17181819070)) (node (node (lf 3691241495) (lf 819741997224280094) (lf 3691241495) (lf 3691241495)) (node (lf 12416639145) (lf 7674638242969750470664) (lf 12416639145) (lf 12416639145)) (node (lf 794719) (lf 1153051258388316202) (lf 794719) (lf 794719)) (lf 3195205)) (node (node (lf 1466531) (lf 8855392010868080934952) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 6494019607249497178132) (lf 117111747289221) (lf 117111747289221)) (node (lf 108807456308923179341512744) (lf 1071964476071067716) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 900809545872900120)) (node (node (lf 32438747504683) (lf 8265006136212335362102) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898132676) (lf 107763951239216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13577312605488242360368) (lf 131954482479150)))) (node (node (node (node (lf 1335435) (lf 116559171977274) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 1080973869248479290) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412361) (lf 13154877508) (lf 53331750412361) (lf 53331750412361)) (lf 8892402629997261095088)) (node (node (lf 1679499) (lf 900803493190025240) (lf 1679499) (lf 1679499)) (node (lf 7852154901) (lf 140753864646772) (lf 7852154901) (lf 7852154901)) (node (lf 5973385289) (lf 8560226089090658467876) (lf 5973385289) (lf 5973385289)) (lf 3457297)) (node (node (lf 101715094462613) (lf 7822284265248361283614) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356146207) (lf 93468018163726) (lf 35738356146207) (lf 35738356146207)) (node (lf 1876163) (lf 140750106263600) (lf 1876163) (lf 1876163)) (lf 3408225)) (node (node (lf 1384489) (lf 7527136367765052981292) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 140750106034196) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726091) (lf 8781713156148537688168) (lf 15906726091) (lf 15906726091)) (lf 878307491057238046))) (node (node (node (lf 1613957) (lf 1080971125838446656) (lf 1613957) (lf 1613957)) (node (lf 34637904994319) (lf 8265069192104676802624) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573325) (lf 17181573200) (lf 123709085573325) (lf 123709085573325)) (lf 17248985321)) (node (node (lf 113260302033030) (lf 7379562404179991855128) (lf 113260302033030) (lf 113260302033030)) (node (lf 93696104730989123407757334) (lf 93467615510536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007709) (lf 1153019372282200102) (lf 1007709) (lf 1007709)) (lf 3309861)) (node (node (lf 10671579283) (lf 7084324435803647606824) (lf 10671579283) (lf 10671579283)) (node (lf 1441187619047669808) (lf 8560226076996030562318) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258149) (lf 7674674294856513683506) (lf 7047258149) (lf 7047258149)) (lf 3342703)) (node (node (lf 57727112224777) (lf 105557411708974) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769540) (lf 130852890460196) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1080994218402152652) (lf 864783498371137576))) (node (node (node (lf 13356032135) (lf 1008922877850550356) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446959) (lf 8855446073854818779212) (lf 62126769446959) (lf 62126769446959)) (node (lf 1745107) (lf 6567806592340562624548) (lf 1745107) (lf 1745107)) (lf 2056427)) (node (node (lf 1220629) (lf 7822176178857304195102) (lf 1220629) (lf 1220629)) (node (lf 3825655849) (lf 6789149491433807593480) (lf 3825655849) (lf 3825655849)) (node (lf 6510321749) (lf 6789203553321033809962) (lf 6510321749) (lf 6510321749)) (lf 3359035)) (node (node (lf 87421510402190) (lf 1008898681950650408) (lf 87421510402190) (lf 87421510402190)) (node (lf 1614019) (lf 129752305074196) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 8560226100085774745656) (lf 7449944167) (lf 7449944167)) (lf 734173610880778264)) (node (node (lf 128104984289445) (lf 1008919572671741998) (lf 128104984289445) (lf 128104984289445)) (node (lf 12249052440094493458500) (lf 101166478721066) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 1974385) (lf 1008913530458210348))) (node (node (node (lf 756688309476966532) (lf 756688304174596120) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131954281685160) (lf 2097363) (lf 131954281685160) (lf 131954281685160)) (node (lf 729111) (lf 9002812838871671652388) (lf 729111) (lf 729111)) (lf 2105537)) (node (node (lf 12282175639) (lf 954849988058660894) (lf 12282175639) (lf 12282175639)) (node (lf 12953526425) (lf 1153019370268934152) (lf 12953526425) (lf 12953526425)) (node (lf 12986944728738600517712) (lf 8707664940288851722288) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424585)) (node (node (lf 774711505958748292) (lf 864785690750468140) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412670170696942895236) (lf 6789194534027151147028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145191) (lf 1098992670905106512) (lf 16175145191) (lf 16175145191)) (lf 927848735823216664)) (node (node (lf 94569476931722) (lf 8855337975369133785142) (lf 94569476931722) (lf 94569476931722)) (node (lf 100949364644900102929432590) (lf 130853695766576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192107185) (lf 878307492667850806))))) (node (node (node (node (node (lf 90119) (lf 1008913531129298998) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 8855392018564662329398) (lf 1417261) (lf 1417261)) (node (lf 131405532717255) (lf 114361155321906) (lf 131405532717255) (lf 131405532717255)) (lf 132507191877809)) (node (node (lf 900812294652502148) (lf 6715389545532692463640) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 100067571941522) (lf 116011094638640) (lf 100067571941522) (lf 100067571941522)) (node (lf 974871) (lf 8707691955289546227748) (lf 974871) (lf 974871)) (lf 17248821441)) (node (node (lf 12282159239) (lf 7379517371482252951582) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751532957909034) (lf 936852085713534984) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1153045214430691536) (lf 7674674293757002055728) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3539279)) (node (node (lf 1368103) (lf 819749694074175532) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 6789203541226405904404) (lf 13893181639) (lf 13893181639)) (node (lf 15638241449) (lf 140753461805166) (lf 15638241449) (lf 15638241449)) (lf 1080953530968047640))) (node (node (node (lf 1409359877) (lf 131954482479162) (lf 1409359877) (lf 1409359877)) (node (lf 12684992677) (lf 1080987063388209210) (lf 12684992677) (lf 12684992677)) (node (lf 53331750395977) (lf 16376103028) (lf 53331750395977) (lf 53331750395977)) (lf 16846315699)) (node (node (lf 1171471) (lf 7379517368183718068248) (lf 1171471) (lf 1171471)) (node (lf 1387139474911428628) (lf 6493893499862860808200) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 15101272277) (lf 6567833615037838524454) (lf 15101272277) (lf 15101272277)) (lf 3408153)) (node (node (lf 972861642219094152) (lf 8265042151815214858270) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691372703) (lf 114358739402766) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892515) (lf 8707800048277673082928) (lf 1892515) (lf 1892515)) (lf 3539297)) (node (node (lf 31339370061863) (lf 7527172396562072010796) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912455614601) (lf 91270471270436) (lf 114912455614601) (lf 114912455614601)) (lf 16846250155) (lf 1008895937332641822))) (node (node (node (lf 1006706695) (lf 927853686511222860) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810447) (lf 7822338331533634011208) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085556937) (lf 130857722298476) (lf 123709085556937) (lf 123709085556937)) (lf 17248886969)) (node (node (lf 149536802717704) (lf 7600959361861928157208) (lf 149536802717704) (lf 149536802717704)) (node (lf 105015777091735) (lf 127552476479496) (lf 105015777091735) (lf 105015777091735)) (node (lf 1007643) (lf 1044938478783889446) (lf 1007643) (lf 1007643)) (lf 3326247)) (node (node (lf 1548437) (lf 8264916056523206393896) (lf 1548437) (lf 1548437)) (node (lf 106115691389105) (lf 90169885884436) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778560549) (lf 1098981675117740082) (lf 6778560549) (lf 6778560549)) (lf 3187075)) (node (node (lf 97318121824421) (lf 131948912001070) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443753096) (lf 97867675353126) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1957999) (lf 1008898686447255592))) (node (node (node (lf 4899151881) (lf 1080987068958376032) (lf 4899151881) (lf 4899151881)) (node (lf 7583703085) (lf 1044951121154342920) (lf 7583703085) (lf 7583703085)) (node (lf 64327135043605) (lf 846773497975144484) (lf 64327135043605) (lf 64327135043605)) (lf 1711434936395595868)) (node (node (lf 10268876933) (lf 774706001218994206) (lf 10268876933) (lf 10268876933)) (node (lf 4362543145) (lf 6494019600652427411464) (lf 4362543145) (lf 4362543145)) (node (lf 761933) (lf 846777896424374314) (lf 761933) (lf 761933)) (lf 3408193)) (node (node (lf 1335331) (lf 7527172394363048755240) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 6567779561946705330196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1153055657374416952) (lf 15638257831) (lf 15638257831)) (lf 107212584632344)) (node (node (lf 128105521225897) (lf 918834384642457654) (lf 128105521225897) (lf 128105521225897)) (node (lf 130306155323589) (lf 130853293113386) (lf 130306155323589) (lf 130306155323589)) (lf 62129856913457) (lf 105564055535662)))) (node (node (node (node (lf 1335429) (lf 107215269134394) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 927847081589604410) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071971074416656526) (lf 17181327410) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 141303419347121)) (node (node (lf 1400971) (lf 7527046284777389129752) (lf 1400971) (lf 1400971)) (node (lf 133052920774802) (lf 140751649783858) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777815) (lf 936852087592583204) (lf 1777815) (lf 1777815)) (lf 3326211)) (node (node (lf 31337759285257) (lf 900806791725006878) (lf 31337759285257) (lf 31337759285257)) (node (lf 12886450348) (lf 1153025967338799112) (lf 12886450348) (lf 12886450348)) (node (lf 140752589619408) (lf 1153022671488221232) (lf 140752589619408) (lf 140752589619408)) (lf 3539285)) (node (node (lf 88859811120682653817520134) (lf 8855256905078282829868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1153019371074240532) (lf 1646665) (lf 1646665)) (node (lf 15638012073) (lf 8707908152260916215888) (lf 15638012073) (lf 15638012073)) (lf 878296495940796446))) (node (node (node (lf 4630814725) (lf 918841539252813888) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349415) (lf 8265042170506912530496) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223437) (lf 17181425726) (lf 6510223437) (lf 6510223437)) (lf 958565)) (node (node (lf 43433863667727) (lf 864774695634288664) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638441930803) (lf 7674485120582419595272) (lf 34638441930803) (lf 34638441930803)) (node (lf 15101272265) (lf 7674638259462424887334) (lf 15101272265) (lf 15101272265)) (lf 3408159)) (node (node (lf 972878684850651272) (lf 8265069173412979130398) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105565935550622) (lf 17181032462) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990851) (lf 1153049059767681072) (lf 1990851) (lf 1990851)) (lf 3178857)) (node (node (lf 57728185999399) (lf 8265096202707324796972) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 101166076067876) (lf 114912455598217) (lf 114912455598217)) (lf 7584194637) (lf 878296496611885096))) (node (node (node (lf 10134560903) (lf 1008918479804039244) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622125) (lf 8265069196502723313736) (lf 35737416622125) (lf 35737416622125)) (node (lf 1080978823360118984) (lf 6494001601647080685604) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 140753864818872)) (node (node (lf 149538950479880) (lf 8265096191712208519192) (lf 149538950479880) (lf 149538950479880)) (node (lf 855785096552530086) (lf 6493992579054663139336) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1728715) (lf 1153049059096592422) (lf 1728715) (lf 1728715)) (lf 3326251)) (node (node (lf 120958896783508) (lf 900812289283047464) (lf 120958896783508) (lf 120958896783508)) (node (lf 141300197728441) (lf 97866467393556) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241445) (lf 1153051258925187122) (lf 15638241445) (lf 15638241445)) (lf 3416479)) (node (node (lf 97318121824393) (lf 1008911876090232878) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893197963) (lf 127554489745446) (lf 13893197963) (lf 13893197963)) (lf 13503516619794991923246) (lf 94568939208748))) (node (node (node (lf 92919001325703) (lf 7379409281792660979736) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583834161) (lf 14161362986) (lf 7583834161) (lf 7583834161)) (node (lf 9003002018649834406084) (lf 8707655926492527198244) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17248936127)) (node (node (lf 1237015) (lf 7822194193255813709854) (lf 1237015) (lf 1237015)) (node (lf 106115288719513) (lf 846773496096096264) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832804045) (lf 1044938479052324906) (lf 14832804045) (lf 14832804045)) (lf 3522881)) (node (node (lf 1351843) (lf 8265060171711282511912) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 8707601874500905631764) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 140750240579646) (lf 1908841) (lf 1908841)) (lf 107212584730648)) (node (node (lf 8560118005452542083208) (lf 7379562420672666271798) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14832738501) (lf 101166881374256) (lf 14832738501) (lf 14832738501)) (lf 62129722499121) (lf 123156241842222)))) (node (node (node (node (lf 1335431) (lf 112163272884282) (lf 1335431) (lf 1335431)) (node (lf 11611234469) (lf 927851479636181050) (lf 11611234469) (lf 11611234469)) (node (lf 53331750412365) (lf 134152767569976) (lf 53331750412365) (lf 53331750412365)) (lf 141303419117745)) (node (node (lf 11476885643) (lf 8855211858086892765208) (lf 11476885643) (lf 11476885643)) (node (lf 7852204083) (lf 1071984268823871592) (lf 7852204083) (lf 7852204083)) (node (lf 118761350283414) (lf 1098981674178215972) (lf 118761350283414) (lf 118761350283414)) (lf 3293449)) (node (node (lf 84628054252196339615170568) (lf 1080950779504181278) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356244511) (lf 1153051256106614792) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892581) (lf 1044938479454978096) (lf 1892581) (lf 1892581)) (lf 3490139)) (node (node (lf 1035920284480454790) (lf 954857684640153644) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874249) (lf 1153022669609173012) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 9003074071839315427408) (lf 7449960491) (lf 7449960491)) (lf 89620801339422))) (node (node (node (lf 13221568645) (lf 1008911880586788928) (lf 13221568645) (lf 13221568645)) (node (lf 34637904994343) (lf 8265060184905422045248) (lf 34637904994343) (lf 34637904994343)) (node (lf 7583965257) (lf 127557308317776) (lf 7583965257) (lf 7583965257)) (lf 134706416615636)) (node (node (lf 927828394254614662) (lf 954846689523875864) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93694038668630720082395158) (lf 6493920521460625080328) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564270233) (lf 1153018272770555942) (lf 14564270233) (lf 14564270233)) (lf 3522847)) (node (node (lf 1302683) (lf 774711497971826728) (lf 1302683) (lf 1302683)) (node (lf 1441187619047669808) (lf 140750105985038) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315726437) (lf 1153055656837546032) (lf 7315726437) (lf 7315726437)) (lf 3195245)) (node (node (lf 57727649128485) (lf 900819985864507438) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668971721) (lf 114360215797796) (lf 128107668971721) (lf 128107668971721)) (lf 110016382146554406048989228) (lf 878301994170105896))) (node (node (node (lf 11208351879) (lf 1008922871206674467) (lf 11208351879) (lf 11208351879)) (node (lf 3288719401) (lf 8265069198701746569292) (lf 3288719401) (lf 3288719401)) (node (lf 696403) (lf 8560036937906308562980) (lf 696403) (lf 696403)) (lf 2056315)) (node (node (lf 12013723795) (lf 7084306415907579953182) (lf 12013723795) (lf 12013723795)) (node (lf 855784546461073558) (lf 1153011673687425032) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1663131) (lf 7010555475006696325162) (lf 1663131) (lf 1663131)) (lf 3506485)) (node (node (lf 10551960982613777399822) (lf 1080956277062221864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620231151800) (lf 107762072190996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 936852088934760504) (lf 16443547845) (lf 16443547845)) (lf 3539325)) (node (node (lf 128104447402121) (lf 1080973869248479278) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162629) (lf 17181229094) (lf 59928820162629) (lf 59928820162629)) (lf 16040943823) (lf 954857689941966892))) (node (node (node (lf 110511187370117) (lf 8855148807692109463576) (lf 110511187370117) (lf 110511187370117)) (node (lf 1080969475564863656) (lf 14161674320) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9003002017000365523092) (lf 846774597486788644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16779165886)) (node (node (lf 10268893331) (lf 86865311285278) (lf 10268893331) (lf 10268893331)) (node (lf 12416639129) (lf 8560081958509419560968) (lf 12416639129) (lf 12416639129)) (node (lf 778319) (lf 1153055656434892842) (lf 778319) (lf 778319)) (lf 3293509)) (node (node (lf 1351717) (lf 8855446054063609479208) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 8707628896098669903892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282128667113555558440) (lf 140750643232836) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 900827138058944536)) (node (node (lf 25841543503883) (lf 8855301946572114755638) (lf 25841543503883) (lf 25841543503883)) (node (lf 1695823) (lf 114361021104176) (lf 1695823) (lf 1695823)) (lf 13577312604388730732592) (lf 100066497347638)))) (node (node (node (node (lf 1597579) (lf 116561319460922) (lf 1597579) (lf 1597579)) (node (lf 11879686309) (lf 954875276826345530) (lf 11879686309) (lf 11879686309)) (node (lf 5436465225) (lf 13960183888) (lf 5436465225) (lf 5436465225)) (lf 9445818464107209818288)) (node (node (lf 1417349) (lf 918817891967942680) (lf 1417349) (lf 1417349)) (node (lf 3825508373) (lf 78074452492296) (lf 3825508373) (lf 3825508373)) (node (lf 5973385241) (lf 1153049058962374692) (lf 5973385241) (lf 5973385241)) (lf 3490065)) (node (node (lf 101715094462601) (lf 8265006123018195828766) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576148527) (lf 96766553096206) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876131) (lf 1153025970023153712) (lf 1876131) (lf 1876131)) (lf 3440993)) (node (node (lf 26940786663461) (lf 7600923344060025405484) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 1153025968144105492) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 1153051262549065832) (lf 15906726059) (lf 15906726059)) (lf 900827138461597726))) (node (node (node (lf 11074183301) (lf 927851487487967304) (lf 11074183301) (lf 11074183301)) (node (lf 34637770743847) (lf 8855365002464456196160) (lf 34637770743847) (lf 34637770743847)) (node (lf 132505178595533) (lf 129757942218856) (lf 132505178595533) (lf 132505178595533)) (lf 17248985273)) (node (node (lf 3288457225) (lf 7527136356769936703512) (lf 3288457225) (lf 3288457225)) (node (lf 105015777091763) (lf 96766150443016) (lf 105015777091763) (lf 105015777091763)) (node (lf 761883) (lf 846777896155938854) (lf 761883) (lf 761883)) (lf 3326245)) (node (node (lf 10671579275) (lf 7379472340983537303592) (lf 10671579275) (lf 10671579275)) (node (lf 175926222979120) (lf 8707800029585975410702) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852630117) (lf 9002839868166017318962) (lf 7852630117) (lf 7852630117)) (lf 3457393)) (node (node (lf 31339370061833) (lf 109955995090990) (lf 31339370061833) (lf 31339370061833)) (node (lf 7969930299079227113608) (lf 134151425392676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1080994218402152620) (lf 878307491728326696))) (node (node (node (lf 1122313) (lf 1080980471888609364) (lf 1122313) (lf 1122313)) (node (lf 7583703087) (lf 8855446074954330406990) (lf 7583703087) (lf 7583703087)) (node (lf 1728707) (lf 6789167521225479897124) (lf 1728707) (lf 1728707)) (lf 1711434936395595868)) (node (node (lf 46730922074131) (lf 8264898036627138740254) (lf 46730922074131) (lf 46730922074131)) (node (lf 3825655833) (lf 846767998537875464) (lf 3825655833) (lf 3825655833)) (node (lf 6510321741) (lf 846774597889441834) (lf 6510321741) (lf 6510321741)) (lf 3391803)) (node (node (lf 104464276209814) (lf 7527136365566029725736) (lf 104464276209814) (lf 104464276209814)) (node (lf 1630403) (lf 134150351650836) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 8707800052675719594040) (lf 7047274535) (lf 7047274535)) (lf 878288798956634136)) (node (node (lf 101716168319113) (lf 1080980466318344238) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285802504266) (lf 12617859114) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 62129856946281) (lf 100066497314862))) (node (node (node (lf 900803497552822404) (lf 7084306412609045069848) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1080969475564863656) (lf 950356289404665892) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 680007) (lf 1153019372147982372) (lf 680007) (lf 680007)) (lf 17248952545)) (node (node (lf 10671546515) (lf 1008893184392413214) (lf 10671546515) (lf 10671546515)) (node (lf 12416524441) (lf 846777894142672904) (lf 12416524441) (lf 12416524441)) (node (lf 12986944728738600517712) (lf 9002812845468741419056) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391821)) (node (node (lf 1026915284316102818) (lf 918828887084220460) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8412670172895966150788) (lf 846773496901402644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257865) (lf 140751448539216) (lf 15638257865) (lf 15638257865)) (lf 954852741401444376)) (node (node (lf 128654404575394) (lf 7822338321638029361206) (lf 128654404575394) (lf 128654404575394)) (node (lf 100949364644899552838074382) (lf 134152230699056) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507192074449) (lf 900827140072210486))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080963977066709046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 8855446061760190873654) (lf 26941055131685) (lf 26941055131685)) (node (lf 113813078204559) (lf 127555295051826) (lf 113813078204559) (lf 113813078204559)) (lf 141303419347177)) (node (node (lf 2885804043) (lf 774702702684110872) (lf 2885804043) (lf 2885804043)) (node (lf 133053122240674) (lf 1044951123838697520) (lf 133053122240674) (lf 133053122240674)) (node (lf 103367511432038938879508502) (lf 9002839860469435924516) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3162371)) (node (node (lf 6715326495144419672198) (lf 8264961087021922041886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11585104751532957909018) (lf 1044938476770623496) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709823844560) (lf 8560118009296671146032) (lf 123709823844560) (lf 123709823844560)) (lf 3391829)) (node (node (lf 30239724216359) (lf 7084369473998944649260) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512007) (lf 846774596413046804) (lf 13490512007) (lf 13490512007)) (node (lf 16175145161) (lf 140753864458356) (lf 16175145161) (lf 16175145161)) (lf 1080971123154092056))) (node (node (node (lf 2483101701) (lf 900825489529700416) (lf 2483101701) (lf 2483101701)) (node (lf 15906218149) (lf 7527172407557188288576) (lf 15906218149) (lf 15906218149)) (node (lf 62127843418185) (lf 2097340) (lf 62127843418185) (lf 62127843418185)) (lf 1126034063570387122)) (node (node (lf 3154370575) (lf 7527091320773662916632) (lf 3154370575) (lf 3154370575)) (node (lf 1387172460663029780) (lf 6567680476157833232392) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 14564368585) (lf 6789194543922755797030) (lf 14564368585) (lf 14564368585)) (lf 3424537)) (node (node (lf 972878684850667668) (lf 8855337962174994251806) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575607) (lf 127552879132686) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 8781587024572645507120) (lf 1990891) (lf 1990891)) (lf 3162467)) (node (node (lf 26940786663433) (lf 7822320301741961707564) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 93469494558756) (lf 128106595147913) (lf 128106595147913)) (lf 15772246187) (lf 1008913529518686238))) (node (node (node (lf 2617319431) (lf 954875282128011340) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 8265060189303468556360) (lf 61026049777679) (lf 61026049777679)) (node (lf 132505178579145) (lf 134156257230956) (lf 132505178579145) (lf 132505178579145)) (lf 17248755897)) (node (node (lf 149538950201352) (lf 7822338305145354944536) (lf 149538950201352) (lf 149538950201352)) (node (lf 101717107859607) (lf 134149546344456) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 1071960076548161574) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162411)) (node (node (lf 1810581) (lf 8855211866882985787432) (lf 1810581) (lf 1810581)) (node (lf 141300197744825) (lf 91269397528596) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 140750106279986) (lf 15906709733) (lf 15906709733)) (lf 3219847)) (node (node (lf 101716168335525) (lf 900825483422728238) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302231115) (lf 101166210285606) (lf 5302231115) (lf 5302231115)) (lf 62129856700463) (lf 1008913530189774888))) (node (node (node (lf 4899282953) (lf 6198817661073102192664) (lf 4899282953) (lf 4899282953)) (node (lf 4362477609) (lf 140751649439752) (lf 4362477609) (lf 4362477609)) (node (lf 102762974726248130400632900) (lf 7010555471708161441828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 208914994790492)) (node (node (lf 14295441557) (lf 7084324430306089467934) (lf 14295441557) (lf 14295441557)) (node (lf 4362543129) (lf 846770197561163784) (lf 4362543129) (lf 4362543129)) (node (lf 15101305045) (lf 8707691958588081111082) (lf 15101305045) (lf 15101305045)) (lf 3440961)) (node (node (lf 303139) (lf 8265042157312772997160) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 6789140490831622602772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 936853188714823742) (lf 16040911047) (lf 16040911047)) (lf 819744752580083736)) (node (node (lf 128104984289417) (lf 954863182198292534) (lf 128104984289417) (lf 128104984289417)) (node (lf 14027432133) (lf 134151828045866) (lf 14027432133) (lf 14027432133)) (lf 62129856716849) (lf 107215269134382)))) (node (node (node (node (lf 1597573) (lf 109962102112314) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 954868679756480570) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071970524325265550) (lf 12617973816) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 132507057660081)) (node (node (lf 1663115) (lf 7600833261072361553944) (lf 1663115) (lf 1663115)) (node (lf 1089971177395601554) (lf 116011094704184) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728711) (lf 1044938478649671716) (lf 1728711) (lf 1728711)) (lf 3350935)) (node (node (lf 10330428896601853558792) (lf 918821190502924318) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564735) (lf 8560226073697495678984) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 855787295105073200) (lf 843877) (lf 843877)) (lf 3473751)) (node (node (lf 127005875298439) (lf 864785690750566444) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874309) (lf 846777894947979284) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855486620552901755048) (lf 8781695128555888640080) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 89620801241118))) (node (node (node (lf 1122437) (lf 927848738507571264) (lf 1122437) (lf 1122437)) (node (lf 34637904994347) (lf 8855337980866691924032) (lf 34637904994347) (lf 34637904994347)) (node (lf 7583965261) (lf 114362363281476) (lf 7583965261) (lf 7583965261)) (lf 958549)) (node (node (lf 113810124955787) (lf 900803493190123544) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772796967) (lf 8781289765007005958152) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843417) (lf 8560081975002093977638) (lf 1843417) (lf 1843417)) (lf 3440927)) (node (node (lf 3959676955) (lf 8265096195010743402526) (lf 3959676955) (lf 3959676955)) (node (lf 1581121) (lf 7674593210272011567118) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 8781713125362212110384) (lf 1990819) (lf 1990819)) (lf 3211625)) (node (node (lf 57727112241161) (lf 8855392013067104190508) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 12617809956) (lf 128107668906181) (lf 128107668906181)) (lf 7584194605) (lf 92369915854888))) (node (node (node (lf 11208302727) (lf 1080976073842098252) (lf 11208302727) (lf 11208302727)) (node (lf 3288719405) (lf 8855365006862502707272) (lf 3288719405) (lf 3288719405)) (node (lf 1080987069898670284) (lf 6789149506826970382372) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 140753864687800)) (node (node (lf 82814444134824463330082835) (lf 8855446045267516456984) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 855785096552530070) (lf 6789140484234552836104) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 2056403) (lf 6567833617236861780010) (lf 2056403) (lf 2056403)) (lf 3375413)) (node (node (lf 1302559) (lf 918826688060964904) (lf 1302559) (lf 1302559)) (node (lf 141300197728433) (lf 101165002326036) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443613413) (lf 1153055656971763762) (lf 16443613413) (lf 16443613413)) (lf 3441021)) (node (node (lf 128104984289447) (lf 1080969471201902638) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634004080183119200394) (lf 129753513033766) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175194347) (lf 107213926907948))) (node (node (node (lf 110511187370119) (lf 7526983234382605828120) (lf 110511187370119) (lf 110511187370119)) (node (lf 132503030833321) (lf 14161412144) (lf 132503030833321) (lf 132503030833321)) (node (lf 8117540287063797563540) (lf 9002803831672416895012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17181917422)) (node (node (lf 2080579607) (lf 8264916051025648255006) (lf 2080579607) (lf 2080579607)) (node (lf 12953526455) (lf 7010555456314998652936) (lf 12953526455) (lf 12953526455)) (node (lf 1810645) (lf 1062952877561839658) (lf 1810645) (lf 1810645)) (lf 3547567)) (node (node (lf 1368227) (lf 8855355982071061905448) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 9002749779680795328532) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129453998121) (lf 936856487249707076) (lf 62129453998121) (lf 62129453998121)) (lf 864780748853870616)) (node (node (lf 8560118009301034123400) (lf 7527136373262611120182) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906480325) (lf 12617908272) (lf 15906480325) (lf 15906480325)) (lf 62129454063665) (lf 123158389325870)))) (node (node (node (node (lf 1597575) (lf 113260637044794) (lf 1597575) (lf 1597575)) (node (lf 12684992683) (lf 954873077803057210) (lf 12684992683) (lf 12684992683)) (node (lf 62127843434573) (lf 17181376568) (lf 62127843434573) (lf 62127843434573)) (lf 9445818464107210014928)) (node (node (lf 13624500363) (lf 83566776401944) (lf 13624500363) (lf 13624500363)) (node (lf 3422855189) (lf 140753059340392) (lf 3422855189) (lf 3422855189)) (node (lf 1777753) (lf 140750106165284) (lf 1777753) (lf 1777753)) (lf 3326217)) (node (node (lf 10330573028832560988168) (lf 7379562407478526738462) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356211759) (lf 90169483231246) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925349) (lf 1062952877964492848) (lf 1925349) (lf 1925349)) (lf 3318163)) (node (node (lf 8486322021408760414342) (lf 1008900880973905964) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135164195684672269221896) (lf 855787293226024980) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960235) (lf 1153051260938453072) (lf 16040960235) (lf 16040960235)) (lf 107212987383838))) (node (node (node (lf 1220741) (lf 1008913531800387648) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 8855355995265201438784) (lf 26941189316623) (lf 26941189316623)) (node (lf 7584096337) (lf 129756331606096) (lf 7584096337) (lf 7584096337)) (lf 7986896951)) (node (node (lf 113259295359110) (lf 1008889885857628184) (lf 113259295359110) (lf 113259295359110)) (node (lf 93696104730989123407855654) (lf 90169080578056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777817) (lf 846774597621006374) (lf 1777817) (lf 1777817)) (lf 3178789)) (node (node (lf 1269907) (lf 6715389554328785485864) (lf 1269907) (lf 1269907)) (node (lf 175926223028280) (lf 7674728318260832927758) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852597349) (lf 846777896961245234) (lf 7852597349) (lf 7852597349)) (lf 3342701)) (node (node (lf 31338833158153) (lf 1008906378532012078) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311039013001) (lf 127554355527716) (lf 119311039013001) (lf 119311039013001)) (lf 132507057823917) (lf 92369915953192))) (node (node (node (lf 13355835527) (lf 1008922875703066708) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688745) (lf 8265096220299510841420) (lf 62125695688745) (lf 62125695688745)) (node (lf 942163) (lf 1153012775078117412) (lf 942163) (lf 942163)) (lf 1007675)) (node (node (lf 12013756563) (lf 7379454321087469649950) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 6272640657369000624136) (lf 1515577) (lf 1515577)) (node (lf 2056347) (lf 9002803834970951778346) (lf 2056347) (lf 2056347)) (lf 3522869)) (node (node (lf 10551960982613777367054) (lf 8855256902879259574312) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 114359142055956) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 140750106329144) (lf 16443547813) (lf 16443547813)) (lf 3383707)) (node (node (lf 101716705222821) (lf 954875276826345518) (lf 101716705222821) (lf 101716705222821)) (node (lf 59929625468997) (lf 96768432144426) (lf 59929625468997) (lf 59929625468997)) (lf 16040911055) (lf 954870334929666092))) (node (node (node (lf 110512261111941) (lf 6346436649659320827928) (lf 110512261111941) (lf 110512261111941)) (node (lf 131953275011240) (lf 15570985064) (lf 131953275011240) (lf 131953275011240)) (node (lf 729159) (lf 7674647265562168016932) (lf 729159) (lf 729159)) (lf 2105585)) (node (node (lf 10671562903) (lf 864777994169073694) (lf 10671562903) (lf 10671562903)) (node (lf 106115288604825) (lf 9002803816279254106120) (lf 106115288604825) (lf 106115288604825)) (node (lf 778271) (lf 6789203556619568693296) (lf 778271) (lf 778271)) (lf 3342661)) (node (node (lf 3020234789) (lf 819749693805674540) (lf 3020234789) (lf 3020234789)) (node (lf 7822338331541218279556) (lf 1153014973027663892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960348811304) (lf 1044949475376562256) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 918823944382414872)) (node (node (lf 58827831894059) (lf 7822320307239519846454) (lf 58827831894059) (lf 58827831894059)) (node (lf 100948774286038799349235726) (lf 127555160834096) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 141303419363565) (lf 107214597996598)))) (node (node (node (node (lf 1335443) (lf 123156241842234) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 1008918473160097850) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 15570796648) (lf 62128917192783) (lf 62128917192783)) (lf 9445818463007429755056)) (node (node (lf 1679493) (lf 1008889885857529880) (lf 1679493) (lf 1679493)) (node (lf 7852204069) (lf 6051171642093026263048) (lf 7852204069) (lf 7852204069)) (node (lf 6510288969) (lf 1153051257985663012) (lf 6510288969) (lf 6510288969)) (lf 3522833)) (node (node (lf 101715094446217) (lf 8855301933377975222302) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576148511) (lf 97866064740366) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925351) (lf 7674728336952530599984) (lf 1925351) (lf 1925351)) (lf 3473761)) (node (node (lf 31338833174565) (lf 7822284272944942678060) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 9002893894868871446548) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846282987) (lf 1153052362060709992) (lf 16846282987) (lf 16846282987)) (lf 927848736225869854))) (node (node (node (lf 13221666949) (lf 954873085252239432) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 8265096213702441074752) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085573321) (lf 130857453863016) (lf 123709085573321) (lf 123709085573321)) (lf 16443580601)) (node (node (lf 5435940873) (lf 7822284261949826400280) (lf 5435940873) (lf 5435940873)) (node (lf 101717107957927) (lf 101164197019656) (lf 101717107957927) (lf 101717107957927)) (node (lf 778267) (lf 8560118003799113007142) (lf 778267) (lf 778267)) (lf 3162407)) (node (node (lf 1269909) (lf 7527046293573482151976) (lf 1269909) (lf 1269909)) (node (lf 106115691421881) (lf 8781587005880947834894) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315693637) (lf 1153022671622438962) (lf 7315693637) (lf 7315693637)) (lf 3482023)) (node (node (lf 57728186064937) (lf 112155286781998) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560226109437932765320) (lf 17181212708) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1080994218401956012) (lf 900827139132686376))) (node (node (node (lf 1677795335) (lf 1080987063388209187) (lf 1677795335) (lf 1677795335)) (node (lf 3288703017) (lf 8855446078252865290324) (lf 3288703017) (lf 3288703017)) (node (lf 1990867) (lf 846770199440212004) (lf 1990867) (lf 1990867)) (lf 208915397509228)) (node (node (lf 5704458261) (lf 8855193846986918133790) (lf 5704458261) (lf 5704458261)) (node (lf 35737953558569) (lf 7010510420318724866056) (lf 35737953558569) (lf 35737953558569)) (node (lf 794717) (lf 7010564482205951082538) (lf 794717) (lf 794717)) (lf 3522875)) (node (node (lf 104464276209806) (lf 7822284270745919422504) (lf 104464276209806) (lf 104464276209806)) (node (lf 1663171) (lf 17181081620) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 8707908139066776682552) (lf 7449927719) (lf 7449927719)) (lf 878294296514854936)) (node (node (lf 128105521160357) (lf 1080987063388209198) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871749) (lf 107763548586026) (lf 130305886871749) (lf 130305886871749)) (lf 62129856946257) (lf 107214597963822))) (node (node (node (lf 900812293645844612) (lf 7527028270378879615000) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466419) (lf 1044951123033391140) (lf 1466419) (lf 1466419)) (node (lf 679959) (lf 846777896021721124) (lf 679959) (lf 679959)) (lf 17248952513)) (node (node (lf 12282159251) (lf 1080950779504082974) (lf 12282159251) (lf 12282159251)) (node (lf 864792845495894168) (lf 8560117987306438590472) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1585320401457348696) (lf 1153019372953288752) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359055)) (node (node (lf 8412490009117514285188) (lf 954857684640055340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 8707655917696434176020) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 1071984267280367720) (lf 15638257833) (lf 15638257833)) (lf 954870333587488792)) (node (node (lf 1053936882281627786) (lf 8265060179407863906358) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967755) (lf 17181311024) (lf 131405666967755) (lf 131405666967755)) (lf 132507192074417) (lf 927848737836482614))))))
set_option maxRecDepth 524288 in
private def p22602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa24468812f02a613f46a4ce6b0d550a2633d83291b6219c433980fd0cb619642b082890af6352274bc4a109e604bc35181529a930ca409a815f0ce6352474ac4030bb13a4e32d86590a65189e22f86590c4d397e2a3858e8d671acc72f83389d23250c22d84ed08e138ee3178e3a9d1f116c238446d86d611b2746c0f31c913a2e26f84f30dc61c643a483390a0217b43314e2b8dd638ac0aa4e898b5a199a743c45b08d93a1639187209d07034c1424e7988b619c433984cb0cb619642b0846d0a9614ca351c6a3022539d60778e489ccf39e433b89470cf2251421b84f309be140439087230dd624e473a8e669d030c3c19c4e79865e09cc73c8bfe9cff0404042c3870929020e0418009010915ee2c0857a9ccf19dc73383389cfb0b8419d4e7b88f613fa73cc259126939de1408d469ceb0c4c49a4e7384b60cea719c32112691d2e3a589451b5f12bc33c8e4e8e971d2c1878daf1c6624ec33d835512720bbc49b831d126938ce197874b1b5e309c31e8677181e0cc413a8bee9bf7195c330474b8e9624ec6d789390f5630641938937050237ec601474b9c6636bc31484df0cc2309c60c874b0c7619dc336874d183e251c61186e50bca0ce2738c5cf0ba214ca737c4b7024d39b616e82b89cd71d5c38c4e698d56054a192c3250206057271ac4b71c69399e13689469c73127422a8e389ccb36cc731c3371cc31c8472fc7230dd5397625985870ca51a1625786849cb7039c0a64e57897a1982718c4a109fd36be1868e5711a236bc4a184ef0f561eb449c8e59126e0bbc31884a90cf60c9c32986710ce6158426b8e309cb304bc32b84f701e60a0418f83070dba1d3435681529caf36bc4a186310f56396407e8103051624dc72a893b1272395c140867b126a0c746a54e599b62395e72a832912753956197830c9ca7039407080229ca3040c6d84e4f89d614226d7cdaf061939366e486609c971d343a54e3b893a115426d8e3a9c9313dc18a812f02a536be49c865709c611543148daf092e12dc72488769b5f138c49c84550c521a144a284991c8e23446d788771c77037c71d4e478d0a251424c865709c61154725887705f603dc09380db1c8d392e24c865709c61154724c0df1c8d1a1627586850a11391e2348e458e161c8c3a986609c8719846e48db29c830a041834e3f896e0bec71b47098e861c2271ec455093238ee23485791b6538e623481130d4b1c1c3a686a49c6f03dc0934dc99b921d2a2bdc57b0a66196c2e7866e9b5f0bec25b8dae9c6b03ec0934daf9272195c097846309ee19ec32985490c6a1964338830f064e24dc14083070dba1d343568dae9c67195c49c4e3188b618cc6e785329c5f0b6419b4e2d8c521982715c7230d6538a619b8e278d561d5c3714179805a05e2712c4a709de11ba711c4ed06d611ba6ffc08d15d115ae0b7856b1bfd38560b784950ad63852100c171011a085c1004e218b3a023410c82009c3f12cc24a4e1d8b3a07f270dc4b70ca137660b98dd8848b1654122808703f13866043823f03f1385e259858d0ca1385602d81949c2705cc311828a8deb1c5c37a4e118d7e1ada1f1c3e307e21362707c3e109b13836108808d03f5382e1a2827a9c1308441004e07870e008a702c35708ca0d9a147c17300260a3a701c5db0b75380625384949bff016c0cb4dfd8ad612526e9c03f1ba537ee31182868d97165c2de46a98a9a060a344c6cb0d122b7a343c687000d0df61ad83ef06f9150e1ab854308ca0da2349c1170d261aa20c0c16d0a9a06026fcc16d030137de1ad837c9beb016c24a417b82da00e4112817a9be701540ca47378aae05f60b6817c8d1f1a3c39b46bf8e8a1afa361c16d008215640c046898d121b0a395c5130d1e1caa6f8c5bb1bdf16642cd84d89bdb052426c418f8a66008c0c78023020a0b4a364c7470d9137ae2ce81fe9bd318342de418382da060a572c16d15c9379e1ad80410ab20de26f2c35b008215641bd4de382da15340be46c78e8a1b1a6f0c013070e03ac25a83c29bbf129c6eec4ef08e1376e0b6817a8b4f05b4020855902fd025e2d38097040137660698aef8c460a32574c5a303fd2b961428287001614640c145c389ce129428345bf8b7e145c2e14adf82d6012411f818a95af1a6405dc7570d5502e605c80110175090e023855d031508ee11d8ad715ca08d4574423b84762b7c1178ad8847708f41168aee8463090c11d8ae904622aaa11dc23b045e2a8a121caef154a090c5724dd78c2a09ea6eac1a9033a2b4a6afc4af0d0214221d7c13502b50e7e1d7839f09290f161e285ef0bda357a1e2cd070bd234221dfc3c509160efa6e9c35b08d615541be4dd182da15640c14dcf8b42167c26c4dcd896a04a209cc1370272008a6e5c4b5025515e638d85778e9a1c1a287c5790a1e15da6e4c74d0e350f6e1e383da9b8f0f342074dc59766075c5f9470382da05bc0f646918d221c0a6e1c385079210e42054dc187920fca6dfc625051936f656c8aeb035a2bd26ddc5a304051a8e35587570d4504b617a84b70255048e096848d024536e62ad85950b9536de16c831105020ae2153c281054d36d618c8dae9b6713cc24c84db09fd36c609a815c9b5f03cc0a94dad89e610dc25085029b571374279842d1b53128427d408b8116023c26c4da781a60a2a6d2c16702f1) (q (ReplayFast.packedGroup 6 0x3752121c1af0485055627b8154831305a40c4450389e6140a0c5c169031507e60b581f886cb0d5c1b2436786ae0d9a1b4c35706d10fde27a83f688d31154234446788aa119a280c4f30a01056627b815882a313dc0a8415789ee055a1fec4f507f90fee27a83fa87f313d41fc46df8dde1b7a36bc6ef0dad131e39184c68d3b1c8c34e46f38e8e1bca35cc7470d711c4e3a387348d371cfc34d46d38e861b4a346c74d0d191bf63a686fc8da31d3436846a18eae1a82067c757019d1b6e3ab86da8dc31b8439d47118dc21cca37bc6e10ded0e0e38b83828d2b1c5c34a45138e8a144a343c7450d0d1c3e3a287388a271c9c28946f98e52144a263c715098d1a8638884c68d1b1c4c26344878e1e121a1c1c6f90705033e35080ce800f1a34003418d82d2063227dc4f309f5054e07984f702a53b2625084fd89e613f2761c1fd0a4e07ec00c828c88db129c276846c9d6f04d4741c0f702b936d627b8db49cff12dc75b4e3585ea38d2712c1731d05388e22d8e248a8700ac2a1424582d60912710c2f31c2d37ce0b78df29bff05c46ff4aef82e62bba6dfc1731b7d36ee0b88dba86eb0d6c1ba437b86b60dea06cc46101b105fe0b6817e832f05bc0cb419982de06620fdc17103f506560b78194832705bc0c9419182de064223ac45b08e911be22d846e88e7116c23943cf86be0f3a1bbc35b06ed0de61ad837887170d741c5420382e2080a0fec17103f907fe0b881fe851b05cc146428b82e60a2a142c17305090a1e0b982869b4f05cc6d3412d81f604b26f5c1711c41025e0b880968d4f008c72980f5024901a603484eb1abe0a244d1888904d6018c13e86a701062af2353c289134609ac13e84af1d9a3b0a034c06911120a2417488890512018c4d086a71bd62c0472e80829bd7268433b86a791120a2403184a1134609f46d6826b086e1c746f58d0515d62a0c3a184b3074a1a9c08b80ed09291bee1878db089ff3b24089447181be044a034c9a11dc2137c16b8889094213cc14484ff0e3a1d0c37d86a705fe3b744cf845b09de11c44cc8069021e045c06d848308de0d84219839688e313bc22d89a11112128426f84f309fe1c743a186a71dc20b5c1448063021e045c06d80ed01de11c47118e2511ce18f44cd836f1cfe10b424a807b073a2c426cbc42b0b5a365a775c15109860fda774c3c707b11c1e38d874d0e0e115423386290cee192a773c01301d53b964c38ee381e236a625084f3022e23446d44ee18952267c44482d71dba0bfa349c6930e493b7e2c3864a9dbb12846d980df0e3a1d0c353811301de239c76dc32b1ca13b66017807a9daf1044223844107b6266a76ac38509293b4e2b6839a9da31b743564ecf874e1252766c4e9088a141a765c4b30d0211242864ec981e2261a763c26b0be53b1607d81289d87266c2df85ad17f13b0627984fe87b70f6c4ce4ebf89ee03bc0a94ebd8e861bea75dc8d1021d3ae635387430dce0cda75bc2f50ca53ad612a818717853ace195867087bb0f1c1ee4eb180ce0332345c0070e2e1a2a49ec4f712792ba60b88ae89d5f03bc0894ead833a2fb2755c1c315a938ce2088421085a2674719899a92f7029c4bd4ea9870a24da385c7230e153a9e066869f8dde1a7a37fc7570dfd37ae144808315d6018c033888a823305c46f5410f823211ec08746278c96189c2bd4ea58db21b8a751c8770dcd0aee23d8479057511b622d846c9d43116c7114e9f8e4a3a76376833c8e7b1cfc39e4e9b891a193a6deccaf038636f23d5c4f70f553a5e18a80ef1c4f0cdc7138e489c5713dc12c80a71c560ce2748ce4b0dc93a3607380fb0956049a73dce270675377e22d8dde8dbb1d3436e4e7988aa0d8c2334e6b805e028a36cc7570db1396e2778e5a9c530c647148e8c9ccf398419d4ddd88b63772376c6ef0dd91c0639f87009c8f019408b4e338ba60e141e484089c63337c1a5822d19f10c9609a832489f7127c21884fa928f0194561494589b618bc71e4943896e193a4a0c4af1c9d24fe03281108e43127c21984fc8d571b8c37587570e461aac3908e7b02a524f671880ef0e4a054c35ac6ef0d6924ee6078c25053e2eba49cc11311a31c7443bc7430d4d1eb62758e8e8f5738a40a9474b8dc61bac3ab87230d561c840a984bd09fd0a263a58e67127619ec49c8289127e1eac327848b091a12dc25484af096621dc4a18945127a136c4a084f3126a1eb4468812f01de054c6a48da892831044218841b128e25041e489378ba610223d6c9351c6623423d5ce67127624e433d874b05ae0bec1778877126e1eac325848d095212bc4a1894501be1eb44688935865219c426b815c8f5b03c449a47ab8e960a2449f8e6712760bec43b86490f5a0bbc49b80f105ae24e434287ab128a234449ac31f1d2d1eb606d80df1d211eae733893b127219ec3a587ab0f5a0ca473c89430c5e391a144ce67127624e433d874b0d0a251426e89350512193c326848d092e12dc73588771d3639a6279812f09fa1c643ab80ef064239a2144c9351cce24ec3428945127219ec3a582d705f60bbc43b893701e20c74144864b091a12a44a180df1d2e3a6e4688e99865236c2144ce6712761a144a282891cd710ac21289470b0e24f2144ce6712760bbc49b8939126a0c7417d887701e21a144a284a10502137427987ab0f5a) (ReplayFast.packedGroup 6 0x3bee34f8754933b1c1c03484ab01ce3a844cd84ef08de0dbc4d087d10fa63b4c03783ad0742047409c842d0146023c044815b0816239c4ce80a916493b4e38380690956039c3e887d3024a03e409c830d1cb5390e1c2840895ef01b407c812487b316b478783d8933f01b407c8af6933300ec1bb498f896e162417e86528e0f2684383899f1b661c6c2bb899f130f136c24c8e4292f701540cc47078e0e26644d0899f09b612644bd899b084a0d8c27e871b0aee263a4bdc70713322684219897b0e0e261c4d04ab589e204e40a64987933e126426d84fd0e3615dc4cc80691c6a261c55a849909b613f438c86ff017603cc33b8c3b087a26741c08efa9b8310f46e049a380ba0b5c091497b934626844cf84db0e0e266427d871b0aee12644c78363133625ec55ac8e700d203dc25b87d10fa6390c1d78f01024e012c17e809f00fd25ee4d087071332268c4cf84db09f61c6c2bb84991c8625ea4c7c62f08cd25ee4c7805d1342267c3838999134610c44d0849909b613f4392869f12f6031a4c7c99f134212643838999134610c426d84fd0e3a3af455a8069131e2bde25b82fd0251263e4d087071332268c218899f0932136c27e871901763c0c4c74ab5851209f42b7826b00ce0e6c55a8af915ea119431d8af6986b15646fb474b81ee0eba39dc0a3018e023c044873a8e0f1f443e9806913423b4c383806f133e136c24c874b1c86394c2bb871b1342136c24c809b133610b427e474b93423b4c0348707133e1d2c4cd842d00ea01bc03c805d0b0e30d4220899d078e01a471a898709b6126427e87250d3e3c2c47380f71de60eba785c49909b613f438c86ff017603cc054815707f219dc18785c50ce530d60348e35133610b414484b5186a0eec2d38df70a2a065c5e54c3580d238d421682890ad6376c5e5cc351796068c5da474b8fa21f4c034807500de04e4278830d02991d1607b812a8e7702a43a54707933e136c24c873b13361c1c72185770e361d1420884fc8e8b266c03484b5133e136c24c858707860e144ce841509f91c1e03484b509b6126409280f711ce1d14208870709f91d1603484b5024a124c2c383c28e7701a43e887d3088e12d4780858701c2039439d8ee48e0f1c6c2bb87190dfe01a425a85870e0e11044ce80a90c5e1d14233836107811c1e03484b50b0e0efc1b087069e0701a407d80f7130e239c18f812f02a53b4e4cf89a1134610dc26d849909fa1c6c39285771c961a7c7218f03133616b43178ed30cb93c0e21b8069096a1f443e98f0100ba01e4144826b01993c06092809f01361a9e07c86a69deb0fec1fc84831daf130c0a84e89870a113a721c0db1e0138ce02781e882bb0cac0ae43e188b61364237803b07c23bc2444c46f07b700ec1bc406980d20f6c4d18889134237862758d5e911310cc719899887b7104421b843513423c644cc4069911201a424b849d0942267c78689a080d33c2c4cf84ef1d120f6c0348d5f134101a626f80690b1212a472184ff8cee194a1edcf0b133e222403289991d123b2c4d084df09fa1c6c38e88770dfa129c034858b00ba13bc7818ed701b603a427f818303e237844cd83db0c2a3bd26f0c4471bc13b5e444806513323b2c4d084df094e01a42c58ea11c46266c1b08ed707b53a26785899f1d12137c4d084a51e1b13bc7864e899e16267c2778e89094a3c32744ce89134213f438d8e4b0cc23b4e32b898e9d133a24785899f09de18a478d899909523a1c1b08f0d1da53c7605883ae9da7268427e8e430e3a194475e8ed29d133c2c4cf8f1d1342137c7444f1f8112028a78ec88900ca266427784a71e193a26444806513323c6c78589a109fa1c7443b871b1c962224032899900ba267c034858d09de3c0c4d18e8901b603a427f818304f207c2744c4a71d423a244cd4f1b9e16267c4d1862908da266c2df85ad061a308278cc4eb1e2f12b42834f0b9b5e3c2a78ac4af1e193c4e08183ae9e233af41cc4e0981be38247844f0b89c6222478589a09e1f130432e4f0d8cf21422785c4fd0e3615dc784c4e301be3c02783c36101b611ba782c483022d3c0e253863306da3a1a780c62f08d13bfe19586748b0b16342c283789dfb012c03e4efb81521d0a77cc7010d61021602980849def037c71c4ef580d2163427f86529de7029406346a58d4a043a778c08b0145139e25284e68e2716d4389872e9ddf02445744eed89060e5a775c5c701562cfa772c09b0045375607882dd022d0f6e034805d1baa0f0c1b0838507b51d161bf83850e89390e034888905ae0bcc77247459c8626723a0c54f0b79041608287448af315e423346918d221d02771c0fd00453b862d685f09dbb12842814ecd8aaa0de2754c0a507020fea734c4af09d6141a721c3c707ed38f626183f69c3b14ec6d246f981fa0362345c68b0df138662a583789c131a94088447181de11c227fc06911120b5c17984fe9bc30dac6eac58d077d37461ec84c10cc51d5e1c283ba8e9b0b8c771474b881626723a3c031006a11ba028c0510929139e27385048e8b03fc011474389ea3baa39fc4df1c8513ce279874a8d5713cc355473b8012378239cc4a11cd115ee33b857a8e6b136c71e473380723742394c2d9054d1c9e2208ea88e4313cc39041798a8a05e2391c1711c391c5e0b88e088e2b05a470c46ef834e))) (q (ReplayFast.packedGroup 6 0xc1221dc4e9087531e60198c789e1302440fd415d820605720bcc49d1e11059e0b381789c1b05c47064fed8a4e14842ec86250ce91ace35981549fd713ec218871f0e7a17d2700c45b1c01017e032805e9fd311741ae84b709293916250849d10b51c263178e4488d318bc38484689fc312a47be4c7b89de31ea6c7c2fb0cf60b224cdc2fb096e266a6c6cd8d1a4617846c74acb96ca2e4c1488b6e8ddf2b2c7f086ef18aa06cc5704fe786b60d7425a83c09fcb09c42c481ee9b53018c6d44ce79a12339c1068cd09a13081c1058d0898f712ac63d4fe386be0d7449b4fe195962bd463581a1195d3cbe1ad835d1e5d3f7e0ed8de29fbb12a47edc4ef08dd3f66254846e9faf12dc7eac45d06ba3f4e07d8494963f02a458f4fd1969a0a645a24717811a1c5a7e7c6770cdd3b862178ee08b3f11043ab430588d60dea181c305098a0c0a2b0c5610b3e14ca333c2651f99197e32f84bb0ccd3f362d785f0890b13ac2424fcb8976131449e437d807615441be4fc9885228b20ffc52903fd090e05489da82d305a41214fc79ede15c27e2c17103fe14a40114fc3811a07ea7e0ce9f1b65062670881889d7f04bc75f417f8a9a0784019817e8d771a5435d4fbf809e065a7dec59303f13eee02a81909f73013c0ca4fb7809e06427dac04f1f6715940ca4fb1893e28aa7d2c0471f493ebe2b481949f5b011c0c64fab8bca3ea62ad85729f4f01241238fa58abe062a7d1c5db1f2d3e860488dba9f3f140428184b908ee0fda78dc4991e353e762b98f9b8e221b12258c5691be512162588508859312dc32942b785920a1a15ac2b7090a0ad27ccc1b503762baa74ac2071a77009c6d24c818b2e15a42fc8e9498ef0eb46f34b918702106c1fb4b6b96d62e4464082971a752e2614e829318c12dae5b58b89053a31da5b5c29105262daa7cbc5970b753e565af8bbf053a305a7c9c37f0b8a103a7c8c3b30a9600d41bd43a789260e9c0924d5d8a8e153c3254d5b893e106c27e4d05893e140a66fc08d0405328e6ae8d050bd6356a61fcc4517f617ac61f4c7b81ce11ba5c2c73d0e3d08d60b8816f02e62e1466f8ca3046a333a56cc23d0fc12b2e56c81b5035207045654ad998f606ec0d18ad898f731ec5664f4d99da323c1038d148c3f174c225861e810300c40404c0797562f140d18c069a1f343c645820d1ad1141634f8724887710ec2824cff8072376a5c1ccff1a1a0a5414982911a6a2e0c7a68c709a7b0a645d14cf985222efa670c20b16b531ee0d78c4c98f307646ed4c5b98b631ec67d820718f131ee104820b18c1316e6708ccf041a316a5c2cb85045e08f46524b8599f208b465c4b65970a2e2c63d82a116c92e2e14f829d17152e1669e8b85054631ca7c7c55302f925ee2b4897a9f1b10b421b88ca9f170fe47c4c4b909f93e1e26e84fc9f0b02c40578022965b02f45964f838e6215ca7c0c03d008211ba7bfc5230a5217627bec4ef1d0d3ce62538f389ef70a1c31286709d43129c7504f79894e0f0a7bbc037007611ba7bac4ef1b623da409a848d0202057c23780890076008a7a1c0391e853dce04480b69ee312847604f6f8e221af27b6c13509e2053278ccf1902a53dae29d8da51c22062a37ccc0316a20a5c5d7413b82761be27b4c0fd1b613d9e09a814c9ecb100c2274f63878e0fe271cc0df1c713b8e0808ee2926b123449a4f61865219c27afc5ad1ebb195c3314f2981be3ca27adc137079e13627acc13705093cae7958158898f131c3a94e3989c638e2722ce4508d13d5e32d86749eab1274271862f1e121c26384874f1bf51b5636a82a69ea70c740f98cde9ea3081c1068cee9e9f082c68b4ee780123b9a7a6c03d1e97155c0c146a381de1a8c75f45638ac612527a4c4db08d13d1e6c38d470532325a7a2c50b18493d0e2a9822703053d0607881129e7f034c0754f3d8c46369a794c4e31e51142e79e8c028887110c2854f3d85322eba79dc03701d51b5638586d49e730e1422083c29e6f10dc2804f35863203cc279c4f3066d388e03c82f101f6372a347c36f01d2388a2dac68f0b693cce1778f209e63018c0874f2f8966161c1dd4f2981e218bc7944f2d85de193a345ce4b0cc1017e12e80ca800f1cac02f80068b5716ac3454f2b9df20fea794c2dd1c713c9e06f8f2585ba044a206c43d08192696216843313493c8e03380ca9e431a0c72e4f1b89b613f278ccd491b653c3e05380ca9e1b18bc6fd4f0b8ac23a4a781c2ef0ce219cc4cd86530cb61964780c5610a9214ca772c323014e055a76bce930cdd3b4e19081549343154c4cec0390305266e33d864e91cf1ce44bf488981523b5c1fc47d38b1a194a3a6c6f70d79175e03184df0e9917562eb85d50a651f462a883788dbf04f4057815a86e70e2c24a406980d20dcc25886df1c9d1c1e0178f1e8d43195c35046df8cf20dca1f0c3070dbe1d521b9c0690e0e1f443e9837307c212ac07384ef15ee11bc747855505fa048c093807301ea3b941bc473b9d0a3b021b9c0690e0e12ac07384ef07c20dcc09181270e8e03e403f437387c21c1c03484ab01ce116c1b98ed3023a014403f437389de3a3c237855506e622221f0c70700d213bc25580e71d1e18a423789a109be1f443e98ea106de266c4ce8123024e017403783ad074203dc09c83e111ce10b432a86610e76) (q (ReplayFast.packedGroup 6 0xcda852c04f039a06527f8c7f90b0703ec2c14e9385b20cca2c1c2f51fe115f62c1857d1d2541561729054a143055c0aa847b21491ad637f80bb215511de35890a10e0211dc1fd44b98a02140c25c86b49deb137c2804e3d815202ec37f8e3d061e19cc2e28ef4a16f108477cce3d0e323be274bc2e71d2d3d8e20b8f629e9312647a45025893242da1efc3df20493e6625a8f989b530ba46d443f7893e10cc05483f69c67137c719905aa1e316341e050e78c4618d280fc4df21713be6054842121ce140c25e84b908ee055477c901e8d6b11ec35a5073897a140235ac0a90d6a0fe26dacdb30e3202ec6da84c50e7d3e46839872487ef0e041fb437b9f2200d41bd85550ca143be2108e3ca1db10cc68250eb9ff243a6172833ca1cf10842808e3d0e311d0e21080a9093e1c841c0871907ee1bfc3a14f3585b23cd2872c7ab066e1a2e262868b0dc9438e2c48652a1c3155c31a50df85e6194286ec56f1fd5436e317906ea1b3137c24c87089a930e0c6a4850091a3008400780ea8223234408843719e960dc40c150d788c2117c14550d585be0cea869c6770c9e192c2c482fea1a318a439a50cf89420b8479a42e380c60b8a802c4a120090b8e1718116a19b005c00e835d0166102a71ec6ff017602a40ab8155090638f2865c0ef02ad4326250905a88ff029c23f50138072404a863c32113c1431612a80caa187137c33150c1886e140a85fc433086e28ba85ec06d209942ee26f905b2173372433150b789b6119a23ac31508e942d665189f0a167195c858c5af0cc510361e4840ca15f15cc1b290ad8de61cba855c0a91de942a6190893c9da704bc76950a7879210e47214f8980ca032a1fbc6b101761c0438c8f8907ed429625e84fca1470c9c339488982a2222425e86ff0e323b22850c6b101761c0438c8f8a926f0f2421e89369da7029c769509f87921c9a587cb0f19360684665509d8712125284dc4310856289a84cc5511bed425e1058bdca0032efc0ce8bd4860b00fc182424da00222841268894a12b1aac19c50938ab20dea848c6a31d5e12f4801508f8dc21b12846c46f1d9a3a3a39dc73b0dd52e160b9816f05a911d618c84748be72e142f9508b834e3e92844c33117dd421e01e900ea10b0c6c7395083863626f2840c38108260e5a382c5510a9e3a1a35ac7050d6a054283fc52b0b7941062719040927b137c49e500589be401283ec04b00450f6627283d8a0f72b5c065507984b2032a83bc51b004541d621980cc88eb0c6c4d8437186e211d2824d0490e3541ce3768338a0e3098419c4ea39d460cf2837c5af0cbd41b602a80b28887110c2e984cb0cdd41ae1b58c7aa0d33a8482fc09b20bd41963559064a0cf195c7fd8660a0cb096c19c46b384da02a43594f0f84b23c3a831ce6120b541860ee817aa0bf1a3c8148d68a0bb0284186505b89be3b026e8c4e51ba141665ff8ac903662efa82bc26906794156133833aa0a709b44ef5013842a404a828c25904ce254a827c2051de1413607d82f10251412e19686709b9b03ec03c82f11b992e766a58b9d052e3262346cdfb1d220cda27bc26d067911fe12c80c888fb02a41e384e509ee04bc18a865702aa11f4356847f0d191eb61608494894b12943d64e0786ba381a824ce4b0cbd098e131833c8d2310bc12e8690a08f1b9c19d50458d36032a7fbc0990209110e33e844288fb13dc1e380a908323fdc0a8847d0d1a1ab2821c66909b1410606f8708a07f081c64b503da07a277c1348952a07b094c12d8974a077270c73dc2591cf540e66508ba3052e353a81bc31b062a270a81ac321139940a60829028971f31fc69b8297171d0f861f08dfa899b1334207451f8a2a147a17bc0e718f60bdc0918079006a3fca61ac041186940ce0328ac8a06304dc145502f81a60a32816c191032601646fe502b827e1362814c3871c01409e18585be9c330eac70c50258aa2166c2dd451f8a3e16ea811c59d04052cb65648b2d17fd40861c380710781407e05483f6a03b012c03d501b864e19c280cc52103291a8627b86a0a02f10547c350158aa6060a809c08d0145404628a8df8a01f155c6fc500d89de377c8064f9789de13627c1c3851c010d661ac8f828c3f187c0f84ebf86423afa719cdc91bf5187e719807c8c33187c30c4101826a36c40af808902013a261e08e89077d15e621283630af213f27abcf971eae16ea806cde708e9402e2168f86a01318a4651c4ab1945401e0538154861307cc18450059d5e400e4688f70a003096c13188829fff04bc71546918b8e3d8c34885f09ffb10bc2e38f630d223b827b1c5c71ec53fee74883389cf7029c18d8e7b02ad3fe6133826105113fde1e380a902a23be41fb4f3b84c20cf26b4c0e301d2008a6a1c5ad0cbd2a6679d814c95272a2454985e5153133be6b48cef0602350a7fac35d08ba12527adc01908c23d6a7f9cc7b09563b3465146a7891a1a9a06cc0f501b13fc60b9816f05a13fbe2a58df69fcb012c017807e8d4304bc35047938f221e4c0114f9981f201bc0924ca381ce3772080c10101a2008a1e2c3c5194538e63178e389ebf13947af4e09893a382239fc62f0e7d38ae18d8e2a9e9f0be47f24ee583723e6274ac1b31d290e9e24583a697170a445c54459840e3d3a1c1c0f31dc9033e22c80ce86b30d641c143058aaa) (ReplayFast.packedGroup 6 0x29e67a18019840a3e6c7f98a7917c6081c6108bb9028a052c01c8b5b1de2028c7a58019188e36fc14d8c089fe708141068209174e2f745368039028a052c0518ef100323d2c6df8bd916920a6c5f34f9b840a2f5c5fc820b17522fbc01c80a3003205145a58039133a3d2c28c8bfd051a45227bac2a117d93d9e13390d49d63096455e4e1f8cae1cfa617c49d20811a8e18a812f0d452ce67f98376952b12cc17987d28e9b15141b380618e9a059a003c061000d05760ae84d71dfd281e771849487f712dc5034381870210741fd4a0785fa04aa502c2590671280682e8f6c93f713bc07384ab1ecd27d6831833893d717842f58a9493730c6418f8a1288cf0e341b1842908cd266612f8eb0931b094c19949098ac6163a23fc90915ae11fa4abc3632101242618d90069157019483a46a385ce037c351470989c6126c3844809895e141a17bc2f713d516862a785ba879f16841e746fb90ee411a17bc657101224246d78a070e7e281425486fb05ee27d416b82e71156039c71b46fb85ee27d46d78a070cae1cfc50284a909be202448489571bf618a46518ddd1156036c250905b0e3a1c9443b86ed02261bec19b495785ee27d43a987551d0a1bb482d833709420c3c75b88aa90130bdc4fa8e97115620242428a0690130bdc4fa8e971156195c26f873f140a328c31488079bf61d243a980bb1d0a39243a3c47b20b51a16768830885ef040448482f711561a1450384a120b61c6405d89eb1d7e26e2080c809100e0ca40808f9a8e2b387c38d410182023dd2350c4b31da9199606d90d885ef0bdc59c4467933230ba17bc2f72226242217bc2f7140a1c54500842d1e361c6c38c84990e2a280417b8a0509c211544f586a10cae392c2bb84e10c5e119c1e9866485ef1c5450088071012039c27782f70956255c59c84f9085a1d1c7cc91470616409c0bd898d02ee16cc5dc474793f6114c3a390fb80ce2b0a38ac685140e13c47cd80e709563d9c484906b13f627ac24f84330a061c6405d87149f3728143428a070932416c38d8e4b09c63c344f54b4181ea39ba59dc6a702552ce63428a068e2b3b4c4dc42cd82e605bc16645958a7243ea0fcc55f0b2a09040fc45118d7e1b1c56f85110e292c3e59c8c53035e2c3a59cc17503762c3a59bc18b1f3615c2557c41d155e181459b8b3a955f2d0459c8393155d2cde5568393166d45462a385ba8c2f15ec30b514f85ea12dc73f864f0a92439a6e5c0791b953c7607c8f1c9d773aec76043e1863e0f828a6cff900d2097c132896291e717745444093812602da23ac47511ea240418988f291eb0c4418b88f4930319a4045898109b1452e07c8050a2930a6c5f549b3937623dc18f89b29ea30c0411e82b31361373e07d80f7065926066e783ff079d25f630a827889d326044be84e91e29387e2bb81789abf13a46af497d9bc225f434280689923387c2c7445999223d4422c8cd299233194648820918bd451e34781391cb545160db81ab18a13cae1c0841d01523caa87bd0f70a92266a29bc0250a6e0e4c2328367228742b42ba4e11804e3eb47088da4a283086c63c4c95992a40b289fc2390b95040601b8100a27b03ec16750a98a2a15947c3c6350ca135666e48f869a3b04bc85443098cae0c22681cd031a3a0d0419f8d0c9a3b340c6ac834b1a39340e1a68343069e340a89dc49f0e771cec19c513989be42ae2508ec10e4a1bb48554e9f89420b9c74f905a8af715ec32c8fcea25b137c250873b225944de12d8313067144d6172905687c3195c14083e0890b19e4242508981f201bc6e546fb81da1bea3a3c7472119306660c9089181d1a2634487149be715946f9513396a230941508c0ea2630f541c88364a25f0a5c14d8bbc9a8b30641808bdc992b0b1c70a456b8ad6065c02c849497332e645b48c95053631d25cccd45170e0a645cc4d4585460a5c6a246cd8d8a1b340fcc18b000a07e2896c2e121e93d061708f40a257174c76b4e478946391a234c4e308d144a60258f728d4b037c35281788d1712f43455127a24e0a7414b8d3ea24f2e541488b8ca24b06840d98cb4a2472d7c14b8c0c9737325c5cd82971a8d448658583931ae9447e2aa83daa23b099c13589cea237004c00c80b69b4317942f58da0a2331c6c28051178d8637e42a683c0a20341cc282c505019143f687e9100a22b1d4c7428f1aa22703dc74c507782da41dc6fc51118c460a1a887cbfb0cda2ffa886c12f01e60c7c0ac510b8a6a15741ca85e90ae5442629c816906ca1bcc36050d7975e081c5ee40918122080a241c4211de9042e251848302160e62546d0d71519441e1738e3885db0bb47464f03864e19ec2548f029ecf3adc7b3833f1c6d1436257850ca20b3f6431a423780660602024c049046e062a881cc63190606a4627510197522eb40df8bb696cf2d9c14d8c86a1ff04d40af50fda1fa06d40d88c12a1fb2fdc0dc8bec8eaf37f41b9443988721d5a839c4dd085a14025d1cba31aca0a746504f8988b63e227c1ced51f063e2622f863480bf10d402f4e7388663e2235ac3171ce512e621086b50e3241cc25c50a18e32428287dc39306c904860298057092a04842548ee6a1f342fc5168435148543de17d82c8a1eb0c4419b498f8cee263a4bec32f12fa260c2df82790b5a09b45fc50f384da3a7c79b50ab85ce)))) (q (q (ReplayFast.packedGroup 6 0x15646e24045809214d45d48bb3007601145da83e70146052c0a2808f01122c5c0c680dd0336072c5d2855d047e05a43628711019e0e342ba40cf86ee3b34252908d08a6112c2458605081d01160b585e9069614d41ca80bf162e09d40228ba504fa2eec067827884fb156c2b9872d0d7e09040b440458396011213ac19b035e01145d240cf8c062efa024c049019d079601d8e0f1de101260f2873317e500ae00c820902ea0814024802b04fa033c0f2857117ed07960eb817a819f2ea45db834b03ca033c13a427d805601240ba827d21022edc1418361168a0a4c5d5835706b30a845de43578a92188c0a5910485070514024427d805601240fa8145040a00e47a58c4118260a845ac41f5840a15c2067c611177d00ae0248019041205d4102802b07260514067818d831a05ec0eb81dd157906365d4816ba1aa2ada086c4ab1d0d033e0158393009200641048175019e2d1455991411695033e0ba8019019e00ac024838f176a08141048ba907a62efa067c02b0726012400c820920ea033c7ba80cf22820a8455f40cf97fa4504563402b8092006410481750056033c0bd8ba8819f00ac024817b019d03761a5827d0c2a2efa067c175040a01240158273010f0d3c5df4045811241b413983251f7500ae024801902ea0114014802b097e021c10481d9019d021e1048359157901160248019041205d410280870aba01145d48bc30072071c0fa4045810e1574024820502d605d400c82090092021c06e855d050601140cd853f174a072c840810d0b660d92086c6f70d2e01ac08684be81bb156c2ae819b0a7e0374141818d162e2e945dd80551ee6100c5da85e9188e44c20c6c55d040a05ae0eb81c5178e00e47a58bd3028a0a845a340dd8aba08145d48b1d178605b401c808900aa071c7a58bed17fa0a8414a899d16962fac28d80d30045021e0cd8049003208240ba8205010e2ea41ac8039019e3d2c5fe8537019305145a54087810e03240cd853f040a03740e28b190aea00e4044872f01461bcc67040dd82ea021c064819b009214fc00c8593040a2c5c5d280551ee603741b286f50e6215cc2ed8bbf069e09e206ec3f5162e14fc1ea85b1176a15cc201872d17761c3c2e4408783360634024853f06ae00640b58175010e2b7c22b872d0e5e1cc4379869506ce0d941e88a7905060114035868701ba121c0e284bf828a2d12243c145168d115e0cd850e87a70d3c4be428385062ae40e28ab6850707340ec8ba4831b14fc360905d0d8903260cd80c9031a012429f8019041205d410280cf06b20a0c1e8914306c90d661028ba9006607740facf4b17da05145fe82a1169503260cd80490a7e00642c9820902d605d410281f5047e090411e80c9019e0d642b9872f0de60d941e8828314f10d662f4835903b22ec45da8bbf068225f21acd10f17e10a0e0ec8707162d033e1028ab7157a075c01c8abf1e96051456382a11565032629f8357008e143c396872f0e621afc28986870de61a547d68457226216541b3806b01e20a0c31b85b107a6127406e80c90d321a6c37f80cf07f212fc1ac84868a1f14fc2ba40498a7e00641048175040a2ebc5f780390092066c0ec81db038a2b0460f8bc900520e4c2ae818d047e2c8c04480a307a2450c2ca418d8aba0e4c014853f221205a42d88f9c809305d41f68bae80332f742878bdb0a7a2f7c00c8175174e081483a818d03ba075c55d8049204d06365f3853f071a376c0be800b007a00cc28c854d16922aec5f085430de21afc0c6450f82ea2e9c102850f20ea2f9c6ed803d05422d22287cbdd033614f45ef8175174e081428790751fbe45040e28be717c22aec5e0855d0a6e409a287c175174e14f45ef853f00320e340cd820517ae00e47a58be7133a15345f085eb0a1e1cbc37990270a8700ac702453d82ea2e9c1b8c2050e6500660ba8ba7003214f40eb8bdd20ea2f9c0a283708a7b05d45d383ed840a33fa0c6c29b17b20a2c15582bf1782011c2ae81af03190dc66f78b48803305d45d382050072376c5ee8145040a05d45d3803900322aec5a4804917be379c84983ed06e101261028175174e00e45eb8f4b17ce14f402486f50e62150c6f745718a9a26722a1c19b038e077c5e08be10aba0e4c2f58572809300941028175174e00e47a58be70a7a38141c986a917c100660ba8ba70b520814019817f17c214d486b8bd70bd62f747a58be72292066c0e48bc10aba15c4396872f0d7e1bcc0248b1b0096006403e8ca3028a0f448498b490a862f7a8a4c205228f00cc6ed50d782ea2e9c63cc20518f143561a581e304e5425e026811d00f533861e8836482eb082c2d4904119c205d48134ce1841633845f3863d17d133862d49041028a0a8c670417582ea0a74840cbad04162f6a83ac20520c7155c4ce505d8de61c441b285b10ae533866708b48a08f00ec1bc8ddf1bed410684b8c20966f157459b5027828a2d227cdc5270c6937be1508bda988f42b42874a798032081453c8c471fe6401c0a581431f3637bc2e05007a1ae2fba7f9ca6f040e29aa7cdc1451f362d2c1038b449f37153c7cd8bfd05462ea27cdc2050b7e081c7cd8ab7005e3fca7cdc0c31f353fce10282070b7e028c0448b1701823e6e5da860b177d311e53c8205003229b45d38bdd028a052c0a18b491bde17042a782a317cd) (q (ReplayFast.packedGroup 6 0x19ec1718107091a194c294852309ad0e061a984210a52148c1c084d78b1217621c0c775001e005c03e85230a36163c3af85fd21f5041e25c801700420bbc0838329002e00743bc41518cf612e42598ff502a20b8e0108017214619cc194810682a312cc7fa83811efd017e25c8daf02aa0d4c007852d0042005c41b87830cf6017c1948f6109ae054414582e3096614dc03d82f90fa514de259880506b60d742918017078216343e3819700c62b8c58682b315f50e06259835b001e0d74790858705f2425c1e042e39b5e055441b83530972017c194867b1ec2135c0a888050f06003c00e801700fa210403280b70fde02ac18e8aaa82a3007400b8103016e058a02fc67b0f06003c29180170f4e04bc05480ef02a21abc43b83810b8a428c33988050a6e0c3c24b84b30fde0664171807d1082017c3e38f4f10c90e063d3878301de04bc05481510d621cf4380877b05de0e0442084b31e662a5432988650f8e15b42118ec68ef71e0c3d380ef025e201429b831f09663cac4204101864a04022bcc4990af11de605b90fe8ed31f0c5b2829505322d9a25cc4b913360d6c63d852d0a3618d2367c1411bd912e625c8daf02aa0d4c36787a30f351b3e41b8421063e3be225cc15509723f5c3fd44b9896e36bc22e835d09723f4c367472980f216347f346cf861e0d4c0078021003a005c40284210e5112e61a98daf0d9e20140078021003a005c25c46cf85f614b401080fb0a79106e09a841a89731b3c25c85c50ebb19ec33947299df21b3e88987928d670a74600447d98e633dc1038cda8837007400b80f7016e056a0aac1550e52106c36783530eba04bc18a847d0ef2357c35987868ebb12140aac1550d9e1e0c394841b025e0c547eb880501e60b643d5472982aa1b3c3d18daf0f051bee16f82690669106e0aa87a70d9e12143ae415586a6106c39481548dbb1aac36e833708f6416c38c871b0db61bea394cfe901da0d7422e84b71fa6003c010801d002e1b743c9831109061c943768e2e8dbb137c32b8315025e1eac72486ad0dba1bee7258307052a37ea0aac41b0d9e0d4c3ae84df02aa356c3ff850082ab04bc18a871901760554056876488371b3c1a987a30df61da4081893f0ef612cc3bf87750836226a37dc4df0f461ca43bf88010df61c6a400cd5b1e361ffe3ba8411083e3cbc3c3472986b612a47f084ef0c5211bc06d8dfb0e521b5c3aa47a381ee3fa2367ce970d9e1e8c6d787a68f47195c1ad84df0942416c38d8e4b1bf618a47f08c2f0f451fae0978f188f3f0d6c1af84f107e51b3e1a98f550f3e25043cf86cf10b63914896905b10021c64081893f1d660cac37f84b309ae19cc41f81630b8a106c754479f8d9e19dc33c885d10b6391482d87250dda44dc3f546d385d6415a367c4a90f3e1b4c33c84a9127e3fd4076835b06be117406d86ce8e9f0a041888d388da712a47fa80ed127e1e7c06d84a906b60d7c22e8e4f0d9f04d47f084ef09b218a432a86cf100a1284173893920b51b3e1708311054e0a0436786d30db61d3c72b83068f3f0d6c7ed43539b5e0d4a3bdc4a91fe90d4e4298819107a1dec1a9882f108a1e7c8968edb0ffd211641e877b06a63a5c417483d907a1214429483d86b631ec4288353105e11741ae84b71fd23f4c07b87ff1b6a1e7a3e1cb6515960a4c14b8c8686a72a643ff83530f863f5c46847c395321ffc3e18e350ef508de0f082368f872a643ff851b0a5a0d4c31a88510c5e0bbc1ad800f01be2e4c5cf82e90f86388441e8363108a2acc5b780a103052ace54c87ff05de0d4c428862f0a3614b431a80df172600841468b8a95330d4c4288a991e521dea54cc3530a5a146c4a6c635133517fe8208bae86a72064010852d051a2534254867b06a639dc3ff43538cf614a429182ef064e428c1a986530bfe17624a6c35b09de05147ec493f82063fd239bc0db1c69086e10d87369137137c88a8f0c8eaf036c383c0f11e491bee7258f0c8def1bdc43c806512991bde031806711351bd67428ef48de318bc7a446d58502303235ac2e10d691a8e07886a28d5339ec44146a380ca128c17086998df6045a34bc0ef1cf51a1e0cf8d06895f0bcc25746818b120bcc32944bf864e0bbc33d84bf0ce119f633d8c2c8b93017474444438cfa110a2d8c0f1050239b213ac27505fa38da2d3c26721d1165602e8dd4895f12bc34090e28af712a46ee457580f20fea263c4c71ebd11c6173847082b3128c49f405f81de029c02f81588ae33e047a5454382de05b40f4453f9bea1d5a1fbc0a907ee43bc850453d851a0b3a02fcad700bd14de00b8021020e3fd2289c62f01be05e416e86d48a1f0c9c16944bf896615f432944a5997e06d4653448785ce1a9222bc6731e1619c21eac57b05910f4e5d281b517990d5e230845b09a22a62141c0f11c8d09d607b83af1fca04920e5ce2519490636250817581e20b8a0b5cf69050a32e206ec15f09ae3d82067c88501e621a2047c4a100c6095421080ab01961a6434d86ff0e3e3e2a043c49d0d4500ae06d8f40803308140ba802b175e0c340ba802b175e00641048087175101261f38e18808b152c1ed402b808a00ac02483711822081401c8f4b186205141508b54809300ac1028733183501160158019041205d41028045175e306c5f781d70b4d0116022899d02f6) (ReplayFast.packedGroup 6 0x5ae18e8d391a8238c40b545618cb219cc6c790f70ac1152e788871c8a93152c2a48e86904b002c03f46af9ff6198a2b3cdfd0d5d0e2e2b3838a904318f46a3481d8db61b8a40cc31120cd205640a81b50366299240aca61038229fa406c45f08ba3c02402c1c91f7120060ef81808fff116c247848907820f0c1f38c34806b00d484c47fb8a76068c2ae85728fef0e3404147f38472422a161c2c31f6d1fbe3058452851b117c230828c8fd300bc22e8461011241f22e5d08f0b951f9e83990ed14891f8e2a78f888fbf10cc21b8a488fa7116c7cb47d1802e007405947cb893639e23e3c0651c111f0e2178437148d101e247840709b11efe1c687d08f730964829433197622ea41988bac8ecb1ee401587bf0fde0d7c1ae801d002e174c33b840f0ce602cc3f1832b06521e8c3ef87e7225a1d923dfc7b90f7b110c01547b99b5e1fcc3dc87ef086e137c3de871b1c961fbc26f8f5d0fc51ef628087ee8f7316b42d787e901421f2a3dac7b5107609743f347b584da09643f947b18c0a3d923d3c47513651d0e12e874281bb0ca406e474d805a1d323cbc31911e915e626e857886d315141b4477f857a0a1a380c35f0e011dee10e8fde8ef3089c7c7475f9fc600aa3a2c259049e01a20c7c2cd031d1d0e0558ffc8e731284848469181561a42380d0cd00551ace2718f0c8d6312847574369805a0da2357c19900b237d2343c12f1da61a1619086848cff10b488045fd825e137c84a45d78c7a328a0c4c4f109de37da002cd9d193e06ec58a4003800a000c0c48da48b2b00ec1be83ef1ef21f4229ec5411b49035e06b8aee85370a5c14d8ca08a6f14dc29e8c690352326a29ec1a3033a348a29bcccb195a06d462941ab835614dc6de81bf037a2b8229bc1ab15b6329c0e08cbe835706ac29b81a703522bfa29bc1ab15d606bc68341ab834a06b40d58af4894b129429b9103034a06b463544a58a7a12940d881b9195d14f66278c4d037e315229bc19d03461a1a287c5171f3513d669e8b7089db3e34467842f119104f6784813c89af150469d44c799f631b414b8b7e897330fc25c85e10bca30f225ccbf90bba2fda0afc4b500ea049209ec15f027a07ea23bc2970d65106e20d8bd104662f0220dc239045a2f921a9c38d07150ac65e48bef0472308a0c6cc2918122f8c7a88bce82a30bec25b874480bf00645fc402b8056017c6d78820815306fc0dc8acc8057063402f8353005602a43cb84210cee38f438c8482816b1c9434f80c6815313e42278017003a02d41a9842100be146c29485bb102a1e5c41280a90b5a2cf2015c18d09f2017c1ad800f06ba005c015844f0562204425983bd07761e8c2c6807a805705441a9805f00550fde25983c08057205440684830e3a1c9475e88770dda00ac40e849907ee1fdc49f8fd709661db4408806512ad0fde3d187e30eda08c612c8203862e39f2015c35b095231ec277893f0eda3f643fb84a10055063602f83530842080c41282b110223bd438e887707ee1db40c68797097208c20c6c4a109660d6c1ae893f0fee06343dc858d0b2a0f021fbc35300be080c15888110e52108477a8719096614b42918021003a005c3d18fd5016a1e5c14587f7032e02a48778b1f05662c62158c4f906a610841c6845100be20941a9801d002e1f8c05b8f7f1dd5080e02f8353001e005c263881108ee2034158876d00fa01940a8805f06a6007400b80b504061e5a158c35300be10841ad801d002e0bec20d8c7b016a1e5c40e80a907ee136c7eb8b210e860ac43fb447781421f3c263881106b6098426b80db09da11dc3b6881d096e136c28782750f2d135e24184f5103a136c26b876d0a1e1e8c3cb450f8e8603b47f444f5893e0d6c63d876d09be0b9c0328eba89db131c40880a10f9e0984210835b01b611dc40e8f1b09af1c9434f8e7301561f8a263c4471e5d12e62e387e288ef13b47ec438185ce3cea118c0ef0152108423b8888840702a454e415596322c6c1208b2a82a3007400b867f065202dc06e41078cae13d41e384c6811f33c468d82091b05017e1a9800f0a52007400b81550972017c210808f0ee2137c76487250d3e041c3f38203016e02ac39c879b02a2032c124825d107619dc1c08a95065601f411843818ee205441c087fa82a301940a884b310510e063b882e39d921c7443b84a11ba905461ad835d00ba01948788828820f1dc41a984211d921c9434f87bd00c61f9c05590c4811f0d4c02f8421097236bc1ad800f0a520074291801702a201f40478775020e1d7c0338203016e06543b280ab04aa2ab45518aa1154a11441208613155d041e04781070972003c00b815100fa0d4c02f84211b5e14a400e852304061d941c080ab03320b8a047cdaf0972017c0a88107011e003c00b807d0cf60d4c2108523070206647a7845118750e0617c852d00420c9c29e42e3803a005c05b85290a463d3c22885d916622cbc1208b3e811f3fd4007801700fa0d4c210852d0042007428d8537016e023c177864105160b8c6fc80ab153e2a9c14c8ab0811f148c00b81950a52007410184210a5a0084287828b05c602ac5518aa915422a9c1578241011e1ed2171c7b10bae1f7a083c4b9001e005c0a8807d0cf60d4c02f84210a46146c24682e3020e194c1c084d70b1e17f4561853780ca018c3df44d78972))) (q (q (ReplayFast.packedGroup 6 0x18d25e0c53b03763f1c4ab494188b625024aac95504aa44724aac95512c507f610281fc977b27cc7948a3e977703bc8834bb39dc60eba0b1cee302c519263248b22974701fc04184b722952e7e0618c1c83f31b1c0fc4649817a2b022b5c5650c9215aa5cac04f005e2e523fdc3f5071a11322a2c545005a0d9485687fa972f156c2af8cc486f30e341bc45cb8abe172c7d245b5872a09f20c5c593045a16d43664081823e0202000c1b5045a14ec2ae87fb0e5a1cbc35f86b9031600046d24b95a12e01fc1d283b709291f7e21687de972708b42ae85730e221b323f9c7f3211e2dba5c5c5dd1f512e2610290148b7f08142df43db8aa20f6a5bfc9f3139a061c4b04afb85ce2bea238c49d08e12cde81e8a4304d625822d2d1211b0102462d280908d1b18a416b868c955f18bc6c34aa78b5a2462422c84514692a8e29a8b36831b00640c644a3955e2a8c1038aa682b301942518ebd10ee05625bdc01918412de6102827896eb069c62b403da28e376c01e81228ae312ac3998571021916ce2d785b31195056677681588b5718b42d54347868e0d2468046bb804e01ac35d895696e70c4418b89c29343081410389a1175d260e13682591305220e463888296e338ac44f495584b225522fec3150bf9185e33b861696df157c89f4b6d834238421abc4c906ad2d9e0d7910a92af009c4ab4049807601222e8c5d10b9e174c015853288cf118c2334b658a4242a213ec1af04f90f5633b83d48c2f102c30b46278cee189a587c05d161d2b861368ae096c7381c1e144018802125237ac6f50dd50da61ae835f06d12d865f58bfd05322ea25afc31711f9160625486330b02192a5acc31b20c92d56136825913b92d1e2e98fce859f12a422d8b47059d2d2622d87051be12d1e16a82f319290aee75282ba92eb0bdc4ef818712e92cc607b86df01622cc4011448d891a192a2cfc5870966167a541c187150640b46534b3f9c2a0b4259ec6e51d012cc652c914a965f22e4592c8c711412c8612d873a963f13041834b1da08a1ba258dc09517b92c661708ea31e8129b67f98a6c88cb2d4460d846518492c560c0822a961b1f44196865895f70b6445447d186be1f42575ce4d20b5176629085d895c3096447f4adf861e1f9a159cd37197a0acc6a84adb81b6434252cc4d102b5207616c881c8217056421a810a94af12cc32545d98a4e1762519c31713bd287618b833893fb0b8475c8f408d5f096c2d686ae81631b7c0588022825703e409549d78a4a14ac2ec499b85d23cc24bdc42b1de925ae2f18d148cb31964338483d89be195c41e481d86220a0440e8334925310dc6a448c78626281240ec81d060d212617a8942908f19b461147e792d63cda16fc317030e0b7c7b386e30dd61b6474282bb1d81115e6f587ca86d3103c015416b943a05ac494836914662124423867b0fce231c6c790f708ae0c9c72c89fc8fcf05ac4948daf14ae04bc49e832113ad05ae3f38a33064a27f43f38a33065219ec88988c70eba287406e8f7b1f4225ec16e828102d6275a4b5c26d1f211f9e3f38daf14ad1f9e4eb8a1d0626096419c86e50dd6392c74287e709be37ec79b86291336296229fc2731a350da66d78a5706d229644eb831b04b617f450e436986d2231c4c7896b05ca36bc52b84df136628721b4cdaf14ae12841b480bb0e32416a1b4ce7514390b2e165853e8127015c24784d9080e024a030c06106d1060601c818095972b2c6464a49949234fc63e829f1a9d2b5e5df8c0d22223894566cc4b05462d7a524ca4919120a646b24acb99d6081c68947cb99e240fc68d440b86ba0d7c204802a812f102477780970815138627087ca955f2abc5b14ac785122ffc5ea8ab10352378c6214ab1a0022ffa552cab1154a318a04ac1fb1e1202540ad417f806605fc7a5864c957715c47434ab3840e082464f4ab199ce31741048c84955f2a8c1048b6c90a7449c4298b70955b01e42c681f095572aac5568b7b052e33da556c29d05222de2555cc6317122d8a554cba315520a7c1508b7095532e541518c88954f082c5bf4aa59a123342551cb7516e608345b04505886e14146d645f5886e17d2550c0f71da9002e550800b1276376454f400b80162a866078c0305220a541498c25175e421c5a84a9f981e2ebc14e8b5092df10dc216896e80172a7c8998aef0016403a54fc03d205e14646fc4a9d9aa2322c54e829f053a35ac6ec8b96953b354464582911a812a6654c81b7037a31aa54ccd070366320a54ad111128529fe26f90b094cb03dc09240b5816a3c6a3a7c2d90e9d29862ef85e717f12926148829519411e9e5d28bb105662eaa23ac4750f4e292418e8323121529268638902948b29145248cfd052231ba524c29f052a3182522cd0b18c60a6467b49b3825e0c543558336933712cc33b8ede931b0b944c64275896e09d23bfc6230efd0e5e2518ebd10ee3c141cb40bf817e2b0c59280bd17e902fe05f80c101862a7205fcabd017e2c724abc53b037636924a0c4a909290b161628494927f35b4678823d199124e66a28c0291eb35b447a8d468cb31964738867291eb0c0467848898b06200a11bc0db0246449c11b885399120a4c63e4851885635647af48458b5a290a2a4c4a90a911f461ae802b0fa2174c20745498a9218cc325483da17213f2417c4331135) (ReplayFast.packedGroup 6 0x1bd64c28ca700d205d4250905b0e4a1bb446389768cfb19dc613451381e23c9a281d123177d13a66fd888689871d144bc448189b61f9a238c49909b63b0438e887708e105d66d7817487fb0a0416e86d90db61bfc2d882b50606120412083fd09862c7a260c05d096e04920c9cc9b032505d60ba84c100d2265c1888513131505d62608069132e13a4449851315f6262c19b80f105021b8c37386d910ee16c415a8e4708f206144d489fd1baa05d425980db01be017414480b10b1a13bc3998ddf03da0c34888882089d3130403489970a0604d47418edb09d2262c3a28e9305b20a0437186d90db60ad41818241061a15864238c268a273b6c281c8ef132e1304034812f1c5613a2260c67b0a06262c2608893132e0a0428980b109de12a43998ad68a07130444987d90fb60c9447780ef097e3c0c4d487c701611306260911311dd13064cb84c101b6039c05887d90fb6195c271862f0e1226a41f084bf13150f8609783e089830bec4cb8e351cde262c60482811b1e19ec11b8b8c8977107c37a833c8677137c4d942bd897a12ec18340b1816236bc4d640b1932a158447680b100d20c944c4832912fe0c7433e40b181620c4c4bf40b18162224425082bd0dd63a146d58dad21da140c0b589af134e108484f89aa857b28144bf40b18ac223b43a58eb701ee029418788e700d20cec4d380b11356108415e833706720b5c6e58ff8857b1b8c37586ff1d0a3e7a058c4b50ac223b407b8eb70e961f5c3ea8f1d015e25fc7298127024a02c403c82bd051209cc7dd8eb513110cee47380690ac223b475b830f0e9602943eb87d521da10cc39286ed0d3e13044d58f1d015e25fc729874520f2268c19d44c1a1da1c6437f856111da1d2c0528b910982130c47380690ac223b476d897f13121d1440e48e78ac2444c47645618fae1f5467080690cf626545728989064e12fc80d89a70ac2137c21988e711212b966708069132a19ec1558281181a2b9456b4ce1932a3ffc4bf4c59849231646524cdb87420ec424a4ccd942240d448e4b8b9626068466645df9716348c69485df1a552e2e5c585e90bc634ba5c5cb8b1a4932966c685e70bda366a62cc5e50bde364a587cb0f158531366528b4e80cf02940334adb953e2b6c49d4abf8496319c62c823d18992aee5f681c1157d1cce3998aba8fbf16bc86e46938942137c088869305422baa2b7c17902d5152e2b784fb0862152a121c0a70485043625586c31f02403c08647c38fbe1f0a52dd07b2195294e250883c8f871f0c529842914b5334604e8ff69997297c7aa8a24997f25144e04c3d987a396a658c1870b5a32c22bfc5210afe3e1a65ec5e91a2904ae036812a9973128471944a581de38220d5c1ab17c21292657cc9d1ac206dc5894cad9386029c48949099d9e24220d6c1ad1785280e26e84db02d522a64548f55140530f6073868f18790c2e1858ca78cf6309a1ecc62907b130f67cc813896eb30742f78c1e95c7066c5ff8bd51562069c5f08ac8904b30f44128ab703822eda0c9cae3032644945ba4ae383262b540ce8ae283272be48928c708323064c0c88521051d1ac680186b0957306a455c4825987a06d40d98ac48d27128407786931ee1044625080ef02223dc21cccdd915de0e6409445f397560a4c5d6439980262092033c43704d6019c2b785f31f260e62541c26b1e45095612a8a8283ff00740ff43438686355a652c29f16893286135825d129528f62108a3c9937191437745f389f610c42b785f2992333e46064b95982e30341578bd4971717746934a599f7629648164159886605622dac5e30b6915ae0e88b9483a7074c2b54001840e0002556c2fd155901460d08050812319dc04843478a6a2e2a1a1c343068d322e17a913c87b70fbc1ed46af89ca1aba2b0c67b0ac1119e1e884669463108451846858d0a277a643c31b12f13216183847b052a38ca590c31b1641320e24c8fb095d7137c5754c6d825e31b209dc32b1d6d02c607b813b02be02c2634cca314410c7e6518a3e86130c7c09780a718d20c22639c1bf034a2f32636c32106111a1609786851d7d041e272810698d700646244ab39a622acc679491590ea24547aa893098d33b448864c6184ba272a62ec1a315c51a1e34388a098ab38d417b4c5385ca2fb2627c1451c690bc607d82f1024d2c7658e8338988f00c479f4c41828a048a61fcee31b61302e8978c0b05462eaa61ecabd17ee06ec5d44c3b85ea3b12141c2e7050530c637e8e4b1ba1098e1318e9120dd30be1978bf3840a0c32581cb0317e50b1e1638494884b0fac22944138826109420a8a288917122c6ae4c29883210b451d4bf184322fc2608cc1b0e9a2eba604c0d505092fce6bb8b05072635ba5f8c08d1cd52f7e1168168871310241c48ed6882728b42098a3a96cf162417c81e8956b026c7298ab48acb10b44ae405b8aca3ecc02d8bde80a3082c02847138a6a2d9c2c987128c9319245f74beb87a2114a5f3c4d71ede2d9a288c38d08a5014628886b709ad0136026805097c300cc8074aa3808e2a8a5efc05919212f6e04c8dba97b3330c67582411af12f5e14f8d7a8f8710d43e14b0397ae35c41ca8b0297af0e3c1c88b06970f10a4216896696d32e1c63a829316d12e1e148829d170d2f46068811b01d519be25b82fe8123024433747d38fa6)) (q (ReplayFast.packedGroup 6 0xa44672835111e9008604c8060803b1b8c37580bb1d0a1d1c0ab40199a1a33a41048d62802f037c802400f8056003c00b80510032007401080a300fa033c06e8841106e01940ba843d0f3e102c3b285fb1d6105d606780dd109a037401080cf00320074051884100a2003c00b807d206620dc032842902ea1854758876482eb102c58886030eca096457940dd8f7a0072067c4df00a2003c00b801d014601f401080190a5a14c4291851b0cee1d7c2e8841106d219cc0528091061e3b2438c872501761a7c86580cf0f3620a476d8e730eca066420d40cfa0661e744088edb225a1ff2051c02b06b6167a010c05100321dc4015801d08861e0c1af876504b2137c3b68727062644ec3ba401d803a014400c87710f0e36bc3c184371dea1c9437680a30ed900766d7801d0032008443280dd0f6a033a06ec42d0142213a067c02110ca006441d8ef50e4a0b9c74e40218042127406787152181033e067801d0a52146c05085ba819f033c010846300a2234406f8b5a819f007405085ad1099008600e801906b6008441b885b1fc218a417384f70dca392c6a180a11099008600e80a100320084416805f89be0b9c87940218942430438f873d0e4a1a7c38d8e4b086e017c00c835b0b5a033c419826d0bea17c42b685c506d2029406585c90041033e1ad8fe10c52197a051d1370ec9017e25984a90032017c41b8833014620a202fc4b300be210c254885d10ca028e26d87150e41017e25984a904da008402f8e3b1081017e25484b304da00840328486804320fc42d8dad0e4a1a7c455401d8032003c28d8183061a14a428d85bd00c207fc2ff40198146005c010830b003a003c7e2805f00c214a4296851b019e16f413b81cf00320c94194828b0319033e309875e8147017c18580190cf624d406e86530ebe0be413b40198616018400b8021003a003c7e280190a52146c33d87d10b7a312202fc30b001e0074051801709e20d6c067801d005637040ba80210616003c7e2830b00be018206ec02b01ba0ca4201875c819f0c2c015852906ba146c2e089370b7902c616c8e6480a3005c0158fd7001e0d7c22e835d003a146c02880b10cf224dc33d87a301661c042078dc3084a0fa4336866909b202840a18061030609e423a8d0e8163033c028835d005624dc05881758eca1ed4185824f00c1033e028802b06ba24dc1ad852d0a3631ec050894d04f102c602887a30e0200ac00b801d0166370c1ae8937096e10ec212852d1fae0084145800f003a146c05081fb00c2060c22c814515560bec18640518a5a3f5c010828b0a46005c0cc876506b6003c294801d0a36028c1858c7b090a3fa43d187d101661c043da84530e5241dc13d80b10c6a0c2c25b8a570c9e0ee408d8b99045208046e78475098e08ec66a8cab18ce014459940b1803a008400b800f0e5241dc7f4852d1fae0a2c28d8635148a04743228fe680d300646108bdd13422fba030c0cf00d2018417d8175016213bc07385710cf63e520bac1d3019e01a403082fb02ea251406d8e6f1812363c33d823683a7033c034806102ea0bb405887371289054e18c90e481fb0c4414083370dc61bac36d8e85057a3b02030c0cf00d20184443867b01fa221472c828110d23a646048c0c81fb1d843b181751e0612fc058882f111501860ba84a120b61c6c2bb8179016205d482d8719017619ec03086291c662bac3e687cf098a195478186711ec22614187815311c9018633d84a908b60184327864b1e5a0d2c17c81d3158d033e72a806180c204d407e8e5b016218bc0ba806101fa04d472d80b11b661c6c725874b014a137c06787351bf6036c2618f6d0cfe264a07ec17509be0c9c07e862905121c6c72584e8851305d426f907321da120c79b888d1116223c84f889481fb05d407e80b11b661c943768327019e01a4441888681fb0c9c0ba84df019e018409a84ef09523a3c07180fd02060cac4a08161059e36fc04940fd80d205d444290d305b243cc44a40cf80c20c9419391131d320ca407e90ff1e12221c142893880c30a24030832706aa21a444280cf05b21aa21aac28900c205d41aa88e305b21c2405884db0a7e43cc478453f865e263c33b8ff90a7d0d56144806102ea0d5438480b109323cd44c2470981ce328c25b84ef0e66444437c435582ea0d540588ca30c521bd626f880686ab0c540ba84db09321fac240873b05ee263c7fc406180c20a26653806880c30c9c0ba84f906aa02c427784a90e660a240cd82f30e8a309c49d8a9f175e1bd433b846b1822306c1c68beb00c11bd60ba83270dea1c24445843318391d16179832f01ce263c13c89831a02319414e8b7c8deb05d437a89a518391bd6179817509520cbc193858d09fe1bd413c8aac8deb3e3460e428982ea0a247fc82e5067a1bac742907321da1bd42fe899113261c268358ea10ec61d8482f46f58f161e34475906911d10d560ba8db30e4a1bb437a8355064e21a40ba8db30e4a1bb44c788f111c244dc47246f582ea1bd416b8adb0c5e418c61246f582ea36cc39286ed09b60cf44d9870886ab43ac14443278dea1d1403483270cf60bbc1aa47458e8a44e40ba47c79cc6416a3a2c745062a321a3a2c30f0dea1d141898e5111c11d1637a8edb11c91c2619784c28deb329c37a806902ea128482d912d0e4a130c4bc86ed0405) (ReplayFast.packedGroup 6 0x365a002c02b00fa006c17e80a3002a019c41c87bb0a5605b428e8437022a3a8441585bb0b5a175c002411580fa00ac00d88311136202a033c83904921eec26f84f902da05bc292851d104e163c24f843109f64374587871d0e4a16b475e869f1056114454183c900cd005603e802b00360bf40068015022a01fc08e883905fa1eec25b816d02de05cc21b81710c8a301c5e5912f074a29a424a4115823a01f427c802b003620e417e84b70a5e14ac28e863d0c6a04547c18ea1089e20ac2dd8d96822b003400a807e8147006c01582fd0f7601f426f852f02da05bc28e80a31072064c02e811d022a18fc31a894106fe0594413849f0a9505961d284370a6d04560b7816d05fa1eec0c9811f107204540abc62f194620c208ac2fd0f7605b40b9826b19fa31bc14b8b80819f039c418862f0de21c3436b82a71015028e015801b02de05b417e87bb0cee2ac204cc02b003614bc28e8113106218d43178677003d006e00d81450145007e0b681732071006e00f807d09be006c297851d0132045432b873f02ca05dc0ab8113019d055e0ba82d705ce0b640ab4175866e1f1c371847b08f2128436c8db70ecd05960b681730f4212a433b8ddd0d1a214a08ac01f0f2a01f400f809902ca399419b881b0dd6044c74290c90ed5026608a879501320c5c3f0411586220c4c0c6878e803f006c297851d019e045418d817302da01f400f87e0822b05cc0b6807d003e137c0b2833709521b943558ddd1c961314716411381ee116c2558c7b024a336c13a40cf8c6a19dc0b840a3814614bc0b6851d02e6033c07386351e89033e03e801b0146045406780db022605cc0ba867702ee39dc3b3417582da05cc250850b1c65044e0b2876b0942416c38e872510ee1bb40898f41066e03b43fa830f1709045606d816d02e6007c4a2816510364014073876a819f05b40b987950cae04543ad84a115d618a433b8f46814705b40b980cf0145045632b80db01ce43643d0401b80fa006c41181650fc2096c08a879501320c5c26f8165066a1bac74284fb101e399439d8ef51036125c250841f08b61dac5508816822b096c26f84bb210a0c6c5ac8b21102e0074262849f014a1abc4078dc31025006e00d807d02ea05dc0c7811509be1f9c17b418f89be045432b82d9031e06843c2825b066a1b943758e4b1d0a1acc3308f5f09f61df4314877708da1dca0d0c28105b2137c0b9819905be300417e87c88333137c3f3418f822a1f9c3f8418d82ee1f720bac4a105ce1f1c08ac1770229006e03e816d02e6006c00fc33b0dea0a5414f8baa803701f43d4801b0eb60b9c250912d20b61f1c3c88725061e0b3437682f3226a1e2200dc16f02e6006c18783110f2203ec16a401b8f5200ac00f800d003605cc00a81750b061e4c0c6832d0e9d063600a801b003e00342c187930c7a0bf465187890f421bec74886b282eb00ac00f800d003605cc00a85830f260a041968d4a82e305b40b98bbf181a0a64625416585ce1dac2c182d90fe9055e0b781730ece040c168411586220c4c3ee409982ee1fd203ecdaf02e605c40ba818d0f4a207c0bb8803050205bc04c815710c219dc671807d197502666d7802b02ea06343d2881f02ee200c18882810cae02643ac8165103a0cd425e86e30dca1b9c36c86db0da2392c43b82b506061acc6fd866310ae18a4315862d0b2613bc2548ca31d1e1e0486980db01e216c443082a508f218e485981150e56068435e8d3a831b207c74b87811cb222220bbc16f02e60cac08182d4814705b40b980a282eb00ac6d788348147028c5c7409985b20264401415784b61fb206ec29b09e9033e5cd863d1731028e0b6817316d1026617385830f0101f611687ec80a308ac22c8060805714ac028851d0616033c0158051069a0d3c185806102e205b40b98aa518b6051414984a280a3026417c809900fa0144015816d02de07a46d7830b00c214bc0b8800d0a3a05cc0a581450ed244142c4858d1d9a0f9c1f78b6b18b60a04051409980fa0c2c030816d02de05cc04c80dd02ee1e9a06ec09900fa01443d7823505021eda04cc07d00a200ac1858061067e02643d7824f00560cfc028830b02e62e0a04cc17102da05cc0bb82db08fa318c140824b0fc101f6015807d067e05b40b9814510a501f6028816d02de01f404c8b67061601840b8816d02de1ecc0bb8abf0fb901f6028830b00c214ac28e85bd00fa026617782cc80fb05c40b682f70b5e2aca028c00f00560c2c030852f0a5605b400f800d003614740b983410696063c028807d0b7a0bdc2d78d4d1ac60a4464f407d801e14ac00f8341001a006c28e852f0696063c185806104e21ecc0bb87dd061601840b8816d0fea07cc5d3405180560d2c0b78173172900ae185806102e205cc04c852b02da147406e807d0056014447a8c75041637a4677407d801e05cc297852b02da007c006801b02de147403e87e102ae0d4454e818f0fea0ab4159415782e205bc49f40dd861601840b8816d0f9605c40b6830b00c2116428e852b019f1a0c2de409986160184295817102da147406784590b7a1a0c04c40cf86920262051c81f086e208a04cc30b00c205c40b68173192e351c67887cb0522081c1a2834280fb05c40b9816f1a82337456c8cb680a300ac0b68301153a0d446b6402b82e205b40b98cdd18be))))) (q (q (q (ReplayFast.packedGroup 6 0x128407782e7063613ca194c6770342053c1978daf13d2228c194847113cd0ca6002904b0996152458641a186660ca416c80f30632001479a87ab066e125c23c84bd0dc61b6415c827f03410cce199832905b203cc18c90cf1cca1eac25e81530c520cd445c8ca314450cd619480f305b20c643d584bd0fcd0cce16c8e28865339646d782d901e640ea193c6290c5e31a20d0c1a102a50c9633b8670864715541bd8f8919b50c7628a857e86171c9c2698b46834318a40d04303a192398436941d381f600144c784b705ea074c33b84ff0b9e212472e880d07322cfa180c5350aba06bc2b9424d977a2302102c553040904062ef8c590bd63292051c539071e156c857406780ce0bbc46180a309d613c400388b909da0c0477a40a39e2a001c05180670141028e03382ef1186232c83987250dda2cba033c30310ea028c4618329064a040474c8067181222e41408f531141028e61780a31186228412688b903e60b345bc8cd281470c0c43a87850652028c185430d9b6618bc824430b8b7e16cc33d8d8286070c0c45088c30616001c33c850d082222e4097847e86170c0c46188a106130c6c053801d14090c0e177868711710c0639286ed16490be60738e34846f38946ec8848840b08143654165840a0592030c23700c100f6102803c85df0c2c03042ed840a3c7a16fcbdb00c10b761028b1a859f2c540304097840a025a0bfc20502fd0b361028fc2857b08148a64119840a04620f2c20503c90ace102899c855b08144be42a7840a1d02126c20504990a961028722853f08146f1429d840a3bba14dc20515d10a561028ec2852708146ff4227844e018210fc21f00c1060e1028182845308a40304225844a018210ac21500c1085e10b8060843b0874030422184420182111c22300c1086610c806081430284030409d813a0182107c20f00c1084e109806084230844030417d840a05f2139c20504e509be137806083ef16e403040b18b6e018202bc2050b79001e00380570202025449988cf061601843428a24812b015c17b800705da297c512832512660c2c03086b30e921b6c63689de80af015c653800680af001c1858061144a277c127831d00ae233c16e8d0280af001c512830b00c2277c184893303e6093c14082ab1d6e27ec07b834114be025431781f6800f001c4ef829b05ee290c5128e5912660ebc05888cf199612a44a080570f720ebc052865705360bdc1498a4305b2218419a881d0dc61b9425e83fd1c9629746fd86df0c5205dc6ee40b194860a6c17b8007144a396414082d9096e02c454687b90ace0a544ba827b1969001e14d82f7144a001c72c8932800f0a6c17b8a2513be290c42f886301ee233c3dc80068537289452189df1db63ffc4994295896e0bf41fd8a950ca6079c67b42939466290a0fbcccf2222335a003c65705ce0c4c19986e710ee1b9472586e30db61b6414085b1103a0c0c23c86390c6e12f4098813303ee37546fd862d000d0a2e18d82590932136c39d42778cf605442428a4304ee315472c8a1284ef036c073894514810546144874b000a08ac71f815101ca038411a9128845709dc144409f813e08aa144c0b10cf6247a058c289090a24cc0588e3501b6039c4a2893081630a24242893309be0bdc05888ff15c20b7c46f82fd0246017403c8927086634147538724816323fc18b84851266039c058893085130cbc13bc4b71d6e19ac002874b01ee0a2471b812505fa00bc89487e904ed0a263a58089000a03dc09a8145028e05cc049804b092a0fec13d8955150909e6002817284ef3b545d1427582162bbc08841f98d7e07e2138c1472055092e6108baf041a2fba007c00f205108ee0078c3c846f003c6684235801e3e12116c00f071108ae0078ab48403003c50341ff801e2eca0b1c00f02c507ee0078b3083d3003c32c41d3801e0f520e7c00f167506e60078ee28343003c3134193801e44aa0c7c00f0af9063600786a682ef003c6b44105801e04120bac00f0ba905ce0078e528273003c09c4171801e14ca011c00f0045059628e907e82af32bc0ab81b903762c020abceab191104f65eb8c8c822b0bdc2d689ee8217042c08a829d06b1045660a82a31759044608884770be504465a68b4f05222d12085cc4d16b9033e2a790e68147026c04f800f187d02661a682fe80fb149c7ee863480cf0c2c09e405b89523f74846802b8742250200fc1cf00b5006e28b85270fa50056211842f086e2952002c02b003600543cc807d000a1dbc250809900ce037c41884a91bba18a400f4099803600ac00a879900fa00143b780db00cf128482d871d10ee05dc38387f8802b006c01580050ede01f426f816d02de005406d8f71200a044438e82d705d2017475e88770f7607b42b685890b1a20e40858826802b00540778e39106212a46ee86290942007e719880a802b12840b6817305ae0b743b487f90c520b341878fcb15d50016002802b003612dc7f8807d1016005426f83e11bf61e643a98e370e16036c07386f1106100563148156800b0054002801b005602643cc85831fe205b40b987e5064619dc1968b9c802b036c00d802b05ae3fc4067807c800b006c015807d000a036c07389451061001603e802b003620e405182fd096e14ac006851d002a019c00286450c7e007c31788311d4211cc41585bb1c32) (q (ReplayFast.packedGroup 6 0x284435984690ea6036c3858a0109c228d203ac67700ea04540898c83029e09dc85f83d7141e214441e847102d5045603a806b0cee09dc85f8115039618a43178193194627c472c8a0e8397137c03a867704ee42fc280871b1c9641bc32f8dfb0b5a0284505411589be245c1eb84fb12361c6c6518e4b0c5237ec4854075822a072c1fe890301f604b403a8677045610dc1eb891b01ce13bc835805a87fb072c6d78eb7022619dc09d866d13e227840e9889a8397045433b822b086e0f5c0e58bf304520ff455389191216195c23690c287fb0aac07b874b022615d47dd816b07fa09ec4e58cb112bd072e155906b123603dc3a585751f760ff413d89cb141e28044af81870502072a1ebc62f11363c6c38d85771c963d2432f80db0b5a242c5008a0a822b045433b8e5909be09dc49489ba822b045426f87531d0a140433b843704ed045608a8c4f13de41ac4f886b313c104561e883d720e61c6c72584770cee045223bc65f061a18a485a43d780d6064c314867704ee16b4236865e86e72bfc7728ace81fb128407e419385ea386a0c6c18d0249056e177806b000a0a1c1428c091eb2146429086250026064c8258f7302b50d9e11a81fe80d719ec035436591820074439405f844a017a16acdaf14223d5451f406b8c8a01ac0a2863b0215049e09380fb181101ae5f98224805314d42f5855d008e00a41c983010e5a1cbc39886bf0de61a547d6836506ce01ac07883d71ded044e07381128037196c1e5801a824304841b94105820a0b52239c3eb0b7d11c62d780a088db37244bd445f89de0024074845c8477328c63d823b223d11760a68f770271116633b867285db00e4176443b92ce10b44b24431991a185464b41af993a315c0d78ad4884b15944b0441f85ea0d0220dc0df13350ab633d82ac882b283c79489e088170c54713440986b2168c2cb805087ff012c01143c1828a15ea0efc1df07821b0c0ee804110021ffa1fecb5518c229021e0c1df0d86116c0ef855908be18d470b418b8a6a15740c542b38042008a121c24304ce09ac520424392be09b44b941df891e12240ef82430ef6087463c83c083bf00e422d8461091e124424480eb056601e46e581df07810ace22d8461007203ac0b6848f09120fb488b802100de05ca121c2430566089426884c902990ace8098a78848705b42308489014200e41f682b30a9a408412143e9857e3efa1eac34f03dd02a60e180a8879f17bc2f18d188487026c01140ab848623f4055892c879b05cc25b812a877342240b943a192de001c217896c8713013403d437fa112027a1bdc3b917450d7e1af87ca86d31054774435f9e86023a1aec1bb15010d6e3198ca2845b0b847334185968e134c33b85d30c2e1024245822c82ab06140aa40a38bc6028a03ec51700f90d6666f805086931274289417f869205fa1a7c16f069d0a9e1538228831708240c5435583522e4a1a8c9bb015628321a7c08900aa008a1a6cfdd21c10d260ee9148848f0ffc1e7423f9c263cf45a0415582aa08fc1238be4868b324460b434385fa386a1a0c64d0cde192a13fcdaf04fd0cfe0d88af4852f0a5c5da43358c7a0cca0c8c2bf03210cce6058fd116b90cbe5468a8105322a6a194c4b71c6d0c966d788bf115a226c46042cb95320b2c0dd8c62839f03940b9914b039d0c2e0fc86b6852f2d5c14b8c04860f136c35842d390d6242c7aa891a8517236c4698f5510cd037606e8c7d0516353a168cd8919320a646a542cb83822a62164cacd177d0a2e1518b8c84ff22a44f4424d9b5e0932129c42d1f91074e0f481d321f107a6216842f000d074e0f481d3214e10dc51b41d383a628f20f4c007146a429c0e941e7886e10cc49341a1886e06820eacdaf11ba00744b041d3886e108c51d41a1884603be6d7892d003a28ea04acdaf125628d400ec095003a04bc18a865709be1b7204ac01d1d2e36bc04a801d025e2dc2056d137113d025604a801d1b5e06847ff89b6812b025409682f501f612dc0e980ad05a2013c0778fb3167e065432885151f1103be09680fb05ea0b440278daf000e12dc0028079039a07540e487b905921944555866b0cda05cc0778a8b0fc623cc54340ef85960f3436740ad803a36bc0e987b904fe04bc18a83390dc61b6c32b8306812b0bd407d84b719160b4c1468e1501f60bd4169812d191612dc0ea86511bb238d202fc1450215007602f801d03420c2404a80e71c6a26c204ac05f061202541978bf3003a27044c7830d138a16b405089be812b025402f830912910256172805f09be00740d085a721e61bac7428db3012a279c0e98a22812b137c3728e4b1946039c3148661098a1954355830f1c6a0c9417b405f9b5e00740d089e905ea3a346d7801d00be02544e1825b206e06844f482f5096e02b407d814f025a38d402e80ef1bb20b445b28fb91c4632b450c8435163903be0d08daf13d2007409680951386096c17a8e1b1b5e30545fe82e503ce256a056cdaf064d017e6d781a113d2074c00ec01d066a0c2444b401d866a0074077831b00be271200ec677000a0ca414583330952160434081e9061e0cd4077889710f6094c4c684df003a1cec056849f11660c2c45740ef894203bc17384f2866b36bc45b89c301de0b9c73d428b9b5e0a2c5dd88b6851711c41458896866736bc51088b51382) (ReplayFast.packedGroup 6 0x1400b8daf028a050c04e8021014203640118f990c3101d603582fb17e501ae620805b00be2f8400b834480b7016c00b82fb1285016e00b884900be2fcc02d806b050e2a541468c090a32148420f805f096e056c24a83a70b1d01ae02d806b002e037202dc06b002e08dc52480171092017c1a0811b002e01ac42484b7065e158c25b811b002e08dc0358849065e125407280e10282052400280750e9608d4049805b024101d600b832d08ea0b42035c17b00bf12dc00b82fd028a017c3268e9b02520784554405f828a0bf4091801700be05fc0a282fd096e0bc411f885280bf05144cf800500e604e402f80d90565017e0a282fd096e049a02dc18f14ad00ae01585ed197900ae6bb85eb1a25005e33d8016804b18c42bd401797e6005a00ec0331711005e1128016803712a486f4017828a2fcc0158229002e009400e863d05e615ec00d847516a60a8c615401b8102009400d806b0cda017a00ecbf3045202040a580a1002e027400e828d004a006c03581f1021609d430f911101fe1a8466d805b00fa3d6c334805f8cee12e403a402b97e6085c00e806b176e2fcc1148bb90a6a02045d485eb002e009400d8daf013a2e9c050814b0286164c015805f03e2042c02e8623056e2ec4198822f11ee22644dd89cd0cae1a4a02fca6b057e0744142828718122adc32385270c4a02f424a8f5b080e2c5a015cbb71752066c0f58ba50aba0d54344838d1dfa2c5a00ec3350221005e012801b005618a400b81d5020e00744338cb911a5005e0158017010201ac0d5802b002e020403590fd0d86421c807834d00124062015cbf300be005e5f9802b00360b5c0408025002e026422d815f1785026604c8133022a007445f8e1f115904561698fc110e102666d7809901be127408a82d31f8211a4489411581be007418382d4813336bc04c811505aa0074497411589420454169891106261f1a08ac01d1a3a283a04cc8fb003a272a00bc67705ae009400d8daf166e026408a813104ae09a41698899002e272a08ac6771b5e2cdc04c802b045201ac22d815f179a17ac5e74099805619dc00d8647013218f416b802500ce01d422d84ef0af63df40af80db02821b0c08a8bd3174a0c3c14c811f178900ae33b801b0c7a009401583c100ea04c413481a704ae0b4c44c84a5139500ae114801b0c8e026431e808100d62fdc5fc855d0a6a08945fe8a6f05562d845d482c116da0a8c55e8b4b009a00aa0afc647192904ce6d7836482630754083801d0515047e16080d3205e0a346df8fed092a1364202867480eb019c03a801d1229045625087390f8e247a083c95910fa252c68e88d481032fcc110402b8292311c040802b1d0d038e071857a81df164c1aa40ad985228d2012c677004902ae24984912086103a012c02517e600141d7809d004206e204acb27165617745944025804a2fcc002809d011206e2012c1450049010e03a8066804b010c0128daf003636c4195866d049a280450181d3064a128403a84fd0e3615dc725856f02f23d7c507407594263d545204043826a13bc4a08db10cd6024a012c01b008636bc0038075004a3b6c13f402585ce36bc0788f291442216442a865706220a0487a86e30dca1b9c36c86db1c9621dc15a82b91c8211e431b8639097a04c40998dd513fa19843318025008e16aa03acdaf000e233445b86b30eaa1bb405640439b620c3c00d84df21561f9c033401b80ea0074035801b008619dc11584b7003a18bc04a80ab01de1d4c86d80a081df3a143858f1b204a06840f38361087102ae317801d1b661c6c72586b31a86243a04ac01d1b5e02543aa86ed189e241c00e8daf04da2d7c74940959b5e1acc48940438cee001475b806b1b5e08ac3368bf30452010c04a82210201025607b845108a63c7436f81731401010e07b8daf17e608a475b866d0cd604ec00284b70e9601ac2ba827b1f76040404a8e1b00860494500815f074a113c24a846103f5010e1c68229000a1d2c07b81350212052407080e5023e024c11a9117092a1bbc0448a93016e27ac0218a7d14c61aec5434095800a1d2c31e832901120ee200dc01d00d619dc115801b1d6e19b45f98229012a18f40a28328812b386c1a18e0b0971006e00e8677045636bc035801b125e10dc26f8ef521e61c6c16b8e4b1c3618a46fd8910803700741158ca30c620d6c63d80e708b612dc00e80051b5e025413680ef05ca0b6446e89071b9a42f4826807301f623f459c8925027201744898313086a006c0558b1c81df09b46518629003a36bc19e86e51226392c32b8dfb097a207417c8906815702ac84e8170812b328c314863106b6039c22d84b709be007400287e721e63cdc18782e505b21c6c7258dfb0cc2195448088d30cea3f4c6e690bd02ea0e2a03acdaf00ea045448e8095147e0be44f98e591421025603a81cb0cee36bc035811505b618f4003891d096e1154231850f054e095407d812d06462fcc508812f0d661d4c38580a1108a025408384e101de28b41c280791daa0eec59b8dd71511095603a81150396138c6d7891d04aa27ca16dcdaf039624740c98ca313e628fc271825587c228420e5cdaf0c5218bc18f41159b5e01d407b81150aea25840898a3f0c5e12dc33b813b166e27cc5bf89cd04f6296416d8cb30c7a095208acdaf022628fc3178a2d0936))) (q (ReplayFast.packedGroup 6 0x94c1888daf03320f3a129c253136a278c6d783cf00d6094c1898321090227da190cdaf079e01ac136825303e6241408988a5094227d2181cdaf079d0bfe2df84f108e6202216ec5ad0221094e0f98edb121a07cc6d78edb00d60f3c32b830305ba21b486487250dda094a16ece8d1c6a19944914253a26e23e20f9cdaf00d60f3c0f9806b21060f3c26f87e700d507ce18a812f0cae0cec74580bb0db63214724418581420fac16680d880d705240358185104e04d40a680371412271c1298a270142026c0f981b905b9094e0a4806b030a28246d783cf07a204a451783d7213616b452988ba80d705240c28edb13da13bc515806b1e5222ea035c14909e2289c6d783cf09de320c03582ff202e1c6437f83c70826132c0c2874b014a271c1fc8f630b8a3f3c517406b829213c45138daf079e13bc5158185104e01ac45d874b01ee3c7405280af02e6094c26080b480d705242778a2b030a3b6c03541858292245c504812f1b5e0f3c41384df138e3b4c19080bb216e24f438c82ff117636cc82d85011456125c87c82f903090f5e0a48135029a36bc41383d70e9603844f6808102590f5e1e78149217e0f5c48b81131456226c50443d78292137c5178929138d0f3e50c8149145a0f3c492812f1c56274a1e7c149145a04a400383cf04b6274a1e7c149145a3b6c4fc8129000e0c4432b8e93103a1b9425e8e4b21663d7c0508a468567027415943c182922de2181c2f505e621b418188d6865b0b9c10b42ff85fe29346f08a4f1cd211341f5814501410bfe50a81490cae28a426f82ff12421cfc5258113118a42ac18989d085ff28540a48a290bfa04a41368a4e851f07f40284197857e0a3c0cb4163826a058a0c2c149168e06142e984cf08b20cb46e784010e9502b60a480ad085a28c20c6c005096e0632150c14905fd056e0a4832c814704c40af815b054100b601680a280b71de406c40038006016a1dcc00316050ece0018b748057000c01540578006015a1d7c00308bd0e9e00183ce874b000c218423b800608ea1ccc00308b90dfe001837e813f000c04f438b800616921b9c0030ac104f6001813c86cb000c557435f80062f621adc0030c910d660018b9e86af000c5cb434d8006119216ec00305b90b3e00182ce8697000c49d400b8006002a158c00305610d160018aca8687000c49c434180060d5a19ac00322650cc60019144865f000c60c432580063d32191c00306b10c7e00186f8860f000c72d42fb80063142178c00319890bbe0018c8e85cb000c6a942db800635d216ac0031a210b4e0018c1a85a3000c66042cb800635ca164c0031af10b060018d188573000c58442b7800635fa15ac0031b090a9e0018c22854b000c66342a18006325a14fc00318bd0a660018bae852f000c568428b800631fa028c00300a10a1e0018b50850b000c601428180062a4213fc0031acd09d60018a7284af000c547414d8006053212ac0031aed09460018b06849b000c68a424b800632a211fc00318c908de0018d12846b000c661422f80063232115c003160908a60018adc844b000c5f7422180062b0210dc0031aa9085e0018c0e841b000c5764207800633aa0fdc00317b9079e0018cec83c3000c67841d58006334a0e9c00315cd072e0018b228357000c68041a180062bf20c7c0031af9060e0018d8082ff000c664417d8006355a0bdc003161505de0018d4682e3000c59a415f8006346a0adc20d0221052e001835e829319ec04c41458b5e04420a1c15113720bda0a0c003183904ce0018f4480d3000c03441318006115a094c0030cf9049e0018c931af235fc5f38b088247000c5e440918006014404881218006102208fc1370045046e14f8214822b379c7008c348223000c610410b800607cc1288cd3054a345a083cb87087610cc4b640ff8006307a072c0030072060c28b81fd00d103760018c2481b3000c5bd40c98006401a047c003011d02660018c2681270b3400c406b9e5227b200cc0030bfd005e001824a80130b2c1b940038006051400c4003828a2fcc1128bf30442005c5df800900d6005c0018be88013005c5ff400381322fcc04982290012005c564850320b21dfc8888c2d05560afc1178bd51892150474a86b70d8e000c7de409997e6005c1128f948127005c0a282c880330bbc035801718d63d0c0498f948013051400b801900123e5200cc00900d6005c11291411e8600641128f43228241d404c82a101ba03648a080c881bb08947a1914120ea02641508017028a2e8206cc2251e86450483a8099054201ac00b8209028a2dda04cc06b002e33d46d182091a69024e1a5806b002e01d65f48099177d002600b800900ea29ec017809305e619041c4409380ea44440494099840e2ffa049c01720c205142814081805e02241ff4075802e051483082c880bf017c6cf8d9d0bc234b2035c2cd042d017e6d08d310bba17ac699405b9a2625ac68c4057804205dc22e40298b3a015a004c009002e00a48a780fb05ea39fc02d805f096e04b463d83b3073100a602d91110013016c02f807500d618fc17a900f0012155c0be822917c2421c10d86c305ae0d3429081970c52005c6248c4318662b8c5ff8ac900522f5203ac075010200146d781450286027401080a101b2008c7cc84530f860a5a040c075044208a402d806b0c7e) (q (ReplayFast.packedGroup 6 0xbb40b8403784da1192013c0470c16180430a8057002e0a640918221056203fc013803680af011c02b8d5f089201ac6f3808280af011c02b83e7088e01ac041c22101fe0e4c1694057808e185430581110c02176c8098057071a020c09182b1154603fa024c2090091020e106822904a2074c29a820901dd015e0358de708960b4416583f50b220d5c02b820d03a608e45b786e104121b3202bc5cb0fe609040ea40498a6a0d52023c047077202fc01d8089009205b402b8de7186a3ce4253911b16c5015e1dc8f430222176c1e88019042a015c041824d049608dc38981d48107030c11a82550316081a02bc20d045209440c581d28093011c05f81eb00020242023c6030c1a011c139811100ae0e34041804704e604440428123009208740934049809211ec17780270a7a084435b81f903cd01265f38048810b09cc2ed82350592095429a834704fa1cbc10386b903e6135c1d24057808e09cc0508085008e0ee41bb80d109ce015a068c3b9010a0ddc0238b3904e6180c10885c3020e08ac1af86f6810b00ec1dc4057820e063a023c3b9003209ba022c2d7008a011c1dc805704e60dc40f64057808a378402380990c1a044430185db04de015c0a0838d0142041a02bc057010708a412882b9068e1cb40fc821103a5015e02b82a505e20d1c39786b9043a135c17d405781fe0c04396872f0d7e1ae40b484d700920d7c0f9822e809314d410e8211024e16d414f4047808a176c20886150c1e18140c1817b02fe044415a855d0a6a011c1378049068e09f439681e10d7e3eb4157829502ed012600c838a808f15740bd85db04e608745e083a4808b184404c403d82ea103a01bc0470aba068c7b5403584ea191431d83350002190c322863b006a001410b8037028e0e24110803d1b5e020a01ec03d01423df402b86c3009201141cf8059066206ca041c0010c86191431d8035006e0e2401e80a11fde09ec1108643007a0284112835b04860d6422983a3010500f613982bd044900d60028335027e051c0e78011004200f40b9400189061de4112829900020d6c0d0822106b2009c1f5860b057a08640fd803501fe14ec70e86b70d7a1afc387871117be048c64082a70bca08cc7d587fb1b7100d62418225000208841ac860b057a02741f581a106b61de414c8e1905a600d41c683b507461d34041c2750c760d340028085092a034415940358c16120472f40018906089413a802f000200d40e580c106f6050201ac607005e122480e4001806a0004035808308fe12141f587ee806b00041698779053203fc29d8483044a06d41c6803501421d340b386bd0e223eac15385970bee06dc2d0834c836f17dc13a813f028e26040d9c1411e2e0e8201ac483059a016a000c0ff005e1de414c8483044a0fbc1ed803517e20e341d681fb02820ecc00080c10246072c0b7823b203906ae6f5801680b7016c06441a18ef2209432281a1035608340db823e835706f40d882968343068414581b3035505ce0a68173011a008413980508913151c7f284b51212001407a8080890709cc111448187d6147a0dac299036a03fa23fc14105a60e3c07f447d846e09341c782d485970ae41658393056d0b4611482d107260bc21dcc3bf077201aa23dc2730439115e25b84570929003e34784a70042003c02b407180e201aa23cd06b00d50e161c2806a873313bc07384ab15ee0e6219bc7ab0d160cda23bc4ad00d511d6208842701f911c6079815288db370c03544698066404440241499d9601aa0a1c1490285010e0a4804288cb052465042438292090a20ac149082910960a4842486a305241a842bd82920af222fc149199911760a4884488b3052423a44578292373a22ac14912c111460a487ba889b052441a4273829209ca13dc14904f510ee0a4895c887305244f74431829228da20fc1491469104e0a48a38881305244e44407829228ea202c149141d10060a488be87ff052451f43fd8292258a1fcc14912bd0f860a488bc87af052446043cf829221f21e3c14912b10dfe0a489e086430524505431f829222b218ac14914210c4e0a4880a860b05244dd430382922732151c149139d0a360a4891c850f052448f41fd8292242a0f2c1491481077e0a48a128263181c098406988d6053201fc45b03be379200cc37100d2006406b81e5060900661b880690266083c01f8371205e0a34293862503fa00641f7904e83cb01a41b881e501af053406b831e83cb155403480051ba600fc23580990c7a0dfc7c486351dce188409c81e484a713bc02b40dd8c5e0372067c4ef028e3d0c18f80cf041f037414c82a3050d01a62788069041e01a427782530a1e41d438b801884a7051c19a806904a6383400c425383ae0fb2107c5bf0c1a0262034c06901cb039400b40699bd601a20f9c14904e6083a0ccc3bf00d501e603c806a825f0f2407ece4300d704a40cc806b143603f418989d481fb01ac6d783cf0332286c0f982f705b204bc07e8066825f01ac0cc812f124e36bc1e781f305ee0b640898e6514a107ce09781991db6249a097c1290332286c0358daf062a0f3c09784df0d56231c4ea4199860606640f988af00d6094c6d687250dda1ad44de41638042027428280a502c507ce19081f303322432190c485079e066403581131d6e0c3c2408a16845b08b476e419980d6) (ReplayFast.packedGroup 6 0x174036811709f2031c078818c80db001427c80c701e2053c3a58113015e02944f3842d0169002e0db80e7000a0bd4005874b06520384040400b836e039c03682f5001501b6002805d00da01e403990ed086604e4392869f03c2027c063890f1e1e26fa04fc06d013d078687687250d3e1c7475e843303c2031c18389111e1e27020f0c49f0af20d8c314839b0ada064a096c61504f5039e0db80e7025a13e406380f120e61c6c72581d713ce328c0efc62902a1075e839871b1c9618bc0a8c1291a86001a073c1b7000a13e406380f101ce04b4057c901015e2792073c1b702a2036c07380c7061232fa0a8c4f9036e031c0788151031b0c244d840c7818e009c0eb80db013a00840c641d783ae0c4c11d89450809075e06380270141031e189810d018e1012086c3991946039c277810d01ad031e1898db30e4a1a7c0638321013e0284037806d086626641e340c780ba031c0fe842d016a029c18240c786261d2c08980a5080a36cc392869f015e0c8421681d700ba031a0ebc313015e0c8408984051b661c6c2bb86f10c5e036c2bc809114c902be057874a836f02ec6d7800f036e137c18f8f370e3e1cf438d8e4b0fce0c3c21b866714fe17140eac6550ce906de18f8daf03aa003c08884df15be06da0eac5af0b5a028445841b78bb606dc25484ef0e0a02847ab41b78b5236bc007830d1169061e6d7800e82c709b405d4151896e30ea09dc1f7000d04ae26f87de822f07f4078890081e702841bc40f1801e0b6426f90f3017704a400340af8142027c0258026801f0c5440f80bb12b6045c4f482d9001e22dc17e84b704ae03c4510831d09c6075c489874b1d6e03dc19483fb0256075422b8079015e0d4a078c315001e22dc08b89e905b2044c65189130c520c640798336801f04a40038315022e27a416c80bb01e2003c71c84f714421b9437386d110ee0a0c0d08fdd1fc2036c31482a904c61d34172863d05b5045e05d895b05e60c5408b832d116d045e18a8129000e09b409d8913138640dc7158339097a13143728e4b064e198205dc315017622dc175811712261a5c4e14117862a02ec45b806304ce045c4f48f13014a054418a80bb116e0bac133833c822f0c5405d88b713860bac18b8231030e0aec0db40bb862a099c0cd80bb12261d2c09d8fbb13d2270c0c3812904f6092a05dc31502c61b8c05d8267033604a44e1827b0706045c4f441d7862a0c9c2384163862a058c489903720aa0c520b1c3151d6e04ec1878f6713d10546374869b0189045e17a8c5280cf06cc021c3850389003e0078a1f000e010c489813504da270c5b982030d461b9c087887700ce0d245104067800e13bc5a482dc80870b840788e7b1b5e270a007c4a105c203c40038dad0e3a21dc08b805d004e001c1368437045a1e5c003843704da08b41888317061e1f840b14007801e053c00381510131001e00781d706560bdc18780431b5e001c03384a105c21f1a0edcf1d04f1075e0078edb1b5e001c0078eb700ce128402182f703ae416c39286ed046227120ebc043001e3adc03382f71b5e44b400341b785c203c403182670d3105660358fef036d010e02181e51b5e001c007811300ce128427781df20b638cc38e862910ee12a42bd8e8701b60d844cd870702b20ff417b81530035010e0ef800f029e010c0a8813b05ee0d9488886d48087118c02141078eae11ba007c107001e0a8c0eb871901763b4c0ef41d79b5e001c08384df1ee243b48398db300ce10c423c81e483ab0bf41e641c9839211a2024c5eb0091074e0dd8be683a313741b440e5807603920c8c1c70321003600683ae80ff0e3403f41cf871a0dd2035c3c300d507161dd806a836f0ef403541b586de01aa0d9c44100d506be1d5806a83470eb403541a186d601aa0c5c39d00d505fe2c5806a82fb161c035407780ee01aa0bdc36d00d505de1d4806a82eb0edc0354173876201aa037c06f00d505c6253806a824f0e1c035410f896601aa083cdaf020e019c003800f05ce44e418d810e820f049c04c400f801e36bc003400f850e003c17b810700ce432439286ed046223fa007c00f00ce041e1448098801f36bc083806b050e1ea400390c90e361c942bb86ed001e05e4498400f89de0e040074107850e05c449884ef00ca36bc2548007219210cc173810682e30194243828682d306bc5c581bb18b9059e24784cc82a716340354147889201aa0a1c44500d5049e13b8007024e054416c82f705f20c244ee84990c5e38cc4e24127800e049c17a8216824f054417b814301e6102c26f8e6502a64024511410f86762712083c0c30e3900ae0158110808f0efc0358107021e011c579410f871e0e545784107877e01ac6918af507223482077c3e5213103961f38df681a310fc03540c390ee0e5c783810e8153101c2e38302812737ac02d4091896a01aa042c1d10585002600480a915320cfc5694083986e30e42f08bf480af0fdc03540479a3e0e4c6914045844a08840e080fe804f011c1e08047008a009c1394045808a37ac049404580ae01141e0804680af0a6402381110416078415681110416011c00c81e1077218441e040458032011c30786090771009e0cd81c503ae076c013804502f9011e02b80e507d6011c23980e4808f182c0234057828208840618224808f057c0bd80a3017a)))) (q (q (ReplayFast.packedGroup 6 0x57a007c559008202841bc81af043a003a046c00304aa1794164407f800e07a421b884a80cf014c059405b8bb609ea022c0f900890156288844f021e0e14100404581ea0aca011c5db0781006e14980d8802f050400780a1008a10cc21489d904b20892007c0a1001e005c0118005002e003c00d82b303ba026431e804f841e034c099401b8142003c00b8023004202fc027817f00360e1405b401b8332006c2ca81c700b5013e0508049001e02640a0800703d210dc211841f14aa09b41c2864503322fdc2ca85e917f1008e04c812700e202fc02a8645003701ac0cc81eb02e230d200bc00f05ae012404e80210142008c04c8141002e019c537807f12da10844b4808d00361914027401b8092019c212804b00de07fc43f801b11b102361c2809d0142023203fc01714de050401180a10092019c007809d085a10644b8838500fe0236087825302b201ec08e849480ff01240118141085a02840338425002e003c16b809d00420264322804f009601bc0ff888111ba006e34b807e801f006c0a9801b009202840118141011a25b421b800e811b05040be81e880cf1f1421687c08037006c0334085821e0712033c0170449013e093801317ee050405f8199157a0d3c0298595178604545fc81d31751006e04e801b002601c41ea80be8037013c2a180a100ce006c61a4067809e089c02480a10282066403c8067000e07a421b83c5083e0b9c4644067809e089c04f8049014202640a0810f00ce02b4041c66d065d013e14c809d0a8607c403881390566013c10c805b8242027a027c051019e053410b80d305220a12022c4290866107a01cc127009a01aa019c29b0089005e01980170072008c050805b0866020c12c8451009d020e4a787af08ce254411d87f7128e21e202dc05b04b241444a785c308ce254202dc4550876170c23383f88073008c02480390142016c12c814100ff253c216895280b700e40118049014210940a04039806606ac06440338ef20444011803300720502027c43b08ce0fe411d83cf0fee251a01cc5ed085210cc20e800700720984050896d088625a201cc43b1abe1152019c0330071012627584770a0d00e60c080fe806700cc3bc856d013e00e402d829d028203040e54039842a07ea019c7790ada027c01981410246030425881ca8067164c02440238046066c01c805b00660b3a022c08314c22fec2f68c448067066c3bc80330046191403f4033808a00cc0468bc6807300e4011804f010a1914046c0451d5a2eb2042c03900ff00cc558404f807200cc5588023007201140198645178d01160198045178606c45d24045834a067c5d440398046066c08d40178126005a019c0330046066c6f9835a8067066c7da8023833600cc1128039104a01141e9807f005e013c0b78051011a008c2308faf012101fe6f58039104a089402283d30066021401c8225008a0f4c03f8080808b06a40ce8bb68073030c05a80390066011410a80850101030e0cd83ec816b02d41124039833600cc11280391bf2145406180c7018a070455c40c78a3214540cb40c5979a069c56240c3844a00cc0cd83e9016b048c0d480fe812315ac04f407f8066066c15f81911f6e2092019c09100662fdc5f681c300fe2af2019d0fd03361de40194091812231cc60981a9178d02465fb81ad17d901fe0e490fc806743f40cd80c3037e2aec01981a9178e013c538807b00fe024405a819b018606fc0d48bc71f722aea061d0fd182606f40d28ac5179a013c0ca80330ad2027c0278a7700f601fc0ba80b59bfa03ec7db409f8202186c00340818686002a032c0010131006e0878252801f05f4003400b9b5e003c040800b016a1012005c09f00ca0c840058daf001e1284805871d10ee10b426e801b078e018c27784a91b52266c17480ed01b6030c7ee818b128102d66d7800f00ca0c8400584a120161c7443b801b08360f1a04fc0650642002c6d7800f085a006c1e38063158601941908daf001e10b4005801b02121fdc0878a75009a3b62032c18700161284050905b0e4a1a7c00d83c704be018c04f80650189027e00584a10142416c392869f00360f1c12f827300c604243fb812b086639cc5798007087a0d42032c0a508da0d4200dc0c7003602d4032800704da027c00540b581420c82032c0c70036028403289e5016a0c82063c129018d02d625780b4818f002c00380e1001e36b438f873d0e4a1bb438d8e4b086e099426f8fcd0b8a031c00385af20e2198c18781d4818f03840058007001e36b438f873d086e09947e685c50b5e128406390bb001e002c32a86751dfe0c3c7e581fc81c3001c2d782ff0221031e06380070b5e044407082ff001d0386032837f04c23a7c00540c780ca0dfc00d89e51abe02d6040800e8037002c00d80b5000e09b404fcdaf013d02d605a801b0103020400540b59bc2003a00dc18700361624003856d02a616b42728feb04ba0c1200dcdaf001e41cc38d85771c96077c00d40af8b5a02ea00dc06506fe002c00d81790809019609480651b5e03c2032c007030e137c00584371dba1c7443b871b1c961bf425082ab082a0b8c38384ef095202bc03280db06c206842bd83d9064102be083800a813f3a7c007408182c63a7a039c103065605742018160801706dc0058485001d01b66af8006801706dc073800b09f2) (q (ReplayFast.packedGroup 6 0x2ae00381ce8047008c05d405b80b602ea054c4750175028e05480ba8143042c05d401f803e02ea04fc0070add00de01b80ba80d701ac05d4067800e019c05d409ba1ba02ea02fc00700be02ea02cc00700b202ea028c0bb000e014204bc6910175013e05d8007009d010602080ba812b1d0c05d40939dc202ea047c0bb000e3e8a046cf5f0175022e79b80ba8113001c2c2408784d202ea042c0071c0602ea03ac007087501c600388c880db001c0b54069800e229a030c0070871014e003841e8093001c4254047882e02ea01fc427017500f621580ba807710bc05d4035886e02ea019c435017500be00383e0805b001c437402b84b602ea00ac25d0175004e003889c801b0034008c0070176019c0a2400d817610d408780bb000e10bc21b84350822012420f826d001a05ac00582750022232424e808701be24ac58c8edb13fd004605d8007085e10dc20f826d086a00541c28007083e3f4c271862f103227fa006c0070176104421b8435085e170c0b8801500e2107c00682530476004400988c906ce24ac173869713b100a623082b2804b03dc36f81da8043075c200401d9136002a00dc0070f7d00663fb81730711001e0508007030a006423f801b004609cc0c28019000e0ee40ec81cd000e0f4414c80ff02461514169401b8136006c08c801b030a001c149809e80370614003801d0036027a00ec019000e06140128047003a00840128019000e06141e880a3064a0d1401d82d5000208fc160819b0059009600c8007030a0ee4130802100da00941278302804b06140128261049e10242108140804b0984127802100da0c0c278802100320614012803f086643b4392869f0052014c01d818e805301747794025830a13c40108019079204bc1c28097007e00ec0a54021830a001c0158deb030a099400383ef008e00bc1f88061004201d423e8a6d068a0c941d38025024e19a4045811f07c500960038185010900860c2800700d2000a003c0070c8a0262003c0070042016c003802102a61dec01240218132008400380a1005206140198f43068900ce003843502a600d2012c435011100860508007030a026c01980d8800f0614278803d000e0084050801907e60f2c0fa828e800f00f4012803d000e07d409d4025830a00940508293011d00f601e8098800f001c09d40298a8e00a2044c185031e086c31d813c80ab176c02a40818bb6144203fc5db089d01c62ed807e806b176c01a401f8bb6007a003c131000d00a62ed802880d7176c12140698bb60812033c5db0b7d01862ed816480bf176c22e40598bb64542029c40d000d01462ed851e809f176c7ab40418bb60f7a01fcdc1000d00f63088006807717dc00340258c3a001a010c607000d005e0af81830bde063a004c03f001213ac01080d1028e050c0d1800f002e088c2a8902300a2116c6f8813501720d6a00bc025068200fc004814702ee001c0688143035e062c00b84eb0a1200844eb85d9048e19b416f8669092a136403090310101005e07f8017022100962428009807600fc0d0800504760024002803b007e06d422d818b02ee009415080410f5a0b140108104804b003c1a5803b09de003c23580d68013009401f803b034205ec1798009027e04d40ad8459208e18f4616400980760014007803f02ee068c0c581af0012014c0da81a109de116c01e804f07ea06cc003894104a6053402c8dd303d6123410889810156134c33a8123012a05541b98fa70abe1b0436286c90dc209142e6859117c5013e227826f06b500f60108005128206e40334025807600fc0d081b502f606bc0c581a3001e07b40f8870304de113c012803b09de00fc0d7817700d21942012c4d5026e04fc1a78025007900ee072851d0076011428c805f007e06bc0d18177001e064c0928da7026500ee007805f0076083c02780ea80bf15540724053807e014c0d983e50aa200ec072818908b6017c09f8df080bf017c2a88223007e0f940d781a3001e411c31e81f10001017e1be8223007e06d422d80530366001c1f28551001206bc0d1800f043213bc596805f00d60d3c09b8df080d707ac01b8cd91a5a2be46388cb51a660c2c4ab4053807e068c0c583e5089e183c305803b01de2cb404480b700a62502028c37d00a1017e7b287b10bf20142004c03f035e068c007819b00e200fc0d7818b034605dc007806b001e00fc0bb81a3031606bc02f800f007e068c0d780090336062c0bb800704d60234020405f8336017c30a800900822054046ca8714fa06ec531405f8336017a038c6ef025a05a2035c19b04f6185402fc15700822a5c1ae8a6680830b1c816403f80be0104007803f0a2e02c4191405f8082185404c40419b5e0284288403f807603ca001c08d000617bc2f382b6802f1774153400f8ab201040508379001e087401f8149002e31dc1ad4017843a005a01fc6c30ab201040508379001e008461a8171007e05b402f818b0366080405c405f82fe05c40b68253024e01c4035400f801e028461a855900820de40b8803f02da017c048c03904a5017e02f800f000e087411380a1186a1564020837902e20624361803f02da31dc0c5849504a601640f7863d201a04fc4c084b880bf36bc0078007043a089c050805f00563d940078007044e028404881110bd617b46c88b4318ee02f45894091843a) (ReplayFast.packedGroup 5 0x2bc011803b0492004c040802d021e054c02e80770ca218a432e87530ea21a7439e80cb012602942e281671b8e001a007c00506060f5c000805b004600ec124828d08be0504053802d00ba296a004c0090ea500060058daf00360c0c000800f096e12a41eb8f5507fd003e0078005007e00540408236801f001400580af0142009c32b84e502a61944314865d0ea61a7400781f100ba00ec00a80cc801f0014057800f00fa0442012c4b705fa009471b402d8102054c02b4029815e195c80f90728037002c32b801b20e6001200dc005015e407a00cc01b0d59000601b801902be0004088401b9c96023200cc0af0009004e040805480133a148394005803200141738027042d001600480051b5e01c2004c00500321214008816300920434036800d01ba026411281410c76016c040807900ad001600d8005005a00641848012800b004401a8141001231ec03684df01161c6c2bb8027130e00140228e6e803713e401a814100fe006c07b8025004e39ba00dc01909be022c39286ed09f200d40a0807f02c601cc0348a1d002500666d78053006a006426f80291de90066314862f003601b422d8ca309523f842bd865101d2022400c40298e36392c6fd800a804f004404c80270c8e02b47f086450012038c22d8005056600e40198140804f02643238005013200440108027015a19146d78341000a020403f8057070a013424a80290566027406a807b03ba0cca014c03117a1009e24284b70c8a02040144021801a050200ec0af1861006e04c8005015a36bc3228647003a017c029803b00360ffc31780271b2a00842a880ab011e028c6cc402780be019c16b808100ae00a402e86a507ad008631780530076017c6c5836300860c0c04b8406803736bc00e80ad01321914323805f00ce001400d401d815a02643228647000a009c00e80af00ce008400dc45b1fc215ec074800900360242010c0ad004e0074010803509be446404c8daf05fa02b43228647004e00740578067006a137c00286fd03ae0fe4035809b005200bc1b080ab03a2104a014c07f00ae0e14037811d00521252017c04307ba104a00ec035005e328c00e806c804f00d405681091dba128438d871d0aee21dc013809f08b63f842bd80e901b6006438382f300c1009e01a84a1015e009a00dc01b0221009e41e800a803300bc03a801900c6009c0048ac2815704442a880ab0081019e0338110815b18f404c407d8a9e02142cd85991f1209c403e40578102015a020c5510082023c07e405780fe00241c2805680ab0e1403f4017802e02ea003c0bb000e0152040c007010202ea001c003017501fe05d800700fd))) (q (q (ReplayFast.packedGroup 3 0x20c00b400b8012050400080050056021c01f803d02a6254a004c001000a02bc0888009010a166c047801300fe103c0528081021e058c20880110016015c02e80270ca218a40658efb02a1002e00280af022202040a980648013001405781110a8e153c040810f004e1942003c041008500060008007001203dc3a5805b07f6012c0128f728013001c004800f090a002c00d8ed30519003e0028019001500260028007090a002c0148302800f36bc01080050002016c0408153004600b40f1810f0ca218a400384dd001602bc32b80090cb9001e002803b089a0c0c04a8407001e0504002800100b6009c005865709ca) (ReplayFast.packedGroup 2 0x7c1af4001800a000c00480af022201440088007001a063c11b821300020ee4852820706be08d4336823d04fd00060028001001a02bc088800306c2154400e8b3d009d001e0028009015e0444005803f007a011c087800713b5002e0028003001202bc0888011044608da001c00100120924013800b0006)) (q (ReplayFast.packedGroup 1 0x164047859b000e009c005818f046e086c31d821f0279002e002803d008e02a44ed4007800a02bc088800100b216742a3808f0006002401d8281046e) (ReplayFast.packedGroup 0 0x1b5e001400880af0222002400180010a8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22602 : (runProg 6 (evenMask 217) (s22602,get4 s22602 0) p22602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1303 := (m.lowC 24 1 [25, 26, 28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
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
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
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
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h78 h80 h87 h90 h93 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s22602 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4492,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1093 u93 93),Z5683,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2029,(R (R Z7343 u16 16) u80 80),Z2029,Z2029⟩,Z2874⟩,⟨⟨Z191,Z4947,Z191,Z191⟩,⟨(R u26 Z1255 26),(R Z6346 u64 64),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2222 43),Z7447,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u107 Z556 107),(R Z5247 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,(R Z6847 u64 64),Z1477,Z1477⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7643 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3684⟩,⟨⟨(R Z933 u90 90),(R Z5426 u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u43 Z1789 43),Z7236,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2665 124),(R (R Z7790 u30 30) u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4536 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1135 70),(R Z5738 u93 93),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u8 Z2058 8),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R Z4975 u87 87),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u26 Z1323 26),Z6734,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2249 43),(R Z7488 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3401⟩,⟨⟨Z607,Z5278,Z607,Z607⟩,⟨Z1586,(R (R Z7058 u16 16) u80 80),Z1586,Z1586⟩,⟨(R u113 Z2512 113),Z7668,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3762⟩,⟨⟨Z992,Z5468,Z992,Z992⟩,⟨Z1867,(R Z7289 u64 64),Z1867,Z1867⟩,⟨(R u113 Z2719 113),(R Z7850 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4604,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1161,Z5775,Z1161,Z1161⟩,⟨Z2081,(R (R Z7390 u16 16) u80 80),Z2081,Z2081⟩,(R u124 Z3094 124)⟩,⟨⟨(R u8 Z363 8),Z5016,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1389,(R (R (R Z6770 u16 16) u30 30) u80 80),Z1389,Z1389⟩,⟨(R u45 Z2309 45),(R Z7532 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3500⟩,⟨⟨(R u78 Z703 78),Z5320,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1653,Z7164,Z1653,Z1653⟩,⟨(R u49 Z2529 49),(R Z7697 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3831⟩,⟨⟨Z1008,(R (R Z5536 u87 87) u93 93),Z1008,Z1008⟩,⟨Z1887,(R (R Z7307 u16 16) u80 80),Z1887,Z1887⟩,(R Z2785 u126 126),Z4282⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4694,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u8 Z1215 8),Z5970,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7423,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩,⟨⟨(R u78 Z486 78),(R Z5208 u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1419,Z6801,Z1419,Z1419⟩,⟨(R u45 Z2334 45),Z7584,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3613⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5377,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1731,Z7189,Z1731,Z1731⟩,⟨(R u113 Z2602 113),(R Z7762 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4062⟩,⟨⟨Z1031,(R Z5653 u93 93),Z1031,Z1031⟩,⟨(R u70 Z1976 70),(R (R Z7327 u16 16) u80 80),(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2844,(R (R Z4378 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1099,(R Z5708 u93 93),Z1099,Z1099⟩,⟨(R Z2043 u111 111),(R (R Z7349 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2879⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4956,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R Z1303 u90 90) u93 93),Z6478,(R (R Z1303 u90 90) u93 93),(R (R Z1303 u90 90) u93 93)⟩,⟨(R u107 Z2226 107),(R Z7452 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3322⟩,⟨⟨Z565,Z5254,Z565,Z565⟩,⟨(R Z1490 u30 30),(R Z6853 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R (R Z2484 u80 80) u111 111),Z7648,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3710⟩,⟨⟨Z957,Z5448,Z957,Z957⟩,⟨(R u107 Z1827 107),Z7242,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2672 124),(R Z7817 u64 64),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4556,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u70 Z1141 70),Z5754,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u8 Z2062 8),(R (R Z7373 u16 16) u80 80),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2946⟩,⟨⟨(R u8 Z309 8),Z4997,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R u26 Z1333 26) u30 30),Z6738,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7503 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3439⟩,⟨⟨Z615,Z5286,Z615,Z615⟩,⟨(R u127 Z1608 127),(R (R Z7064 u16 16) u80 80),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2516 113),Z7678,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3773⟩,⟨⟨Z996,Z5476,Z996,Z996⟩,⟨Z1874,(R (R Z7295 u16 16) u80 80),Z1874,Z1874⟩,Z2734,Z4238⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4628,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,Z5792,Z1201,Z1201⟩,⟨Z2092,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2092,Z2092⟩,(R u124 Z3098 124)⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z5031,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1397,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1397,Z1397⟩,⟨(R u109 Z2314 109),(R (R Z7538 u30 30) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3519⟩,⟨⟨(R u78 Z716 78),(R (R Z5329 u87 87) u93 93),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1660,(R (R Z7175 u16 16) u80 80),Z1660,Z1660⟩,⟨(R u113 Z2550 113),Z7706,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3873⟩,⟨⟨Z1018,(R Z5544 u87 87),Z1018,Z1018⟩,⟨(R u109 Z1918 109),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2808 u63 63),Z4298⟩⟩,⟨⟨⟨Z161,Z4922,Z161,Z161⟩,⟨Z1219,(R (R Z6170 u16 16) u80 80),Z1219,Z1219⟩,⟨Z2178,Z7428,Z2178,Z2178⟩,(R u127 Z3239 127)⟩,⟨⟨(R u78 Z503 78),Z5213,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1427 26),Z6810,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2357 109),(R Z7596 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5390,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,(R Z7193 u30 30),Z1756,Z1756⟩,⟨(R u113 Z2614 113),(R Z7772 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4076⟩,⟨⟨Z1037,(R Z5658 u93 93),Z1037,Z1037⟩,⟨(R u70 Z1984 70),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u70 Z1984 70),(R u70 Z1984 70)⟩,Z2852,(R Z4392 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4520 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1124 70),(R Z5712 u93 93),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2049,(R (R Z7355 u16 16) u80 80),Z2049,Z2049⟩,Z2884⟩,⟨⟨(R u65 Z232 65),Z4960,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1309 26),(R Z6578 u30 30),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2234 107),(R Z7457 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3337⟩,⟨⟨(R Z587 u16 16),(R Z5262 u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1573,(R Z6873 u64 64),Z1573,Z1573⟩,⟨(R u49 Z2495 49),(R Z7653 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3733⟩,⟨⟨(R Z983 u87 87),(R Z5455 u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1850,Z7251,Z1850,Z1850⟩,⟨(R u49 Z2682 49),(R Z7836 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4566,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1151,Z5761,Z1151,Z1151⟩,⟨Z2066,(R (R Z7381 u16 16) u80 80),Z2066,Z2066⟩,(R u124 Z2975 124)⟩,⟨⟨Z344,(R Z5004 u93 93),Z344,Z344⟩,⟨Z1366,Z6746,Z1366,Z1366⟩,⟨(R u107 Z2275 107),Z7508,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3464⟩,⟨⟨(R u45 Z637 45),Z5299,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1630,Z7101,Z1630,Z1630⟩,⟨(R u113 Z2520 113),(R Z7684 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3799⟩,⟨⟨Z1000,(R (R Z5521 u87 87) u93 93),Z1000,Z1000⟩,⟨Z1878,(R (R Z7299 u16 16) u80 80),Z1878,Z1878⟩,Z2750,(R Z4260 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4652,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1205,Z5803,Z1205,Z1205⟩,⟨(R Z2100 u72 72),(R Z7402 u30 30),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨(R u65 Z434 65),Z5193,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1410 u123 123),(R Z6784 u30 30),(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨(R u109 Z2324 109),Z7568,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3564⟩,⟨⟨(R Z746 u16 16),(R Z5334 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1669,(R (R (R Z7179 u16 16) u30 30) u80 80),Z1669,Z1669⟩,⟨(R u113 Z2554 113),(R Z7733 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3877⟩,⟨⟨Z1023,(R Z5552 u87 87),Z1023,Z1023⟩,⟨Z1943,(R (R Z7317 u16 16) u80 80),Z1943,Z1943⟩,(R u127 Z2818 127),Z4330⟩⟩,⟨⟨⟨Z177,Z4931,Z177,Z177⟩,⟨Z1245,(R (R Z6254 u16 16) u80 80),Z1245,Z1245⟩,⟨Z2204,(R Z7433 u64 64),Z2204,Z2204⟩,(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨⟨(R u43 Z522 43),Z5218,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1447,Z6822,Z1447,Z1447⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7604 u30 30) u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5398,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,(R Z7201 u64 64),Z1774,Z1774⟩,⟨(R Z2650 u60 60),(R Z7777 u30 30),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z4084⟩,⟨⟨Z1041,Z5666,Z1041,Z1041⟩,⟨(R u70 Z1989 70),(R (R Z7335 u16 16) u80 80),(R u70 Z1989 70),(R u70 Z1989 70)⟩,(R Z2864 u64 64),(R Z4406 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4528 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u70 Z1131 70),(R Z5720 u93 93),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u8 Z2053 8),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2888⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4969 u87 87),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u26 Z1316 26),Z6690,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2243 43),(R Z7467 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3392⟩,⟨⟨(R Z591 u16 16),Z5269,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1578,(R (R Z7054 u16 16) u80 80),Z1578,Z1578⟩,⟨(R u113 Z2508 113),(R Z7657 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3758⟩,⟨⟨(R Z988 u87 87),Z5464,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1862,(R Z7263 u30 30),Z1862,Z1862⟩,⟨(R u113 Z2712 113),Z7840,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4214⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4574,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1155,Z5768,Z1155,Z1155⟩,⟨Z2076,(R (R Z7385 u16 16) u80 80),Z2076,Z2076⟩,(R u43 Z3019 43)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z5008 u93 93),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1383,(R (R Z6765 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u45 Z2299 45),Z7514,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3489⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5316 u93 93),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z7155,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2525 49),Z7689,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3818⟩,⟨⟨Z1004,(R Z5528 u87 87),Z1004,Z1004⟩,⟨Z1882,(R (R Z7303 u16 16) u80 80),Z1882,Z1882⟩,Z2776,(R Z4272 u93 93)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4675,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1209 8),Z5824,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7411,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨Z455,Z5200,Z455,Z455⟩,⟨(R u26 Z1414 26),Z6794,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7577 u64 64),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3572⟩,⟨⟨Z750,(R Z5363 u93 93),Z750,Z750⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7183 u16 16) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7747 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3955⟩,⟨⟨Z1027,(R Z5561 u87 87),Z1027,Z1027⟩,⟨Z1964,(R (R Z7321 u16 16) u80 80),Z1964,Z1964⟩,(R Z2836 u87 87),Z4350⟩⟩,⟨⟨⟨Z187,(R Z4938 u87 87),Z187,Z187⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z6278 u16 16) u80 80),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u43 Z2213 43),Z7440,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u107 Z547 107),(R Z5226 u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u124 Z1457 124),(R Z6828 u64 64),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2435,Z7635,Z2435,Z2435⟩,Z3649⟩,⟨⟨Z906,(R (R Z5420 u87 87) u93 93),Z906,Z906⟩,⟨Z1780,Z7227,Z1780,Z1780⟩,⟨(R Z2654 u60 60),(R Z7784 u30 30),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z4092⟩,⟨⟨Z1065,Z5675,Z1065,Z1065⟩,⟨Z2020,(R (R Z7339 u16 16) u80 80),Z2020,Z2020⟩,Z2869,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4494,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5693,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2032,(R (R (R Z7344 u16 16) u30 30) u80 80),Z2032,Z2032⟩,Z2875⟩,⟨⟨(R Z192 u72 72),(R Z4952 u87 87),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1270,Z6454,Z1270,Z1270⟩,⟨(R u43 Z2223 43),Z7448,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u107 Z557 107),Z5248,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1487 u30 30),(R Z6849 u30 30),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7644,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3686⟩,⟨⟨(R Z934 u90 90),(R Z5427 u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1807,(R Z7237 u64 64),Z1807,Z1807⟩,⟨(R u124 Z2668 124),(R (R Z7793 u30 30) u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4538 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u70 Z1137 70),(R Z5739 u93 93),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u8 Z2059 8),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R Z4991 u93 93),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u26 Z1327 26),Z6735,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2251 43),Z7490,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3432⟩,⟨⟨(R Z612 u80 80),Z5279,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1589,(R (R (R Z7059 u16 16) u30 30) u80 80),Z1589,Z1589⟩,⟨(R u113 Z2513 113),Z7673,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3763⟩,⟨⟨Z993,Z5469,Z993,Z993⟩,⟨Z1869,(R Z7292 u64 64),Z1869,Z1869⟩,⟨(R u113 Z2720 113),(R Z7851 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4232⟩⟩,⟨⟨⟨Z88,Z4608,Z88,Z88⟩,⟨Z1162,Z5779,Z1162,Z1162⟩,⟨Z2083,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2083,Z2083⟩,(R u124 Z3095 124)⟩,⟨⟨(R u8 Z372 8),Z5017,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1391,(R (R Z6773 u16 16) u80 80),Z1391,Z1391⟩,⟨(R u45 Z2310 45),(R Z7533 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3501⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z5321,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1655,(R Z7166 u64 64),Z1655,Z1655⟩,⟨(R u49 Z2530 49),(R Z7701 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3861⟩,⟨⟨Z1009,(R (R Z5537 u87 87) u93 93),Z1009,Z1009⟩,⟨Z1888,(R (R Z7308 u16 16) u80 80),Z1888,Z1888⟩,(R Z2786 u126 126),Z4288⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4695,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1216,Z5982,Z1216,Z1216⟩,⟨Z2155,Z7424,Z2155,Z2155⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨(R u78 Z492 78),Z5210,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1421,(R Z6805 u64 64),Z1421,Z1421⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7587 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3614⟩,⟨⟨(R Z776 u111 111),Z5378,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1742,Z7190,Z1742,Z1742⟩,⟨(R u113 Z2604 113),(R Z7765 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4064⟩,⟨⟨Z1032,(R Z5654 u93 93),Z1032,Z1032⟩,⟨(R u70 Z1979 70),(R (R Z7328 u16 16) u80 80),(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2846,(R (R Z4380 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4514 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1102,(R Z5709 u93 93),Z1102,Z1102⟩,⟨(R Z2044 u111 111),(R (R Z7351 u16 16) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2880⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4957,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1304 u90 90),Z6482,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2228 107),(R Z7453 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3325⟩,⟨⟨Z573,(R Z5258 u93 93),Z573,Z573⟩,⟨(R u78 Z1559 78),(R (R Z6855 u30 30) u64 64),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R Z2485 u80 80) u111 111),Z7650,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3713⟩,⟨⟨Z959,Z5449,Z959,Z959⟩,⟨Z1833,Z7246,Z1833,Z1833⟩,⟨Z2673,Z7821,Z2673,Z2673⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4558,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1143,Z5755,Z1143,Z1143⟩,⟨Z2063,(R (R Z7375 u16 16) u80 80),Z2063,Z2063⟩,(R u62 (R u26 Z2953 26) 62)⟩,⟨⟨(R u8 Z310 8),Z4998,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1360,Z6740,Z1360,Z1360⟩,⟨(R u107 Z2272 107),Z7504,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3460⟩,⟨⟨(R Z616 u80 80),Z5287,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u127 Z1617 127),(R (R Z7065 u16 16) u80 80),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2517 113),Z7679,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3774⟩,⟨⟨Z997,Z5488,Z997,Z997⟩,⟨Z1875,(R (R Z7296 u16 16) u80 80),Z1875,Z1875⟩,(R u62 Z2736 62),Z4254⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4630,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1202,Z5796,Z1202,Z1202⟩,⟨(R Z2097 u72 72),(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u124 (R Z3099 u123 123) 124)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5032,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1403,Z6779,Z1403,Z1403⟩,⟨(R u109 Z2316 109),Z7552,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3521⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z5330 u87 87),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1662,(R (R Z7176 u16 16) u80 80),Z1662,Z1662⟩,⟨(R u113 Z2551 113),(R Z7711 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3874⟩,⟨⟨Z1020,(R Z5545 u87 87),Z1020,Z1020⟩,⟨(R u109 Z1924 109),(R (R Z7314 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2810,(R Z4316 u87 87)⟩⟩,⟨⟨⟨Z165,Z4927,Z165,Z165⟩,⟨(R u8 Z1220 8),(R (R Z6234 u16 16) u80 80),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2201,Z7429,Z2201,Z2201⟩,(R u127 Z3241 127)⟩,⟨⟨(R Z509 u90 90),Z5214,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1430,Z6819,Z1430,Z1430⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7599 u30 30),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5391,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1768,Z7196,Z1768,Z1768⟩,⟨(R u113 Z2617 113),(R Z7774 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4078 u93 93)⟩,⟨⟨Z1038,(R Z5659 u93 93),Z1038,Z1038⟩,⟨(R u70 Z1985 70),(R (R Z7332 u16 16) u80 80),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2853,(R Z4400 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4522 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1125,(R Z5713 u93 93),Z1125,Z1125⟩,⟨Z2050,(R (R Z7357 u16 16) u80 80),Z2050,Z2050⟩,Z2885⟩,⟨⟨(R u65 Z233 65),Z4961,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1310 26),Z6674,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2239 107),(R Z7458 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3339⟩,⟨⟨(R Z588 u16 16),(R Z5263 u93 93),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1574,(R Z6877 u64 64),Z1574,Z1574⟩,⟨(R u49 Z2505 49),(R Z7654 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3735⟩,⟨⟨(R Z984 u87 87),(R Z5456 u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1853,Z7255,Z1853,Z1853⟩,⟨(R u49 Z2688 49),Z7837,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4568,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1152,Z5762,Z1152,Z1152⟩,⟨(R u8 Z2067 8),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u124 Z2986 124)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z5005 u93 93),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1371,(R (R Z6748 u16 16) u80 80),Z1371,Z1371⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7510,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3465⟩,⟨⟨(R u45 Z638 45),Z5303,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R (R Z1646 u16 16) u30 30),Z7110,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2521 113),(R Z7686 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3800⟩,⟨⟨Z1001,(R Z5522 u87 87),Z1001,Z1001⟩,⟨Z1879,(R (R Z7300 u16 16) u80 80),Z1879,Z1879⟩,(R u62 Z2754 62),Z4266⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4656,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1206,Z5807,Z1206,Z1206⟩,⟨(R Z2101 u72 72),Z7405,(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨(R u65 Z440 65),(R Z5197 u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1411 u123 123),Z6788,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u109 Z2325 109),(R Z7569 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3566⟩,⟨⟨(R Z747 u16 16),(R Z5335 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1673,(R (R Z7180 u16 16) u80 80),Z1673,Z1673⟩,⟨(R u113 Z2555 113),(R Z7734 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3878⟩,⟨⟨Z1024,(R Z5554 u87 87),Z1024,Z1024⟩,⟨Z1949,(R (R Z7318 u16 16) u80 80),Z1949,Z1949⟩,(R u127 Z2821 127),Z4332⟩⟩,⟨⟨⟨Z181,Z4932,Z181,Z181⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R (R Z6258 u16 16) u30 30) u80 80),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2205,Z7434,Z2205,Z2205⟩,(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨⟨(R u43 Z531 43),(R Z5223 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u124 Z1448 124),Z6823,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7629 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5404,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,Z7215,Z1775,Z1775⟩,⟨Z2651,(R Z7779 u30 30),Z2651,Z2651⟩,Z4086⟩,⟨⟨Z1044,Z5667,Z1044,Z1044⟩,⟨Z1990,(R (R Z7336 u16 16) u80 80),Z1990,Z1990⟩,(R Z2865 u64 64),(R Z4408 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4530 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1132,(R Z5721 u93 93),Z1132,Z1132⟩,⟨Z2054,(R (R (R Z7363 u16 16) u30 30) u80 80),Z2054,Z2054⟩,Z2889⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4970 u87 87),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u26 Z1317 26),(R Z6710 u64 64),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2244 43),Z7474,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3395⟩,⟨⟨Z594,Z5271,Z594,Z594⟩,⟨Z1580,(R (R Z7055 u16 16) u80 80),Z1580,Z1580⟩,⟨(R u113 Z2509 113),(R (R Z7659 u30 30) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3759⟩,⟨⟨Z989,Z5465,Z989,Z989⟩,⟨Z1863,(R (R Z7264 u30 30) u64 64),Z1863,Z1863⟩,⟨(R u113 Z2713 113),Z7843,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4216⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4576,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1156,Z5769,Z1156,Z1156⟩,⟨Z2077,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2077,Z2077⟩,(R u124 Z3089 124)⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z5012,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1385,(R (R Z6766 u16 16) u80 80),Z1385,Z1385⟩,⟨(R u45 Z2300 45),(R Z7521 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3495⟩,⟨⟨(R u109 Z657 109),Z5317,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1650 u16 16) u64 64),Z7158,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z7691,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3825⟩,⟨⟨Z1005,(R (R Z5532 u87 87) u93 93),Z1005,Z1005⟩,⟨Z1884,(R (R Z7304 u16 16) u80 80),Z1884,Z1884⟩,(R Z2781 u126 126),Z4274⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4676,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1210,Z5828,Z1210,Z1210⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7412,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z459,Z5202,Z459,Z459⟩,⟨(R u26 Z1415 26),Z6796,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2330 45),Z7578,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3589⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z5368 u93 93),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7184 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2576 49),Z7754,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4054⟩,⟨⟨Z1028,(R Z5567 u87 87),Z1028,Z1028⟩,⟨(R Z1965 u6 6),(R (R Z7322 u16 16) u80 80),(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z2840,Z4352⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4941 u93 93),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R (R Z6290 u16 16) u64 64) u80 80),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2214 43),Z7442,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R u107 Z548 107),(R Z5229 u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u124 Z1458 124),(R Z6838 u64 64),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2456 u64 64),Z7639,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3654⟩,⟨⟨(R Z930 u90 90),(R Z5421 u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1781,Z7228,Z1781,Z1781⟩,⟨(R u124 Z2659 124),(R Z7785 u30 30),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z4096⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5676,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2021,(R (R Z7340 u16 16) u80 80),Z2021,Z2021⟩,Z2870,Z4476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4496,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,Z5694,Z1095,Z1095⟩,⟨Z2034,(R (R Z7347 u16 16) u80 80),Z2034,Z2034⟩,Z2876⟩,⟨⟨(R Z193 u72 72),Z4954,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z6458 u30 30),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2224 43),Z7449,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u107 Z558 107),Z5249,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1488 u30 30),(R Z6850 u30 30),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R Z2482 u111 111),Z7646,(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3688⟩,⟨⟨Z936,(R Z5443 u93 93),Z936,Z936⟩,⟨(R u107 Z1815 107),Z7238,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2669 124),(R (R Z7795 u30 30) u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z4106⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4540 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u70 Z1138 70),(R Z5743 u93 93),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2060,(R (R (R Z7368 u16 16) u30 30) u80 80),Z2060,Z2060⟩,(R u113 Z2937 113)⟩,⟨⟨Z300,Z4993,Z300,Z300⟩,⟨(R (R u26 Z1328 26) u30 30),Z6736,(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u107 Z2269 107),Z7501,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3433⟩,⟨⟨(R Z613 u80 80),Z5280,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1604,(R (R Z7062 u16 16) u80 80),Z1604,Z1604⟩,⟨(R u113 Z2514 113),Z7674,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3764⟩,⟨⟨Z994,Z5473,Z994,Z994⟩,⟨Z1870,(R (R Z7293 u16 16) u80 80),Z1870,Z1870⟩,(R u113 Z2725 113),Z4234⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4624,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1164,Z5790,Z1164,Z1164⟩,⟨Z2086,(R (R Z7392 u16 16) u80 80),Z2086,Z2086⟩,(R u124 Z3096 124)⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z5022,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1392,(R (R Z6774 u16 16) u80 80),Z1392,Z1392⟩,⟨(R u45 Z2311 45),(R Z7534 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3506⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z5322,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1656,(R (R Z7173 u16 16) u80 80),Z1656,Z1656⟩,⟨(R u49 Z2532 49),(R Z7703 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3866⟩,⟨⟨Z1016,(R (R Z5538 u87 87) u93 93),Z1016,Z1016⟩,⟨Z1889,(R (R Z7309 u16 16) u80 80),Z1889,Z1889⟩,Z2787,Z4294⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4696,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u8 Z1217 8),Z6010,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2175,(R Z7425 u30 30),Z2175,Z2175⟩,(R u62 (R Z3183 u30 30) 62)⟩,⟨⟨(R u78 Z496 78),(R Z5211 u93 93),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1424 26),Z6806,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7588 u30 30),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3615⟩,⟨⟨Z830,Z5382,Z830,Z830⟩,⟨Z1754,Z7191,Z1754,Z1754⟩,⟨(R u113 Z2605 113),(R Z7768 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4068 u87 87)⟩,⟨⟨Z1033,(R Z5655 u93 93),Z1033,Z1033⟩,⟨Z1981,(R (R Z7329 u16 16) u80 80),Z1981,Z1981⟩,Z2847,(R Z4382 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4516 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R Z5710 u93 93),Z1108,Z1108⟩,⟨(R Z2046 u111 111),(R (R (R Z7352 u16 16) u64 64) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2881⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4958,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z6530 u64 64),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2230 107),(R Z7455 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3327⟩,⟨⟨Z579,(R Z5259 u93 93),Z579,Z579⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R Z6862 u64 64),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z7651 u64 64),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3715⟩,⟨⟨Z960,Z5450,Z960,Z960⟩,⟨Z1837,(R Z7247 u64 64),Z1837,Z1837⟩,⟨(R u124 Z2674 124),Z7833,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4560,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1149,Z5756,Z1149,Z1149⟩,⟨(R u8 Z2064 8),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u62 (R u26 Z2964 26) 62)⟩,⟨⟨Z320,(R Z5002 u93 93),Z320,Z320⟩,⟨Z1361,Z6742,Z1361,Z1361⟩,⟨(R u107 Z2273 107),Z7506,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3462⟩,⟨⟨(R Z617 u80 80),Z5293,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R (R Z7067 u16 16) u64 64) u80 80),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2518 113),(R Z7681 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3793⟩,⟨⟨Z998,Z5494,Z998,Z998⟩,⟨Z1876,(R (R Z7297 u16 16) u80 80),Z1876,Z1876⟩,(R u62 Z2748 62),Z4256⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1203,Z5797,Z1203,Z1203⟩,⟨(R Z2098 u72 72),Z7399,(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u124 (R Z3100 u123 123) 124)⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z5042,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R Z1408 u123 123),Z6781,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R u109 Z2322 109),(R Z7560 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3525⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5331 u87 87),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1664,(R (R Z7177 u16 16) u80 80),Z1664,Z1664⟩,⟨(R u113 Z2552 113),(R Z7729 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3875⟩,⟨⟨Z1021,(R Z5546 u87 87),Z1021,Z1021⟩,⟨(R u109 Z1931 109),(R (R Z7315 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2813 u63 63),(R Z4326 u93 93)⟩⟩,⟨⟨⟨Z175,Z4928,Z175,Z175⟩,⟨(R u8 Z1221 8),(R (R Z6242 u16 16) u80 80),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2202,Z7430,Z2202,Z2202⟩,(R u127 Z3246 127)⟩,⟨⟨Z512,Z5216,Z512,Z512⟩,⟨Z1445,(R Z6820 u30 30),Z1445,Z1445⟩,⟨(R u109 Z2360 109),(R Z7600 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5392,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,Z7198,Z1771,Z1771⟩,⟨Z2628,(R (R Z7775 u30 30) u64 64),Z2628,Z2628⟩,(R Z4080 u93 93)⟩,⟨⟨Z1039,Z5663,Z1039,Z1039⟩,⟨(R u70 Z1987 70),(R (R Z7333 u16 16) u80 80),(R u70 Z1987 70),(R u70 Z1987 70)⟩,Z2856,(R Z4402 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4524 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1127 70),(R Z5718 u93 93),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2051,(R (R Z7360 u16 16) u80 80),Z2051,Z2051⟩,Z2886⟩,⟨⟨(R u65 Z237 65),Z4962,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1311 26),Z6678,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),(R Z7459 u30 30),(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,Z3357⟩,⟨⟨Z589,(R Z5264 u93 93),Z589,Z589⟩,⟨Z1575,(R Z6880 u64 64),Z1575,Z1575⟩,⟨(R u113 Z2506 113),(R Z7655 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3739⟩,⟨⟨(R Z985 u87 87),(R Z5458 u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1856,(R Z7256 u64 64),Z1856,Z1856⟩,⟨(R u49 Z2694 49),Z7838,(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z4210 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4570,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1153,Z5763,Z1153,Z1153⟩,⟨(R u8 Z2068 8),(R (R Z7383 u16 16) u80 80),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R Z348 u72 72),(R Z5006 u93 93),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1381,Z6752,Z1381,Z1381⟩,⟨(R u107 Z2277 107),(R Z7511 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3467⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5313 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z7144 u30 30) u64 64),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2523 49),(R Z7687 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3811⟩,⟨⟨Z1002,(R Z5523 u87 87),Z1002,Z1002⟩,⟨Z1880,(R (R Z7301 u16 16) u80 80),Z1880,Z1880⟩,Z2757,Z4268⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4673,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1207 8),Z5818,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7406,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3105⟩,⟨⟨(R u65 Z446 65),Z5198,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1412 u123 123),(R Z6792 u64 64),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u109 Z2326 109),Z7570,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3569⟩,⟨⟨(R Z748 u16 16),(R Z5336 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1674 u80 80),(R (R Z7181 u16 16) u80 80),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2556 113),(R Z7735 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3879⟩,⟨⟨Z1025,(R Z5555 u87 87),Z1025,Z1025⟩,⟨Z1955,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1955,Z1955⟩,(R u127 Z2827 127),Z4346⟩⟩,⟨⟨⟨Z182,Z4933,Z182,Z182⟩,⟨(R Z1249 u87 87),(R (R Z6270 u16 16) u80 80),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2206,(R Z7435 u30 30),Z2206,Z2206⟩,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨(R u107 Z542 107),(R (R Z5224 u87 87) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u124 Z1449 124),Z6824,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7632 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3639⟩,⟨⟨Z883,Z5408,Z883,Z883⟩,⟨Z1778,Z7223,Z1778,Z1778⟩,⟨(R Z2652 u60 60),(R (R Z7781 u30 30) u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z4088⟩,⟨⟨Z1045,Z5668,Z1045,Z1045⟩,⟨Z1996,(R (R Z7337 u16 16) u80 80),Z1996,Z1996⟩,(R Z2866 u64 64),(R Z4470 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4532 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u70 Z1133 70),(R Z5726 u93 93),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u8 Z2056 8),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2890⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4971 u87 87),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u26 Z1321 26),(R (R Z6732 u16 16) u80 80),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2246 43),(R Z7482 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3397⟩,⟨⟨Z599,Z5272,Z599,Z599⟩,⟨Z1583,(R (R Z7056 u16 16) u80 80),Z1583,Z1583⟩,⟨(R u113 Z2510 113),(R Z7666 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3760⟩,⟨⟨Z990,Z5466,Z990,Z990⟩,⟨Z1864,(R Z7271 u64 64),Z1864,Z1864⟩,⟨(R u113 Z2714 113),(R Z7845 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1159,Z5770,Z1159,Z1159⟩,⟨Z2078,(R (R Z7388 u16 16) u80 80),Z2078,Z2078⟩,(R u124 Z3091 124)⟩,⟨⟨(R u8 Z359 8),Z5013,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1387,(R (R Z6767 u16 16) u80 80),Z1387,Z1387⟩,⟨(R u45 Z2301 45),(R Z7522 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3496⟩,⟨⟨(R u109 Z659 109),Z5318,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z7159,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2527 49),Z7695,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3829⟩,⟨⟨Z1006,(R (R Z5533 u87 87) u93 93),Z1006,Z1006⟩,⟨Z1885,(R (R Z7305 u16 16) u80 80),Z1885,Z1885⟩,(R Z2782 u126 126),Z4276⟩⟩,⟨⟨⟨Z141,Z4680,Z141,Z141⟩,⟨(R u8 Z1211 8),Z5843,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7413,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z463,Z5203,Z463,Z463⟩,⟨(R u26 Z1416 26),(R Z6797 u30 30),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2331 45),(R Z7579 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3591⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5374,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7186 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),Z7755,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4056⟩,⟨⟨Z1029,(R Z5573 u87 87),Z1029,Z1029⟩,⟨(R Z1967 u6 6),(R (R (R Z7323 u16 16) u30 30) u80 80),(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2841,(R Z4374 u87 87)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4942,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1253 u72 72),Z6302,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u43 Z2216 43),(R Z7443 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u107 Z551 107),(R Z5230 u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 Z1459 124),(R Z6839 u30 30),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R Z2457 u16 16),Z7641,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3672⟩,⟨⟨(R Z931 u90 90),(R Z5423 u87 87),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1782,(R Z7229 u30 30),Z1782,Z1782⟩,⟨(R u124 Z2662 124),(R (R Z7786 u30 30) u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z4098⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z5681,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2022,(R (R Z7341 u16 16) u80 80),Z2022,Z2022⟩,Z2872,Z4480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4498,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1096,Z5698,Z1096,Z1096⟩,⟨Z2035,(R (R Z7348 u16 16) u80 80),Z2035,Z2035⟩,Z2877⟩,⟨⟨(R u1 Z206 1),(R Z4955 u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1302 u90 90) u93 93),Z6474,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2225 43),Z7451,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3317⟩,⟨⟨Z559,Z5253,Z559,Z559⟩,⟨(R Z1489 u30 30),(R Z6851 u30 30),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R (R Z2483 u80 80) u111 111),Z7647,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3708⟩,⟨⟨Z941,Z5444,Z941,Z941⟩,⟨(R u107 Z1819 107),(R Z7239 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2671 124),(R (R Z7796 u30 30) u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z4108⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4554,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u70 Z1140 70),Z5753,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2061,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z2061,Z2061⟩,(R Z2942 u123 123)⟩,⟨⟨(R u8 Z308 8),Z4994,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R u26 Z1330 26) u30 30),Z6737,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u107 Z2270 107),Z7502,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3434⟩,⟨⟨(R Z614 u80 80),Z5281,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u127 Z1605 127),(R (R Z7063 u16 16) u80 80),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2515 113),Z7675,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3765⟩,⟨⟨Z995,Z5475,Z995,Z995⟩,⟨Z1873,(R (R Z7294 u16 16) u80 80),Z1873,Z1873⟩,(R u113 Z2726 113),Z4236⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4626,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,Z5791,Z1167,Z1167⟩,⟨Z2087,(R (R Z7393 u16 16) u80 80),Z2087,Z2087⟩,(R u124 Z3097 124)⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z5030,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1394,(R (R Z6777 u16 16) u80 80),Z1394,Z1394⟩,⟨(R u45 Z2312 45),(R Z7536 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3517⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z5323,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1658,(R (R Z7174 u16 16) u80 80),Z1658,Z1658⟩,⟨(R u113 Z2549 113),(R (R Z7704 u30 30) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3868⟩,⟨⟨Z1017,(R Z5542 u87 87),Z1017,Z1017⟩,⟨(R u45 Z1892 45),(R (R Z7310 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2797,Z4296⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4921,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u8 Z1218 8),(R Z6026 u64 64),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2176,Z7426,Z2176,Z2176⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩,⟨⟨(R u78 Z498 78),Z5212,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1425 26),(R Z6809 u30 30),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2356 109),Z7593,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5385,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z7192,Z1755,Z1755⟩,⟨(R u113 Z2613 113),(R Z7770 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4074⟩,⟨⟨Z1034,(R Z5657 u93 93),Z1034,Z1034⟩,⟨(R u70 Z1982 70),(R (R Z7330 u16 16) u80 80),(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2850,(R Z4384 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4518 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1122,(R Z5711 u93 93),Z1122,Z1122⟩,⟨(R Z2048 u111 111),(R (R (R Z7353 u16 16) u30 30) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2882⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4959,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1306 u93 93),(R Z6534 u30 30),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2232 107),(R Z7456 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3328⟩,⟨⟨(R Z586 u16 16),(R Z5260 u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1572,Z6869,Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R Z7652 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3721⟩,⟨⟨Z982,(R Z5454 u93 93),Z982,Z982⟩,⟨Z1849,(R Z7248 u30 30),Z1849,Z1849⟩,⟨Z2677,Z7834,Z2677,Z2677⟩,(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4564,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1150,Z5757,Z1150,Z1150⟩,⟨(R u8 Z2065 8),(R (R Z7377 u16 16) u80 80),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u62 (R u26 Z2965 26) 62)⟩,⟨⟨Z341,(R Z5003 u93 93),Z341,Z341⟩,⟨Z1362,Z6745,Z1362,Z1362⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7507,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3463⟩,⟨⟨(R u45 Z634 45),Z5298,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1625,Z7089,Z1625,Z1625⟩,⟨(R u113 Z2519 113),Z7682,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3794⟩,⟨⟨Z999,Z5495,Z999,Z999⟩,⟨Z1877,(R (R (R Z7298 u16 16) u30 30) u80 80),Z1877,Z1877⟩,(R u62 Z2749 62),(R Z4258 u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4636,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1204 8),Z5798,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2099 u72 72),Z7401,(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u124 (R Z3101 u123 123) 124)⟩,⟨⟨Z429,Z5047,Z429,Z429⟩,⟨(R Z1409 u123 123),Z6783,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u109 Z2323 109),Z7567,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3563⟩,⟨⟨Z724,(R Z5332 u87 87),Z724,Z724⟩,⟨Z1666,(R (R Z7178 u16 16) u80 80),Z1666,Z1666⟩,⟨(R u113 Z2553 113),(R Z7732 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3876⟩,⟨⟨Z1022,(R Z5547 u87 87),Z1022,Z1022⟩,⟨Z1939,(R (R Z7316 u16 16) u80 80),Z1939,Z1939⟩,(R u127 Z2815 127),(R Z4328 u93 93)⟩⟩,⟨⟨⟨Z176,Z4929,Z176,Z176⟩,⟨Z1240,(R (R Z6246 u16 16) u80 80),Z1240,Z1240⟩,⟨Z2203,Z7432,Z2203,Z2203⟩,(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨⟨(R u43 Z519 43),Z5217,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u124 Z1446 124),Z6821,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7601 u30 30),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5393,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,Z7200,Z1772,Z1772⟩,⟨Z2647,(R Z7776 u30 30),Z2647,Z2647⟩,Z4082⟩,⟨⟨Z1040,Z5664,Z1040,Z1040⟩,⟨(R u70 Z1988 70),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2859,(R Z4404 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4526 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1129 70),(R Z5719 u93 93),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2052,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2052,Z2052⟩,Z2887⟩,⟨⟨(R u65 Z239 65),(R (R Z4968 u87 87) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1315 26),(R Z6686 u64 64),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2242,(R (R Z7460 u30 30) u64 64),Z2242,Z2242⟩,Z3359⟩,⟨⟨(R Z590 u16 16),Z5268,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1577,(R (R Z7053 u16 16) u80 80),Z1577,Z1577⟩,⟨(R u113 Z2507 113),(R Z7656 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3756⟩,⟨⟨Z986,(R Z5459 u93 93),Z986,Z986⟩,⟨Z1859,(R Z7257 u30 30),Z1859,Z1859⟩,⟨(R u113 Z2708 113),(R Z7839 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4212 u93 93)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4572,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1154,Z5764,Z1154,Z1154⟩,⟨(R u8 Z2069 8),(R (R Z7384 u16 16) u80 80),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R u43 Z3015 43)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5007 u93 93),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1382,(R (R Z6764 u16 16) u80 80),Z1382,Z1382⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7513 u30 30),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3488⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5315,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z7152,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2524 49),(R Z7688 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3817⟩,⟨⟨Z1003,(R Z5527 u87 87),Z1003,Z1003⟩,⟨Z1881,(R (R Z7302 u16 16) u80 80),Z1881,Z1881⟩,Z2773,(R Z4270 u93 93)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4674,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1208,Z5823,Z1208,Z1208⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7410 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u65 Z449 65),Z5199,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,Z6793,Z1413,Z1413⟩,⟨(R u109 Z2327 109),Z7576,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3570⟩,⟨⟨(R Z749 u16 16),Z5359,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7182 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7740 u30 30) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3881⟩,⟨⟨Z1026,(R Z5560 u87 87),Z1026,Z1026⟩,⟨Z1960,(R (R Z7320 u16 16) u80 80),Z1960,Z1960⟩,(R u127 Z2830 127),Z4348⟩⟩,⟨⟨⟨Z183,Z4937,Z183,Z183⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z6274 u16 16) u80 80),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u43 Z2212 43),Z7438,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u107 Z545 107),(R Z5225 u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1456,Z6827,Z1456,Z1456⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7633,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3641⟩,⟨⟨(R u26 Z894 26),(R Z5419 u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1779,(R Z7226 u64 64),Z1779,Z1779⟩,⟨(R Z2653 u60 60),(R Z7782 u30 30),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z4090⟩,⟨⟨Z1057,Z5674,Z1057,Z1057⟩,⟨Z2018,(R (R Z7338 u16 16) u80 80),Z2018,Z2018⟩,Z2868,(R Z4472 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4534 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R Z5727 u93 93),Z1134,Z1134⟩,⟨Z2057,(R (R (R Z7365 u16 16) u30 30) u80 80),Z2057,Z2057⟩,Z2892⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z4974 u87 87),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u26 Z1322 26),Z6733,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2247 43),(R Z7485 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3399⟩,⟨⟨Z605,Z5273,Z605,Z605⟩,⟨Z1584,(R (R Z7057 u16 16) u80 80),Z1584,Z1584⟩,⟨(R u113 Z2511 113),Z7667,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3761⟩,⟨⟨Z991,Z5467,Z991,Z991⟩,⟨Z1866,Z7276,Z1866,Z1866⟩,⟨(R u113 Z2718 113),(R Z7847 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4600,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1160,Z5774,Z1160,Z1160⟩,⟨Z2080,(R (R Z7389 u16 16) u80 80),Z2080,Z2080⟩,(R u124 Z3093 124)⟩,⟨⟨(R u8 Z360 8),Z5015,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1388,(R (R Z6769 u16 16) u80 80),Z1388,Z1388⟩,⟨(R u45 Z2305 45),Z7526,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3498⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5319,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1652,Z7160,Z1652,Z1652⟩,⟨(R u49 Z2528 49),(R Z7696 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3830⟩,⟨⟨Z1007,(R (R Z5534 u87 87) u93 93),Z1007,Z1007⟩,⟨Z1886,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1886,Z1886⟩,(R Z2784 u126 126),Z4280⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4693,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u8 Z1213 8),Z5853,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7414 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩,⟨⟨(R u26 Z475 26),Z5204,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1418,Z6798,Z1418,Z1418⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7580,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3596⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5376,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2588 49),Z7759,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4060⟩,⟨⟨Z1030,(R Z5577 u87 87),Z1030,Z1030⟩,⟨Z1975,(R (R Z7325 u16 16) u80 80),Z1975,Z1975⟩,Z2843,(R Z4376 u87 87)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4944,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1254,Z6330,Z1254,Z1254⟩,⟨(R u43 Z2218 43),(R Z7444 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u107 Z554 107),(R Z5231 u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1460 u90 90),Z6843,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7642 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3680⟩,⟨⟨Z932,(R Z5425 u87 87),Z932,Z932⟩,⟨Z1784,Z7234,Z1784,Z1784⟩,⟨(R u124 Z2663 124),(R Z7788 u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z4100⟩,⟨⟨(R Z1091 u87 87),Z5682,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2025,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2025,Z2025⟩,Z2873,Z4488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22602 ok22602)
