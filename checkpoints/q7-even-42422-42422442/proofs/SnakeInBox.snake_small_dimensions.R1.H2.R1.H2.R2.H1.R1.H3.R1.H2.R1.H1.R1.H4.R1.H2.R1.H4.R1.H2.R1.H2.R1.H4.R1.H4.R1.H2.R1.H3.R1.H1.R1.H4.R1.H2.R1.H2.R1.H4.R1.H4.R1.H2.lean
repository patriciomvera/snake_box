import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s18957 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7527136373262611120182) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953526455) (lf 114361155321906) (lf 12953526455) (lf 12953526455)) (lf 1990891) (lf 3162467)) (node (node (lf 5435940873) (lf 8265069198701746569292) (lf 5435940873) (lf 5435940873)) (node (lf 12953526449) (lf 8707664936990316838954) (lf 12953526449) (lf 12953526449)) (lf 110016382146554406048989228) (lf 878307491996762156)) (node (node (lf 31339370061863) (lf 1098994320306765886) (lf 31339370061863) (lf 31339370061863)) (lf 14027432139) (lf 8523800691) (lf 1144046259834699888)) (node (node (lf 1071961176731369638) (lf 792723697592205332) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 729171) (lf 3252619) (lf 6863008542915004121128))) (node (node (node (lf 1409359877) (lf 9371873831031705026614) (lf 1409359877) (lf 1409359877)) (node (lf 16845856947) (lf 130854635290686) (lf 16845856947) (lf 16845856947)) (lf 15638241445) (lf 3219847)) (node (node (lf 1237127) (lf 9372026976508780085344) (lf 1237127) (lf 1237127)) (node (lf 125908377215173) (lf 9002839868166017318962) (lf 125908377215173) (lf 125908377215173)) (lf 132507192058063) (lf 1008913531129298998)) (node (node (lf 101716705222823) (lf 6493992579054663139336) (lf 101716705222823) (lf 101716705222823)) (lf 8191291231262545068174) (lf 16443580601) (lf 7822194193255813709854)) (node (node (lf 16174686377) (lf 1098976173398310932) (lf 16174686377) (lf 16174686377)) (lf 2023623) (lf 3162411) (lf 9372026945722454507560))) (node (node (node (lf 11208417415) (lf 8265096210403906191418) (lf 11208417415) (lf 11208417415)) (node (lf 69823216705591) (lf 8560036937906308562980) (lf 69823216705591) (lf 69823216705591)) (lf 1908841) (lf 878294296917508126)) (node (node (lf 10551960982613777399822) (lf 14966669354) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 57729259970569) (lf 62129722499121) (lf 1144021520219095098)) (node (node (lf 12550774955) (lf 90169483231246) (lf 12550774955) (lf 12550774955)) (lf 62128917192777) (lf 16846250171) (lf 8264979101420431556638)) (node (node (lf 7852154917) (lf 130852890460196) (lf 7852154917) (lf 7852154917)) (lf 137453853360330) (lf 3547567) (lf 7600923344060025405484))) (node (node (node (lf 1417355) (lf 9371864829330008408128) (lf 1417355) (lf 1417355)) (node (lf 140200551866527) (lf 8707691955289546227748) (lf 140200551866527) (lf 140200551866527)) (lf 7449976939) (lf 1080953531370700830)) (node (node (lf 1026915284316102818) (lf 950360687451242532) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1663051) (lf 141303419117745) (lf 954875284275494988)) (node (node (lf 1417381) (lf 1153035863346249742) (lf 1417381) (lf 1417381)) (lf 1080987069898670284) (lf 141304358887615) (lf 8855364983772758523934)) (node (node (lf 101717107957927) (lf 127554758180906) (lf 101717107957927) (lf 101717107957927)) (lf 12986944728738600517712) (lf 3490133) (lf 8855364991469339918380)))) (node (node (node (node (lf 1335429) (lf 8855301946572114755638) (lf 1335429) (lf 1335429)) (node (lf 12953526441) (lf 134152364916786) (lf 12953526441) (lf 12953526441)) (lf 1990819) (lf 3309929)) (node (node (lf 1225023082331226120) (lf 8855392030659290234956) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1597507) (lf 6789203556619568693296) (lf 1597507) (lf 1597507)) (lf 1080994218402152620) (lf 954870334929666092)) (node (node (lf 57728185999399) (lf 78074452492296) (lf 57728185999399) (lf 57728185999399)) (lf 15906513101) (lf 2089207) (lf 7084306415907579953182)) (node (node (lf 35737416605737) (lf 1098968476816801812) (lf 35737416605737) (lf 35737416605737)) (lf 680007) (lf 3457297) (lf 7084387486198430908456))) (node (node (node (lf 11074084997) (lf 8855446061760190873654) (lf 11074084997) (lf 11074084997)) (node (lf 1581243) (lf 129756331606096) (lf 1581243) (lf 1581243)) (lf 16443547813) (lf 3441021)) (node (node (lf 12282224791) (lf 1826836) (lf 12282224791) (lf 12282224791)) (node (lf 7822338331541218279556) (lf 1153025970157371442) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 140203773485263) (lf 1144021519950659638)) (node (node (lf 101716705222821) (lf 8560036922513145774088) (lf 101716705222821) (lf 101716705222821)) (lf 1712209) (lf 135256306679992) (lf 6863008537417445982238)) (node (node (lf 3959873587) (lf 140749836845076) (lf 3959873587) (lf 3959873587)) (lf 6510288981) (lf 3424567) (lf 7527091331768779194412))) (node (node (node (lf 9740205152082650513412) (lf 9371954898024021098554) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 140200686117051) (lf 9002776810074652622884) (lf 140200686117051) (lf 140200686117051)) (lf 108807456308923179341512744) (lf 878301993499017246)) (node (node (lf 122058542669974) (lf 14966734898) (lf 122058542669974) (lf 122058542669974)) (lf 99135754527527676485861384) (lf 132507192107241) (lf 918841539252813888)) (node (node (lf 1417261) (lf 107761669537806) (lf 1417261) (lf 1417261)) (lf 114912858317001) (lf 208915397509212) (lf 7527136360068471586846)) (node (node (lf 7852204053) (lf 96768163708966) (lf 7852204053) (lf 7852204053)) (lf 6241820749) (lf 3424585) (lf 9371810775139363586092))) (node (node (node (lf 112161729888388) (lf 9371873836529263165504) (lf 112161729888388) (lf 112161729888388)) (node (lf 17114325151) (lf 8560226089090658467876) (lf 17114325151) (lf 17114325151)) (lf 16846266603) (lf 774711505823563816)) (node (node (lf 1368103) (lf 1098994318561935396) (lf 1368103) (lf 1368103)) (lf 13893197963) (lf 111830139851395719213236274) (lf 954876383787122766)) (node (node (lf 12819243179) (lf 11811553300) (lf 12819243179) (lf 12819243179)) (lf 1745107) (lf 9445881521099733975230) (lf 9371900839435329765406)) (node (node (lf 7010591510958326464662) (lf 97868346441776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1585320401457315920) (lf 3359067) (lf 9371900847131911159852)))) (node (node (node (node (lf 1335431) (lf 9371846809433940754486) (lf 1335431) (lf 1335431)) (node (lf 34638576115755) (lf 114361557975096) (lf 34638576115755) (lf 34638576115755)) (lf 7852597349) (lf 3342703)) (node (node (lf 1204243) (lf 9372026965513663807564) (lf 1204243) (lf 1204243)) (node (lf 1663171) (lf 7010591507102250238000) (lf 1663171) (lf 1663171)) (lf 1957999) (lf 878304194132918326)) (node (node (lf 31338833158153) (lf 91268592222216) (lf 31338833158153) (lf 31338833158153)) (lf 61028331806735) (lf 17114783927) (lf 8264898036627138740254)) (node (node (lf 7583703085) (lf 1062942977795899412) (lf 7583703085) (lf 7583703085)) (lf 581655) (lf 3408159) (lf 7600923341861002149928))) (node (node (node (lf 13221798021) (lf 7600923351756606799930) (lf 13221798021) (lf 13221798021)) (node (lf 1564735) (lf 130857453863016) (lf 1564735) (lf 1564735)) (lf 7449927719) (lf 3359103)) (node (node (lf 1507478) (lf 116011227922452) (lf 1507478) (lf 1507478)) (node (lf 1630279) (lf 8707718987882426777656) (lf 1630279) (lf 1630279)) (lf 17114718415) (lf 918841538850160698)) (node (node (lf 128105521160357) (lf 9002803816279254106120) (lf 128105521160357) (lf 128105521160357)) (lf 62128917192783) (lf 1040507) (lf 7600878300367170224158)) (node (node (lf 1089973376620322978) (lf 96768029491236) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1007709) (lf 3522875) (lf 8855256905078282829868))) (node (node (node (lf 13490004101) (lf 7822320312737077985344) (lf 13490004101) (lf 13490004101)) (node (lf 12953575583) (lf 8560081973902582349860) (lf 12953575583) (lf 12953575583)) (lf 16175145189) (lf 878307491057238046)) (node (node (lf 352291) (lf 15839420524) (lf 352291) (lf 352291)) (lf 128107132035269) (lf 132507191877809) (lf 1008911880586788928)) (node (node (lf 59926672416805) (lf 130851414065166) (lf 59926672416805) (lf 59926672416805)) (lf 132505178595529) (lf 2089087) (lf 8855301933377975222302)) (node (node (lf 31339772796967) (lf 129753513033766) (lf 31339772796967) (lf 31339772796967)) (lf 778319) (lf 3490125) (lf 8265042159511796252716))) (node (node (node (lf 10671480971) (lf 8855446067257749012544) (lf 10671480971) (lf 10671480971)) (node (lf 1441187619047669808) (lf 1153055656032239652) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040943819) (lf 878307491728326696)) (node (node (lf 12282306727) (lf 1044957720908464176) (lf 12282306727) (lf 12282306727)) (lf 59928820162629) (lf 16846315699) (lf 1008922877850550356)) (node (node (lf 11879637135) (lf 13153894420) (lf 11879637135) (lf 11879637135)) (lf 1744981) (lf 17249067233) (lf 6715389554328785485864)) (node (node (lf 9076653869361651826838) (lf 114361021104176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 106994141370981130044981282) (lf 3318163) (lf 7084387493895012302902)))) (node (node (node (node (lf 1597579) (lf 9371864823832450269238) (lf 1597579) (lf 1597579)) (node (lf 12819325107) (lf 134152767569976) (lf 12819325107) (lf 12819325107)) (lf 7852564549) (lf 3506545)) (node (node (lf 1237015) (lf 9371954909019137376334) (lf 1237015) (lf 1237015)) (node (lf 97926681115941660810297348) (lf 8707908134668730171440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13503584177088541573222) (lf 918841538581725238)) (node (node (lf 57728185999369) (lf 114358336749576) (lf 57728185999369) (lf 57728185999369)) (lf 100949364644900102929432590) (lf 17249001657) (lf 6862963501421172195358)) (node (node (lf 7583834161) (lf 1062946276330831892) (lf 7583834161) (lf 7583834161)) (lf 1728663) (lf 3162407) (lf 9371810772940340330536))) (node (node (node (lf 9597689991) (lf 9371810782835944980538) (lf 9597689991) (lf 9597689991)) (node (lf 35738356211743) (lf 17181802604) (lf 35738356211743) (lf 35738356211743)) (lf 16040911047) (lf 3473791)) (node (node (lf 3959676955) (lf 14161313828) (lf 3959676955) (lf 3959676955)) (node (lf 15503843527) (lf 1153055657374416952) (lf 15503843527) (lf 15503843527)) (lf 62129856946225) (lf 1008913531397734458)) (node (node (lf 128104984289417) (lf 8560226073697495678984) (lf 128104984289417) (lf 128104984289417)) (lf 5436448841) (lf 17114816755) (lf 9371765731446508404766)) (node (node (lf 3825623077) (lf 107763145932836) (lf 3825623077) (lf 3825623077)) (lf 1007643) (lf 3440961) (lf 8264979109117012951084))) (node (node (node (lf 1171595) (lf 7600977398250670227520) (lf 1171595) (lf 1171595)) (node (lf 105015911309471) (lf 6789203550022498926628) (lf 105015911309471) (lf 105015911309471)) (lf 16175145129) (lf 954852741804097566)) (node (node (lf 1466531) (lf 1004393987374891044) (lf 1466531) (lf 1466531)) (lf 1044949476249747652) (lf 141303419347121) (lf 1144019869408149568)) (node (node (lf 11879686309) (lf 7674638246268285353998) (lf 11879686309) (lf 11879686309)) (lf 132506252353741) (lf 14093884496544365527102) (lf 7822338308443889827870)) (node (node (lf 34638307680295) (lf 96768432144426) (lf 34638307680295) (lf 34638307680295)) (lf 1827023) (lf 3539279) (lf 8265060173910305767468))) (node (node (node (lf 113810124955783) (lf 9371873840927309676616) (lf 113810124955783) (lf 113810124955783)) (node (lf 175926222979120) (lf 8560226090190170095654) (lf 175926222979120) (lf 175926222979120)) (lf 7584194637) (lf 1144006675268616232)) (node (node (lf 1384489) (lf 1004417078461595704) (lf 1384489) (lf 1384489)) (lf 12249124497688531386436) (lf 16443662549) (lf 1080987068958376032)) (node (node (lf 16040468623) (lf 15972810772) (lf 16040468623) (lf 16040468623)) (lf 102762974726248130400632852) (lf 17248821441) (lf 7822194198753371848744)) (node (node (lf 3825655849) (lf 134152230699056) (lf 3825655849) (lf 3825655849)) (lf 1876163) (lf 3473761) (lf 8264979114614571089974))))) (node (node (node (node (node (lf 1106053) (lf 7600923349557583544374) (lf 1106053) (lf 1106053)) (node (lf 12416639145) (lf 127555295051826) (lf 12416639145) (lf 12416639145)) (lf 1925315) (lf 3309923)) (node (node (lf 5436219407) (lf 8855365009061525962828) (lf 5436219407) (lf 5436219407)) (node (lf 17248559289) (lf 8707691958588081111082) (lf 17248559289) (lf 17248559289)) (lf 132507057873101) (lf 900827139401121836)) (node (node (lf 26940786663433) (lf 140751649882174) (lf 26940786663433) (lf 26940786663433)) (lf 13758980293) (lf 8523800679) (lf 6346436652957855711262)) (node (node (lf 1071961176731369614) (lf 801730896981164052) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 729159) (lf 3293449) (lf 7084369471799921393704))) (node (node (node (lf 4630585349) (lf 8265096208204882935862) (lf 4630585349) (lf 4630585349)) (node (lf 16845856939) (lf 17181425726) (lf 16845856939) (lf 16845856939)) (lf 16443613413) (lf 3375485)) (node (node (lf 1499287) (lf 9530138638) (lf 1499287) (lf 1499287)) (node (lf 117111478853765) (lf 1153022671622438962) (lf 117111478853765) (lf 117111478853765)) (lf 140203907735759) (lf 1080963977066709046)) (node (node (lf 97318121824393) (lf 8560027915313891016712) (lf 97318121824393) (lf 97318121824393)) (lf 8781650092566125297806) (lf 17248886969) (lf 8264916051025648255006)) (node (node (lf 16174817457) (lf 140749434142740) (lf 16174817457) (lf 16174817457)) (lf 1630359) (lf 3244331) (lf 6863008545114027376684))) (node (node (node (lf 13356032135) (lf 8855392020763685584954) (lf 13356032135) (lf 13356032135)) (node (lf 69823216705567) (lf 1153012775078117412) (lf 69823216705567) (lf 69823216705567)) (lf 62129453998121) (lf 774708756708950046)) (node (node (lf 10551960982613777367054) (lf 14161412144) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 57729796874249) (lf 13577312605488510795824) (lf 900825489529700416)) (node (node (lf 12550758539) (lf 91268994875406) (lf 12550758539) (lf 12550758539)) (lf 6510223433) (lf 1144052310303654074) (lf 8855274911780210950174)) (node (node (lf 7852154901) (lf 134151425392676) (lf 7852154901) (lf 7852154901)) (lf 6510321749) (lf 3178821) (lf 7822284272944942678060))) (node (node (node (lf 1679499) (lf 7822347334334842257472) (lf 1679499) (lf 1679499)) (node (lf 12819292319) (lf 9002839860469435924516) (lf 12819292319) (lf 12819292319)) (lf 7315742763) (lf 1080971123556745246)) (node (node (lf 8412490009117514285188) (lf 1004403882979688484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5302231115) (lf 9445818464107210014928) (lf 1080976073842098252)) (node (node (lf 15906218149) (lf 11006148628) (lf 15906218149) (lf 15906218149)) (lf 1080987069898670280) (lf 140204578889919) (lf 9371873817837565493278)) (node (node (lf 135802505339063) (lf 129753781469226) (lf 135802505339063) (lf 135802505339063)) (lf 12986944728738600517712) (lf 3359063) (lf 9371873825534146887724)))) (node (node (node (node (lf 1597573) (lf 9371810780636921724982) (lf 1597573) (lf 1597573)) (node (lf 1581241) (lf 17181327410) (lf 1581241) (lf 1581241)) (lf 1597603) (lf 3342697)) (node (node (lf 149538950479886) (lf 9371900864724097204300) (lf 149538950479886) (lf 149538950479886)) (node (lf 565315) (lf 8707664940288851722288) (lf 565315) (lf 565315)) (lf 1080994218401956012) (lf 1080971124496269356)) (node (node (lf 57727112241161) (lf 9126969352) (lf 57727112241161) (lf 57727112241161)) (lf 15906480325) (lf 2023655) (lf 7379454321087469649950)) (node (node (lf 3288703017) (lf 140748494503956) (lf 3288703017) (lf 3288703017)) (lf 974931) (lf 3490065) (lf 9371783751342576058408))) (node (node (node (lf 13221568645) (lf 9371954895824997842998) (lf 13221568645) (lf 13221568645)) (node (lf 1532077) (lf 130855843250256) (lf 1532077) (lf 1532077)) (lf 15369543845) (lf 3473789)) (node (node (lf 12282159239) (lf 116009482878996) (lf 12282159239) (lf 12282159239)) (node (lf 8412634141899923931268) (lf 1153051258925187122) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17114718443) (lf 864793393975787578)) (node (node (lf 97318121808009) (lf 1153012773199069192) (lf 97318121808009) (lf 97318121808009)) (lf 5436465229) (lf 140753999036600) (lf 7084369466302363254814)) (node (node (lf 102816619585683) (lf 140753863868436) (lf 102816619585683) (lf 102816619585683)) (lf 5973385289) (lf 3359035) (lf 7600878308063751618604))) (node (node (node (lf 11342520455) (lf 9372026955618059157562) (lf 11342520455) (lf 11342520455)) (node (lf 12953575607) (lf 6567833613938326896676) (lf 12953575607) (lf 12953575607)) (lf 13282128667113555558440) (lf 837759151492251678)) (node (node (lf 122058542669966) (lf 14966833214) (lf 122058542669966) (lf 122058542669966)) (lf 128106595147973) (lf 141303419363565) (lf 927848738507571264)) (node (node (lf 26941055131685) (lf 114358739402766) (lf 26941055131685) (lf 26941055131685)) (lf 123709085573325) (lf 208915397443676) (lf 7600923336363444011038)) (node (node (lf 7852040213) (lf 97867675353126) (lf 7852040213) (lf 7852040213)) (lf 761941) (lf 3375437) (lf 7527172396562072010796))) (node (node (node (lf 1171471) (lf 8265096213702441074752) (lf 1171471) (lf 1171471)) (node (lf 9371810785588751548574) (lf 1153049058962374692) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15906726091) (lf 878296496611885096)) (node (node (lf 10847144904496058220550) (lf 1099000915631702052) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 8634004080183119200394) (lf 16846332147) (lf 1008919579315667022)) (node (node (lf 11879669903) (lf 11945787412) (lf 11879669903) (lf 11879669903)) (lf 1728707) (lf 9445881518900173848766) (lf 8855446048566051340318)) (node (node (lf 9076653869361651925158) (lf 101166881374256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140752589668560) (lf 3391835) (lf 8855446056262632734764)))) (node (node (node (node (lf 1597575) (lf 7822338321638029361206) (lf 1597575) (lf 1597575)) (node (lf 34638576050203) (lf 127555697705016) (lf 34638576050203) (lf 34638576050203)) (lf 7047258181) (lf 3375473)) (node (node (lf 3422724115) (lf 8855392031758801862734) (lf 3422724115) (lf 3422724115)) (node (lf 1613893) (lf 8707691961886615994416) (lf 1613893) (lf 1613893)) (lf 69826572574827) (lf 864791194952532022)) (node (node (lf 57728185999397) (lf 93467615510536) (lf 57728185999397) (lf 57728185999397)) (lf 100949364644900102929465414) (lf 16577781943) (lf 8855193846986918133790)) (node (node (lf 4362477609) (lf 1098971775351734292) (lf 4362477609) (lf 4362477609)) (lf 974871) (lf 3473695) (lf 7822284270745919422504))) (node (node (node (lf 1006706695) (lf 7822284280641524072506) (lf 1006706695) (lf 1006706695)) (node (lf 35738356244535) (lf 134155988795496) (lf 35738356244535) (lf 35738356244535)) (lf 16040927463) (lf 3383707)) (node (node (lf 12349259912) (lf 122609505796116) (lf 12349259912) (lf 12349259912)) (node (lf 5302198343) (lf 1153025970560024632) (lf 5302198343) (lf 5302198343)) (lf 9372026984762366017742) (lf 954865386523361338)) (node (node (lf 128104447385737) (lf 1153018270757289992) (lf 128104447385737) (lf 128104447385737)) (lf 6510223439) (lf 1007675) (lf 7822239229252087496734)) (node (node (lf 1089971177395601554) (lf 97867541135396) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 761883) (lf 3350935) (lf 9371765739143089799212))) (node (node (node (lf 13490266249) (lf 8265042170506912530496) (lf 13490266249) (lf 13490266249)) (node (lf 17114341567) (lf 8707655926492527198244) (lf 17114341567) (lf 17114341567)) (lf 132506789388489) (lf 900827138461597726)) (node (node (lf 1351843) (lf 15839518828) (lf 1351843) (lf 1351843)) (lf 114912455598217) (lf 141303419347177) (lf 1008913531800387648)) (node (node (lf 11611234469) (lf 17181032462) (lf 11611234469) (lf 11611234469)) (lf 132506252353743) (lf 69826975227967) (lf 9371810767442782191646)) (node (node (lf 31339772796951) (lf 130853024677926) (lf 31339772796951) (lf 31339772796951)) (lf 1040479) (lf 3359055) (lf 8855337969871575646252))) (node (node (node (lf 113810124955787) (lf 9371954901322555981888) (lf 113810124955787) (lf 113810124955787)) (node (lf 175926223028280) (lf 7674638259462424887334) (lf 175926223028280) (lf 175926223028280)) (lf 16846250155) (lf 918841537642201128)) (node (node (lf 15503646887) (lf 1062965522348212272) (lf 15503646887) (lf 15503646887)) (lf 59929625501773) (lf 9224480056519836713138) (lf 1144030864524427348)) (node (node (lf 16040468647) (lf 13959299092) (lf 16040468647) (lf 16040468647)) (lf 64327135043605) (lf 17249067201) (lf 6862963506918730334248)) (node (node (lf 9076653868811560468630) (lf 127555160834096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892581) (lf 3375457) (lf 7527109351664846848054)))) (node (node (node (node (lf 1335443) (lf 7822347328837284118582) (lf 1335443) (lf 1335443)) (node (lf 12819325099) (lf 17181376568) (lf 12819325099) (lf 12819325099)) (lf 15906709733) (lf 3424627)) (node (node (lf 3691241495) (lf 9372026966613175435342) (lf 3691241495) (lf 3691241495)) (node (lf 97926681115943859833552900) (lf 9003074054247129382960) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13503521126143666995278) (lf 927848737836482614)) (node (node (lf 97318121824421) (lf 129751499767816) (lf 97318121824421) (lf 97318121824421)) (lf 100949364644899552838074382) (lf 16577798329) (lf 7084324430306089467934)) (node (node (lf 12953460909) (lf 1098975073886666772) (lf 12953460909) (lf 12953460909)) (lf 1827015) (lf 3211559) (lf 7822338313941447966760))) (node (node (node (lf 11208302727) (lf 7822338323837052616762) (lf 11208302727) (lf 11208302727)) (node (lf 69823350956087) (lf 17181868148) (lf 69823350956087) (lf 69823350956087)) (lf 16577781927) (lf 3506559)) (node (node (lf 1302559) (lf 11006631972) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 1153051260938453072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129856913457) (lf 1080966176089964602)) (node (node (lf 8560118009301034123428) (lf 1153049057083326472) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 62128917192781) (lf 17114816747) (lf 7084387480700872769566)) (node (node (lf 3825623061) (lf 114360215797796) (lf 3825623061) (lf 3825623061)) (lf 104576584825608356753915930) (lf 3473729) (lf 9371783753541599313964))) (node (node (node (lf 1400971) (lf 7822338327135587500096) (lf 1400971) (lf 1400971)) (node (lf 140200551866551) (lf 8707664933691781955620) (lf 140200551866551) (lf 140200551866551)) (lf 132506789159081) (lf 954870333990141982)) (node (node (lf 1351717) (lf 1004399484933111844) (lf 1351717) (lf 1351717)) (lf 1044945627757707400) (lf 132507057660081) (lf 1144021520621748288)) (node (node (lf 11879686309) (lf 7010591488410552565774) (lf 11879686309) (lf 11879686309)) (lf 132506252353737) (lf 14093884494345342271550) (lf 8265060166213724373022)) (node (node (lf 93694038668630720082395158) (lf 97867943788586) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 2089183) (lf 3391829) (lf 9371864818334892130348))) (node (node (node (lf 13892706439) (lf 9371954905720602493000) (lf 13892706439) (lf 13892706439)) (node (lf 12953575609) (lf 6567833617236861780010) (lf 12953575609) (lf 12953575609)) (lf 7584194605) (lf 819749701120606252)) (node (node (lf 26940786663461) (lf 1071979319209607224) (lf 26940786663461) (lf 26940786663461)) (lf 12249124504285802504266) (lf 16443547861) (lf 1144037461594194016)) (node (node (lf 16040386703) (lf 16375513108) (lf 16040386703) (lf 16040386703)) (lf 134154714497220) (lf 1157564758318907584) (lf 8264916056523206393896)) (node (node (lf 35737953558569) (lf 17181311024) (lf 35737953558569) (lf 35737953558569)) (lf 1876131) (lf 3490145) (lf 8855274924974350483510))))) (node (node (node (node (node (lf 1138821) (lf 7822284278442500816950) (lf 1138821) (lf 1138821)) (node (lf 12416639145) (lf 129754318340146) (lf 12416639145) (lf 12416639145)) (lf 1925283) (lf 3178857)) (node (node (lf 5436219401) (lf 9371873843126332932172) (lf 5436219401) (lf 5436219401)) (node (lf 17248559281) (lf 9002839863767970807850) (lf 17248559281) (lf 17248559281)) (lf 132507057823949) (lf 918841537910636588)) (node (node (lf 57727649128487) (lf 140752455188542) (lf 57727649128487) (lf 57727649128487)) (lf 15906480331) (lf 8523800631) (lf 6715371534432717832222)) (node (node (lf 1071961176328683662) (lf 828752495148040212) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 974937) (lf 3375377) (lf 8264961092519480180776))) (node (node (node (lf 4630683653) (lf 8855392018564662329398) (lf 4630683653) (lf 4630683653)) (node (lf 1126004372998078634) (lf 134153572876356) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15906676901) (lf 3391869)) (node (node (lf 10671546515) (lf 14966439950) (lf 10671546515) (lf 10671546515)) (node (lf 125908377247941) (lf 8707718984583891894322) (lf 125908377247941) (lf 125908377247941)) (lf 17114734831) (lf 1080971125167358006)) (node (node (lf 128104984289447) (lf 1153011673687425032) (lf 128104984289447) (lf 128104984289447)) (lf 8781650092566125265038) (lf 140753999134952) (lf 8855211861385427648542)) (node (node (lf 1080969475564863656) (lf 1062950674377408532) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 2023575) (lf 3424565) (lf 7084369473998944649260))) (node (node (node (lf 1122313) (lf 9371900854828492554298) (lf 1122313) (lf 1122313)) (node (lf 69823216672799) (lf 6567806592340562624548) (lf 69823216672799) (lf 69823216672799)) (lf 13282160193960349040712) (lf 878296495940796446)) (node (node (lf 86441664369572064459407374) (lf 14966718512) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 99135164195684672269221896) (lf 13577312605488242360368) (lf 900827140743299136)) (node (node (lf 15772115115) (lf 97866064740366) (lf 15772115115) (lf 15772115115)) (lf 7583965257) (lf 1711434936395595868) (lf 9371783745845017919518)) (node (node (lf 3825508373) (lf 17181212708) (lf 3825508373) (lf 3825508373)) (lf 6510321741) (lf 3195205) (lf 8265006130714777223212))) (node (node (node (lf 1679493) (lf 8265069192104676802624) (lf 1679493) (lf 1679493)) (node (lf 17114325175) (lf 1153022670682914852) (lf 17114325175) (lf 17114325175)) (lf 7449960491) (lf 1144003926154002462)) (node (node (lf 1026913085091496068) (lf 1004417077119418404) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 13893214411) (lf 8892402629997261095088) (lf 1144026466477916236)) (node (node (lf 1941677) (lf 11140382740) (lf 1941677) (lf 1941677)) (lf 1080987069898653896) (lf 140204578824383) (lf 8265096195010743402526)) (node (node (lf 101717107859607) (lf 134151828045866) (lf 101717107859607) (lf 101717107859607)) (lf 1585320401457348696) (lf 3424599) (lf 8265096202707324796972)))) (node (node (node (node (lf 1138823) (lf 8265042165009354391606) (lf 1138823) (lf 1138823)) (node (lf 1515689) (lf 104465953177656) (lf 1515689) (lf 1515689)) (lf 8929278100447367282850) (lf 3178861)) (node (node (lf 1225023082331226120) (lf 8855446073854818779212) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1614019) (lf 9002812845468741419056) (lf 1614019) (lf 1614019)) (lf 1067481769849749676) (lf 1144021519279570988)) (node (node (lf 26940786647049) (lf 792708304429285384) (lf 26940786647049) (lf 26940786647049)) (lf 1062963875027697860) (lf 2023607) (lf 7527028273677414498334)) (node (node (lf 4362477613) (lf 792726996127137812) (lf 4362477613) (lf 4362477613)) (lf 778263) (lf 3522833) (lf 7379562412976084877352))) (node (node (node (lf 1351813) (lf 9372026953419035902006) (lf 1351813) (lf 1351813)) (node (lf 1581229) (lf 17181573200) (lf 1581229) (lf 1581229)) (lf 7449944167) (lf 3506557)) (node (node (lf 12416376969) (lf 122606552645652) (lf 12416376969) (lf 12416376969)) (node (lf 8412670170696942895236) (lf 1153055656971763762) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203773452495) (lf 878307492936286266)) (node (node (lf 128104984289445) (lf 8560081958509419560968) (lf 128104984289445) (lf 128104984289445)) (lf 53331750412361) (lf 140753864818872) (lf 7379517371482252951582)) (node (node (lf 133603213631667) (lf 91270471270436) (lf 133603213631667) (lf 133603213631667)) (lf 6510288969) (lf 3391803) (lf 7822239236948668891180))) (node (node (node (lf 13490004103) (lf 7527172407557188288576) (lf 13490004103) (lf 13490004103)) (node (lf 106115691372703) (lf 6789194542823244169252) (lf 106115691372703) (lf 106115691372703)) (lf 16175145191) (lf 878304192522305566)) (node (node (lf 999903581552427150) (lf 14161674320) (lf 999903581552427150) (lf 999903581552427150)) (lf 110514274869385) (lf 141303419363561) (lf 954868685058244672)) (node (node (lf 59926672416811) (lf 127552879132686) (lf 59926672416811) (lf 59926672416811)) (lf 132505178595533) (lf 1711434936395595868) (lf 7822284265248361283614)) (node (node (lf 1387172460663029796) (lf 101166210285606) (lf 1387172460663029796) (lf 1387172460663029796)) (lf 761933) (lf 3391821) (lf 7600959372857044434988))) (node (node (node (lf 5301723147) (lf 8855392024062220468288) (lf 5301723147) (lf 5301723147)) (node (lf 1581121) (lf 9003074047650059616292) (lf 1581121) (lf 1581121)) (lf 15906726059) (lf 878301994170105896)) (node (node (lf 88859811120682653817520134) (lf 1004399485067329574) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1679437) (lf 16443662515) (lf 1144027568137027662)) (node (node (lf 16040468651) (lf 12348489748) (lf 16040468651) (lf 16040468651)) (lf 1990867) (lf 9408965512754617893054) (lf 9371954882630858309662)) (node (node (lf 9076653869361651925142) (lf 104465416306736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101313232) (lf 3440987) (lf 9371954890327439704108)))) (node (node (node (node (lf 1204363) (lf 8265060179407863906358) (lf 1204363) (lf 1204363)) (node (lf 11585104751532957909018) (lf 129754720993336) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7852630117) (lf 3457393)) (node (node (lf 12013723795) (lf 9371900865823608832078) (lf 12013723795) (lf 12013723795)) (node (lf 46734412161093) (lf 8707718983484380266544) (lf 46734412161093) (lf 46734412161093)) (lf 69826572574823) (lf 878307492667850806)) (node (node (lf 57727112224777) (lf 96766150443016) (lf 57727112224777) (lf 57727112224777)) (lf 100948774286038799349235726) (lf 16577896633) (lf 9371702681051725103134)) (node (node (lf 62126769446953) (lf 801737494051029012) (lf 62126769446953) (lf 62126769446953)) (lf 103367511432038938879508502) (lf 3490079) (lf 8265006128515753967656))) (node (node (node (lf 2617319431) (lf 8265006138411358617658) (lf 2617319431) (lf 2617319431)) (node (lf 35738356244511) (lf 130857722298476) (lf 35738356244511) (lf 35738356244511)) (lf 16577798375) (lf 3408255)) (node (node (lf 12349259912) (lf 134155384815636) (lf 12349259912) (lf 12349259912)) (node (lf 13893181639) (lf 1153049060304551992) (lf 13893181639) (lf 13893181639)) (lf 1974385) (lf 954870335869190202)) (node (node (lf 101716705222793) (lf 7010591485112017682440) (lf 101716705222793) (lf 101716705222793)) (lf 7583965263) (lf 8523833459) (lf 8264961087021922041886)) (node (node (lf 1089973376418857106) (lf 101166076067876) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1007691) (lf 3375425) (lf 7084387488397454164012))) (node (node (node (lf 900812293645844612) (lf 8855337980866691924032) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 140200686117023) (lf 9002803831672416895012) (lf 140200686117023) (lf 140200686117023)) (lf 15638241481) (lf 918841536971112478)) (node (node (lf 1368227) (lf 16376389748) (lf 1368227) (lf 1368227)) (lf 128106595131529) (lf 132507057856689) (lf 1080969474624847936)) (node (node (lf 1417387) (lf 7010510423617259749390) (lf 1417387) (lf 1417387)) (lf 123709085556937) (lf 14093884496544902529118) (lf 8855337962174994251806)) (node (node (lf 34638441930791) (lf 134151559610406) (lf 34638441930791) (lf 34638441930791)) (lf 778271) (lf 3408207) (lf 9371846803936382615596))) (node (node (node (lf 13892706443) (lf 9372026958916594040896) (lf 13892706443) (lf 13892706443)) (node (lf 175926223028272) (lf 8560081975002093977638) (lf 175926223028272) (lf 175926223028272)) (lf 15772246187) (lf 1008913530189774888)) (node (node (lf 127005875298439) (lf 950363986925699122) (lf 127005875298439) (lf 127005875298439)) (lf 59929625468997) (lf 2007157) (lf 1144030866671910996)) (node (node (lf 12819243151) (lf 15570108436) (lf 12819243151) (lf 12819243151)) (lf 102762974726248130400632900) (lf 17248952545) (lf 7084324435803647606824)) (node (node (lf 1515577) (lf 129754184122416) (lf 1515577) (lf 1515577)) (lf 1925349) (lf 3408225) (lf 7600896327959819272246)))) (node (node (node (node (lf 1597587) (lf 8265069186607118663734) (lf 1597587) (lf 1597587)) (node (lf 16845889723) (lf 127556100358206) (lf 16845889723) (lf 16845889723)) (lf 16443580645) (lf 3449251)) (node (node (lf 1237139) (lf 8855446078252865290324) (lf 1237139) (lf 1237139)) (node (lf 117111747322053) (lf 7010591508201761865778) (lf 117111747322053) (lf 117111747322053)) (lf 140203907735787) (lf 954870335600754742)) (node (node (lf 101716168335525) (lf 134149546344456) (lf 101716168335525) (lf 101716168335525)) (lf 114912858267791) (lf 17248985321) (lf 7379472335485979164702)) (node (node (lf 16174686381) (lf 828760191729549332) (lf 16174686381) (lf 16174686381)) (lf 2023647) (lf 3227943) (lf 8855392010868080934952))) (node (node (node (lf 13355786375) (lf 9371864826031473524794) (lf 13355786375) (lf 13355786375)) (node (lf 69823350956063) (lf 6494001601647080685604) (lf 69823350956063) (lf 69823350956063)) (lf 15503777959) (lf 3539327)) (node (node (lf 10551960965571011592206) (lf 14966620196) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1646665) (lf 1153052360450097232) (lf 1646665) (lf 1646665)) (lf 62129722695761) (lf 1080971125435793466)) (node (node (lf 10994736873683535806474) (lf 1153051256106614792) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 6510223437) (lf 17114816699) (lf 7527109338470707314718)) (node (node (lf 7852204083) (lf 127554355527716) (lf 7852204083) (lf 7852204083)) (lf 1728715) (lf 3506497) (lf 7379562415175108132908))) (node (node (node (lf 1663115) (lf 8265060184905422045248) (lf 1663115) (lf 1663115)) (node (lf 12819325087) (lf 9002812838871671652388) (lf 12819325087) (lf 12819325087)) (lf 15638012073) (lf 1008895937332641822)) (node (node (lf 3020234789) (lf 950357388916310052) (lf 3020234789) (lf 3020234789)) (lf 1044949476249747592) (lf 141303419314353) (lf 1144024269602144328)) (node (node (lf 1450157) (lf 8707800029585975410702) (lf 1450157) (lf 1450157)) (lf 1008921229322191048) (lf 115457101795695841518534718) (lf 9371864810638310735902)) (node (node (lf 93696104730989123407855654) (lf 101166478721066) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1826975) (lf 3424597) (lf 7822347323339725979692))) (node (node (node (lf 13892837519) (lf 9372026963314640552008) (lf 13892837519) (lf 13892837519)) (node (lf 12953575601) (lf 6789194546121779052586) (lf 12953575601) (lf 12953575601)) (lf 62129722466349) (lf 878301994438541356)) (node (node (lf 22542605918217) (lf 1099000916973879352) (lf 22542605918217) (lf 22542605918217)) (lf 12249124504285802504260) (lf 134706416615636) (lf 1144037463741677664)) (node (node (lf 16040583311) (lf 2097172) (lf 16040583311) (lf 16040583311)) (lf 14295908548) (lf 3162371) (lf 8855211866882985787432)) (node (node (lf 4362543145) (lf 101167015591986) (lf 4362543145) (lf 4362543145)) (lf 1892547) (lf 3514795) (lf 9371783759039157452854))))) (node (node (node (node (node (lf 1204357) (lf 8265006136212335362102) (lf 1204357) (lf 1204357)) (node (lf 1515703) (lf 130853829984306) (lf 1515703) (lf 1515703)) (lf 1990851) (lf 3211625)) (node (node (lf 149538950201352) (lf 8265096220299510841420) (lf 149538950201352) (lf 149538950201352)) (node (lf 1153027620231119024) (lf 9003074050948594499626) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1080994218402152652) (lf 954857689941966892)) (node (node (lf 31338833174537) (lf 140753327874156) (lf 31338833174537) (lf 31338833174537)) (lf 14027432133) (lf 2023667) (lf 6862945487022662680606)) (node (node (lf 1450033) (lf 1062939679260966932) (lf 1450033) (lf 1450033)) (lf 729111) (lf 3408145) (lf 8855256902879259574312))) (node (node (node (lf 1122437) (lf 9371900852629469298742) (lf 1122437) (lf 1122437)) (node (lf 12953542829) (lf 127557308317776) (lf 12953542829) (lf 12953542829)) (lf 16443547845) (lf 3416479)) (node (node (lf 12282159251) (lf 1728532) (lf 12282159251) (lf 12282159251)) (node (lf 117111747289221) (lf 9002866889763781591090) (lf 117111747289221) (lf 117111747289221)) (lf 16175194319) (lf 1144014371850010678)) (node (node (lf 128104447402121) (lf 6494001586253917896712) (lf 128104447402121) (lf 128104447402121)) (lf 8781650092016033906830) (lf 140753999134904) (lf 9371720695450234617886)) (node (node (lf 1466419) (lf 1098979471933243412) (lf 1466419) (lf 1466419)) (lf 1108007568218308758) (lf 3359031) (lf 7379517379178834346028))) (node (node (node (lf 4899282953) (lf 8855446063959214129210) (lf 4899282953) (lf 4899282953)) (node (lf 12953575611) (lf 6789167521225479897124) (lf 12953575611) (lf 12953575611)) (lf 13282160193960349040680) (lf 819744752982736926)) (node (node (lf 122056462221454) (lf 14161428530) (lf 122056462221454) (lf 122056462221454)) (lf 99135754527527676485877768) (lf 13577312604388730732592) (lf 918839888039215168)) (node (node (lf 8633913990596238000266) (lf 101164599672846) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 7584096337) (lf 208915397509228) (lf 7379562407478526738462)) (node (node (lf 7852204069) (lf 93469628776486) (lf 7852204069) (lf 7852204069)) (lf 794717) (lf 3293509) (lf 8855301941074556616748))) (node (node (node (lf 1679533) (lf 8855365002464456196160) (lf 1679533) (lf 1679533)) (node (lf 140200551833759) (lf 8707718976887310499876) (lf 140200551833759) (lf 140200551833759)) (lf 16040960235) (lf 1144021518340046878)) (node (node (lf 1026915284114751620) (lf 1044957720103157796) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15772278987) (lf 1990771) (lf 1144026468625399884)) (node (node (lf 11879669927) (lf 11408850964) (lf 11879669927) (lf 11879669927)) (lf 696403) (lf 9445881521099734106334) (lf 8855392005370522796062)) (node (node (lf 135802102669479) (lf 17181261866) (lf 135802102669479) (lf 135802102669479)) (lf 1585320401457348688) (lf 3473751) (lf 8855392013067104190508)))) (node (node (node (node (lf 1204359) (lf 8855337975369133785142) (lf 1204359) (lf 1204359)) (node (lf 1531963) (lf 107764488110136) (lf 1531963) (lf 1531963)) (lf 7315726437) (lf 3162479)) (node (node (lf 149538950479880) (lf 9371954907919625748556) (lf 149538950479880) (lf 149538950479880)) (node (lf 1630403) (lf 1153019372953288752) (lf 1630403) (lf 1630403)) (lf 1080994217999302828) (lf 837769597188259894)) (node (node (lf 57727649128485) (lf 90169080578056) (lf 57727649128485) (lf 57727649128485)) (lf 1695823) (lf 16577880247) (lf 7822176178857304195102)) (node (node (lf 62126769446957) (lf 828755793682972692) (lf 62126769446957) (lf 62126769446957)) (lf 974919) (lf 3359007) (lf 7527136365566029725736))) (node (node (node (lf 1613957) (lf 7527136375461634375738) (lf 1613957) (lf 1613957)) (node (lf 12886425772) (lf 129757942218856) (lf 12886425772) (lf 12886425772)) (lf 7047274535) (lf 3539325)) (node (node (lf 1228936) (lf 122607894986772) (lf 1228936) (lf 1228936)) (node (lf 8412670172895966150788) (lf 7674701319752812838968) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17114718439) (lf 900827140340645946)) (node (node (lf 101716168319113) (lf 8707655911099364409352) (lf 101716168319113) (lf 101716168319113)) (lf 5436465225) (lf 2056315) (lf 7527091324072197799966)) (node (node (lf 837769598262853778) (lf 93469494558756) (lf 837769598262853778) (lf 837769598262853778)) (lf 761931) (lf 3506491) (lf 8264961094718503436332))) (node (node (node (lf 11342520453) (lf 7600959383852160712768) (lf 11342520453) (lf 11342520453)) (node (lf 140200686117047) (lf 7674638258362913259556) (lf 140200686117047) (lf 140200686117047)) (lf 132506789404873) (lf 864780749256523806)) (node (node (lf 319523) (lf 14966980688) (lf 319523) (lf 319523)) (lf 114912455614601) (lf 141303419363505) (lf 954870336271843392)) (node (node (lf 59926403964965) (lf 129751902421006) (lf 59926403964965) (lf 59926403964965)) (lf 123709085573321) (lf 208914994790492) (lf 8265006123018195828766)) (node (node (lf 1499191) (lf 114360350015526) (lf 1499191) (lf 1499191)) (lf 794719) (lf 3457357) (lf 7822320301741961707564))) (node (node (node (lf 5301854223) (lf 9371900858127027437632) (lf 5301854223) (lf 5301854223)) (node (lf 1441187619047669808) (lf 1153051257985663012) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16846282987) (lf 864783498371137576)) (node (node (lf 10847144912192639614982) (lf 1044957720237375526) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 59928551710789) (lf 16577880243) (lf 1008922875703066708)) (node (node (lf 12819243175) (lf 12751192084) (lf 12819243175) (lf 12819243175)) (lf 1728659) (lf 17249067249) (lf 9372026940224896368670)) (node (node (lf 9076626847213796245654) (lf 107763951239216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17181712606) (lf 3490139) (lf 9372026947921477763116)))) (node (node (node (node (lf 1335435) (lf 8855355989767643299894) (lf 1335435) (lf 1335435)) (node (lf 11585104751532957843482) (lf 130854232637496) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7315693637) (lf 3482023)) (node (node (lf 115460667523219) (lf 8855446074954330406990) (lf 115460667523219) (lf 115460667523219)) (node (lf 97926681079912863791333380) (lf 8560226095687728234544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 69826572574799) (lf 900827140072210486)) (node (node (lf 57727649128457) (lf 101164197019656) (lf 57727649128457) (lf 57727649128457)) (lf 100949364644900102929465358) (lf 17249001705) (lf 6715389548831227346974)) (node (node (lf 7583703081) (lf 828759092217905172) (lf 7583703081) (lf 7583703081)) (lf 1728711) (lf 3522847) (lf 8855301938875533361192))) (node (node (node (lf 2617368583) (lf 8855301948771138011194) (lf 2617368583) (lf 2617368583)) (node (lf 69823350956091) (lf 134156257230956) (lf 69823350956091) (lf 69823350956091)) (lf 15638257863) (lf 3441023)) (node (node (lf 1507464) (lf 11006533668) (lf 1507464) (lf 1507464)) (node (lf 15503794375) (lf 1153051259327840312) (lf 15503794375) (lf 15503794375)) (lf 62129856946281) (lf 1008908582051905594)) (node (node (lf 128105521225897) (lf 1153022668803866632) (lf 128105521225897) (lf 128105521225897)) (lf 53331750395977) (lf 8523833403) (lf 8855256897381701435422)) (node (node (lf 8929061901273685835922) (lf 104464611000356) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 614427) (lf 3408193) (lf 7822257251347178405932))) (node (node (node (lf 2885804043) (lf 9371846814931498893376) (lf 2885804043) (lf 2885804043)) (node (lf 12819325111) (lf 1153018272636338212) (lf 12819325111) (lf 12819325111)) (lf 16175145161) (lf 927848736225869854)) (node (node (lf 1400995) (lf 2097375) (lf 1400995) (lf 1400995)) (lf 128107132035209) (lf 141303419347153) (lf 1080971125838446656)) (node (node (lf 15906218155) (lf 6789194530728616263694) (lf 15906218155) (lf 15906218155)) (lf 132505178579145) (lf 14093884496544902398014) (lf 9371846796239801221150)) (node (node (lf 34638441930775) (lf 17181229094) (lf 34638441930775) (lf 34638441930775)) (lf 1843423) (lf 3457359) (lf 7822338316140471222316))) (node (node (node (lf 10671480967) (lf 9371864833728054919240) (lf 10671480967) (lf 10671480967)) (node (lf 1441187619047669808) (lf 1153018272770555942) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1941613) (lf 1080971124227833896)) (node (node (lf 8486322021408760414342) (lf 1004407182856798264) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 100344827939109294114947140) (lf 958549) (lf 1080987066810892384)) (node (node (lf 16040583345) (lf 15838576660) (lf 16040583345) (lf 16040583345)) (lf 102762089264516544363790356) (lf 17248952513) (lf 7600833269868454576168)) (node (node (lf 4362543159) (lf 130853695766576) (lf 4362543159) (lf 4362543159)) (lf 1990885) (lf 3440993) (lf 7822257256844736544822)))) (node (node (node (node (lf 7158066364012550996100) (lf 8855364996966898057270) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550824107) (lf 129755123646526) (lf 12550824107) (lf 12550824107)) (lf 15638241477) (lf 3187075)) (node (node (lf 1302679) (lf 9372026969911710318676) (lf 1302679) (lf 1302679)) (node (lf 125907840344261) (lf 8707691962986127622194) (lf 125907840344261) (lf 125907840344261)) (lf 132507192090831) (lf 1008906383028650038)) (node (node (lf 92919941079177) (lf 6125057697579801018376) (lf 92919941079177) (lf 92919941079177)) (lf 8781650092566125297862) (lf 17248985273) (lf 7527046288075924013086)) (node (node (lf 12953460905) (lf 1062947375842476052) (lf 12953460905) (lf 12953460905)) (lf 1826967) (lf 3326247) (lf 8855446054063609479208))) (node (node (node (lf 11208351879) (lf 9371873833230728282170) (lf 11208351879) (lf 11208351879)) (node (lf 34638576148511) (lf 7674593222366639472676) (lf 34638576148511) (lf 34638576148511)) (lf 9076870068535266164902) (lf 123158389325859)) (node (node (lf 10551960982613777399830) (lf 14161362986) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729796874309) (lf 1153051262549065832) (lf 57729796874309) (lf 57729796874309)) (lf 62129722695729) (lf 1144016570873266234)) (node (node (lf 10994736881380117200906) (lf 9529622542) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 7583965261) (lf 16846315707) (lf 7822257243650597011486)) (node (node (lf 3422855189) (lf 129753378816036) (lf 3422855189) (lf 3422855189)) (lf 2056395) (lf 3522881) (lf 7527136367765052981292))) (node (node (node (lf 13624500363) (lf 8855355995265201438784) (lf 13624500363) (lf 13624500363)) (node (lf 17114325179) (lf 1153019372147982372) (lf 17114325179) (lf 17114325179)) (lf 8855486620552901755048) (lf 1008913529518686238)) (node (node (lf 774711505958748292) (lf 1004400584444756004) (lf 774711505958748292) (lf 774711505958748292)) (lf 1044949476249731208) (lf 132506789224625) (lf 954875282128011340)) (node (node (lf 15906250925) (lf 8781587005880947834894) (lf 15906250925) (lf 15906250925)) (lf 1080978823360118984) (lf 141304358985919) (lf 8265069173412979130398)) (node (node (lf 93696104730989123407855638) (lf 107763548586026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1843297) (lf 3473749) (lf 8265069181109560524844))) (node (node (node (lf 927828394254614662) (lf 7822347340931912024140) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 17248559295) (lf 9002803834970951778346) (lf 17248559295) (lf 17248559295)) (lf 7315497005) (lf 864785697394393132)) (node (node (lf 57727112241189) (lf 1062965523287736382) (lf 57727112241189) (lf 57727112241189)) (lf 114912724082885) (lf 2023543) (lf 1144046257687216240)) (node (node (lf 855780697633505422) (lf 765702099425329172) (lf 855780697633505422) (lf 855780697633505422)) (lf 16376307922) (lf 3195139) (lf 9371720700947792756776)) (node (node (lf 12953526455) (lf 104465550524466) (lf 12953526455) (lf 12953526455)) (lf 1892515) (lf 3539297) (lf 7379562420672666271798))))))
set_option maxRecDepth 524288 in
private def p18957 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14e420644f386da14e42794b5d8b2a2d7413a4779958a1de41bfc36906fd2d9604d8b4089830f1c1e785b50be6188c13a83e70982152a1bdc36906f519a62fe85fa811714241ed82e116d615bc2b8877d0ef60f1c0cc83cf068e0f9c2fd85fd0b7a18645b9808b0ada124426284410a5207d413c408b8cd21c0c5b5856f0efa06642b8877b068e0f3c1e383e70bf617f42de8b730bfe17042c683db0a7a1dcc5b282330ee202a4066806b01152dce118827496e30f6c13484a50ad52dae13685090cd21c0c5b58b6f8a7a08ba5b5c3db04d215a224ec45109392d962b7866b96ca09d2334c3d504da19a43be81a5033227ec2b8877b078e0d1c1f385fb0bfa16f430c850907b60b8413a8279046208d40fa87730a5214f4220856d09221312334c50907b60b84334866b0ade1494228849d0a722daa5b6c38707c912be27c84fb095712ac257840c96d712942b34b698a5e15225b3c5330a912cce1e98b32962318cc2f9424d87ba09345884b3387ca17cc319858f0c622cca1c5c3d307152d960cc877c96c72b145b0c27316bf17ec5aec5fd0b792d6e22b852a967f0f5c59f4b598a622b145908b578be62d56319863096a70f4c282823b0aad2d461ee8b0c96430f4c28282450aad096612c8b10963f0ecc2a445878eee0d4c3be42e189ea0b841ee839f07ae0f6c1ce87030ef61dfc1e3853108de15243ba86230c6616ac11487730172090c5a682150ee2069c100824b03d90b8658f870307aa0b843ba85870ee207dc11c8b210ef60fbc2b8877f0a6214145a7c557169718c43198b398b6a09ca2c3c5870ef20b841178b1f0e0613e427a86690cd6143459c877f0a7a096c5a5856c96731dd4237877b0a821df43ba823d034a095c0cc89ec88df08f41ea838b878e2c3c59c8625070a189c2fa83e485c32c7c38183d50b0e1de427a86690cd608a459f87730ef614cc05c83c7169a1dc4237877f0486152431286230c4e18cc2c885f50c6a17a42ac855709220e4c1c2838b018a0f841dd806b06220ca417083230eed11be100850d09f215cc127852b0ad610cc2374b4d817214cc1ea809b035208fc10a85ad0c4e164405f4b1f813e2c7a5a5c4af08dd2d26282823b16712c7e27a80c9163e1dec59f8b3784ba08ba58fc231079e0f1c58f87750452093412a87730ee21dfc2998505166d2c7e118826d045e098412c877f0ee2141459c45878796161a588c0a90191161e2c386270c4a2c4458f8b478ef62cb61eb83ee963f161c313862509ea2cb45888b0f163e08bc46b877f04c22c32588cb2d09ea147c0588b0f013e1dfc58f8b108b0f2cb43ba85870bea2b143bd83d707de0fb42a0851f0efa0ca405b80450332023a5a2cad90a912d0e313862496830f5411a80b9017d2cb65a083dd07ae1c0c596877a96832cfc3bd8b3b165a1c0a59fc57907dd2cf62a48ad915892cee1058b2e8bbb18742ee437986ce0ea41bc8add15892ce61e98531166f2c3c2ab8b358c4a189c31a4b33817e0e4c2ab4b3184be15a2124c53d0a120f6c2b982490ad12cbe04f80b095b32b64312449d8a120f6c226840d0a7612742b34b2d841613d41148773165e1dfc2848b2c965f14cc1e383d50486152431286270c6a155c2828b2a965b08a43b9853301720dc41ea83db0ae614ac20e84fd0a7215a4118824f0ee206a410a85ad0c4e16445614b1f8e061dd458f8b2116571dc4594c0a301612c9e037808c88df0da427d846f08192c9616683a696430f1c27a823916422c8e0fb827296430f542da85b70c66189c2c78625158e0ee42a44b1f87aa07d41038771047209cc2da85b70b7a18cc31385fd0b1e18942fd8ac7158a0ecc1dc8779163b0da41bf84f50a912c6e2fe8594963309cc58bc58f162b18cc2da4b13814614440f64b118ae21dea587c5310a912c3604f80c896170f5c1f6443d853a0df221dc43d08760e9a584c53d0a2215a2021c0d5087a010a236c0d700b605540a3415788da016c0ab8146960f10042444b05850a08ba581c5090a5104f602b813c9603036427681b28b8f17c42e34aff86060f022d1c28b06e60a62021c04301ed15fe26584888afb1084073446b8b4611ac57240018afa000220cc57f00010a6e145841906e60a6a072c0d301c918361f8860d0c3e1802072c42101c92bf606980e4855f0a341574afb80860e9a06fc0d3005a058406f4af98852038606980e08b33187c2cc459d81a6052457c458181a600c421580e488d716042ce40f588d211ac1e040ab881a007c07a840d003e144c05581f095f300b406f4af788522bd60698af481cf034c0734af5805a039a579c28d006210ac1554af181a6108407045a18c3e1682577c50d0a512bb627681b495d7034c06f4ae981a600c421580e295cf11d402f8146891f0594245c48b07ea123a572c0d1006e03aa571c6330b1d2b8601a842f01d52b7e1b483a69247041407d89228a830f5c2ba83ee864b0f6419242cb85960e9a29fc5410a7e1032238c0d30856039a237c47108de0f0256ec5f515b7189c2ed4ad98c4e17d256bc9b9025227ba2b1c3db074e158c1e0438d87260e342ab4ad587b20ad4172834906410c9615a832495a70b941864ad1840e02d2567c557159b16542fe863a959710b4232849a9593014c16d4ac784722b0a562c3cf07520f0c1f24ac3813602fa560c05d0781) (ReplayFast.packedGroup 6 0x2ef61348bbb8a7a15a25dcc5d70b252ede1318620976b0ed42aa4bb38772155a561cac100d11dc65718b550ee22b0a5d8c40d175f0b9c24f831e975b01ac03787c105ca12c41914b9f848a2e7c5904bab856a0c825d4c063003d07ae27f850903d52b8615882b515c107ae0f587c8974313d45d04ba785660c52570cae10f812e9603580869747108c2444ba185260dd25cfc63b1636030a56ec4a70645177e56e837485ef0a541bb82f70b9f173c2ef4b9d8a62155a5bac47909852cf621382aa960b14dc11f8ace95c30b8c18a4923876e0c52319c0a5012d189e20f82aa8c4303c40f8461f85c60c4a30ec2b505b1186e19087c08c2f00ac1be4611807a0e9a307c2a506f5172e2e985ca8b53028c2d445e387a2178a305c3c71679180e1e78b748b1f0f3c2c7449d8ade12721bcc3c306f111c601684708bf70f3c2fd413d819e04f2300c15f160917f608189228b83042c57040c187aa03021f4c3cf07d103ae06780ea81df033c077413f81a204fa14bc28b052d0a661458298862b0f4418a437586ce0dd21f3c3cf07cd155e1e98556818b0f5406240bd87aa02f2061c3d5018515661e985588aab0f4c2aa455d87a6157218dc3d106350c661e8831886270f44189431787a20c5a2d8c5c10b6117ae2fe85ea8b1717f42c544198c4210622e2c6210b89173e30b85ce8b13185c2c444e98c3a13a22f2c61d0bc9169630e85a48bcf189c2f345cd8c4e17322f4c6330bd116ae31985aa8b6716cc30845f18b66182a2c1c5f10b050fc630f83f08003187c00045ef8c3e183a274c61b09d10fc630083f08bdb180c1f843bb8bda0eea2f5c5ef077517a62f483ba8bcf17ac1dd43958bce0e522f2c5e5072903b606780ec87c30f3c1f04b9b813602fe1ea80be87c70f3c1f14b99802a06d22adc3d30ab52b1e1ea8ac6972f081c594429b804a0a6a576c0d915d90ab614682ac812f0dbc04b40e381a6038a07bc0d501ed0df61b4837c85d70a4417542a9851a0aa2155c28d05550c861ec832085770a3c15d414781ae051a191c3d906450c7e1ec831e864f0f64193456d87b615b22b3c3db0acd06d606c81b4836f03640db41b381b206ca0d7c0d9035d06c606c81b095a3028c56840c787ba031a064c3dd0191032e1ee80ca8ad30f6c2b4456b87b615aa0abc0d702ad2b9e06b8ae69727007c04e80ae819b0f740664abb867611e455d45e3817a0edc18a45db8bea189c2ed85f30c66178c1b38375072a13d42828b930a492e561ec82b5074d0fb61eb835507d92e4e2b787c8972318b42e8c5fd0ba10d661eb8358971f14242b78b30971b028c0594b3187b614f45984587813e161a1f2c3cf07c92e2e1d182dc97132c5413849f18b6a09d22e4c61d0b9118c631983d30c62155a2d4c50d13e2230c2d48ad0970f14dc1e982410a0a155a599cb33070e0e145674b858a1a081c2954b8386de0e9a5c0c51107b61244132856c86ef0d9c1bb477b87aa1dea1dec3bd074d2dfe30984c496fb07ec0ca827696f314242934ac387aa0914561477d87b61df25abc119124917862fe85e08b1b17042c645d38c66174a586c3d7161913ce29284f3093910f61b4843c969f17fc2df82788c2b185c30a4b47874a149a595c5b504ed2c661ea8b18962f09cc58b8b4096232d0c2db4acf87a62b3a584c3d3169d16a616783a683d70f3c1e385310b5107a60f483a503d52b3e56780be84b30f7412c477f88f2287a3bec25b16111dee05f8779962e09da3bbcb1504e916b631385ac8eeb0d9c14a83748b4f18cc2d343ef87ba027c064827f07dd1dce31985e307291dc61dc8b208b7f17042df47038c72175e30b85d68cd70f5412287728b53155c5ab83e48b0f0f7413080c88117161c0458b2a849b0f5c5a3408b81161dfc126877b167e1dd42d4853116a618c431985b5047615d433542e1833209d2126c08b0efe0b843bc85f30c6618c4298824d0e062c845bc424d85c216a458887790be618cc318808b0efe14c42bb877d0eee09343b843e1875a0d041f04b7b86da0f025b6cac1003d2c465b687030eea022c3bf823d16222de63b8858716512dde1e184f706f12d1e0548263019116a62c382e10b522b343b845a996da1c0c5a38b3f0ef6022c2d4877e96db161c5974b47968e1dd45bc877105c2161c566c50d0a4d0fae2988b2086b30d641f5477787ba0f4c28285570aaa08c424b877700fa032a3b9c531159a2b0a2fdc3ad06860f8a2c7c5b50b7a18cc2fe858f0bf62db405f45978b82165a2d4c2451621161e10585868b2b18742d4458783ea1dd43b987030b0e1654045877f047a2c443bd85750efa06642988277162a2c82588c08b0efe0b845888b771641161e3ba87730e0607d42c38595840e1dc22c3c08b0efe08f41e9809b0a622de4590877b0c6218ec1eb86330bfa0fac2da859504ee030c0cc806f0b0d2d9629b8b65159b2b345904b7981161dfc170853116a62dde5ab877896332c6405f46258c4e18942a54b758b6a16f431985fd0b1e17ec05f83b307c92c46045877f07a60b841dc8ac316221de25a5c23b16962d4a58acb150c612dce1a18a2c8ee71dd4045877f07ba07d41e9809f040e03243b882310a0a2dac3b98537169d2dae1ee8b0d84ba2c32045c2e10a12022c3ba85730a4e022c105877484ab0f6c12a80c896232c442c7453b8a76)) (q (ReplayFast.packedGroup 6 0x2efe23f854a975b10a4073443787620f9221ac437086a0e9a5d3c5050c6318c41f14163884a058c0734377852a0dda5d2c2b506a20b725c9c34707cd2e3611c809b0c0609ca5c1c0531447080c5c642018402143451146318c6217ca16cc45705b10bde1d582f697032d0c2a44b7980fa1f725b4c7710be52cde14883c0960b12942b54ae9808e0232511c57716b5235e1e183e28f9313dc5b347c784a612c42b54433886614ea3e2c0b9048614dc59947c38ae62de22f6c5ed0b8e0a5a3e0c06f17b60c5a3d2c06f017912b622c852c895312b4254840c86a7125c2988b5517aa15640358231019906ae0d583530f4a0df41bf8427165a2c2c5e782d30f7f147c05b47bd85760e9a3d2c1ab06a61c6e5858681860e0df21a9c1ab06a62cb22f2c09b16090d4e1a9871b013e179406380af0b97009c5e5435b80de2e9a1a9c7c30bca1efc1e481ab16160d4c1c183ab0f7a0d3c1ad87c086a706ac58583290f8613dc2f287bf0792172c3e0834f06a61ef43e3829508f2173e1ba85cf05f9172e3e185e50f7e0f24171868086b70b8c19481ab06b61f1c0378479062a172c17d468183562c2c1948541172e15c43e387a50f9211e41f582fb0ba218ea2f4c5330bd117963e181ab07da1ef4585834b0f820acc1e883ab06ce179438d867f966e2d422f2c1ab172e15c43d287c90bb7026c1f585050bca18da2d8c5db01790c8657180c0854f08542d8862e854715c45bc41ab835619fc34082a705460e8c1be837f084e083405b80b1009e02745d482aa855f19a41f242a783560a8c15380b70162185c0508054854f0a8c0d5837f06d20a9c51180ad00aa00f428a851f11ae0e9a153c37f06fa109c1538bce854706ac1bf84f506fa1f141e3843d05461efc19080b70162011416982cd073e027c5e8871b067a14bc2a482af15bb16343174321835610f43df837d05461f1451182d3059a02b419e806900ba016406383210e361f04560c06f1295288e0d5837f06d219fc34080af073e028c050809f0f4a2e4c38d822f158214f410e851f0f9209145114ad38a7a15b2513c2b5063d0e8e02580a107e50b261d280b083d71164106852a80ef01c403b801e835706ac3de87c50f860f0c1d481eb0f7e0cdc14a83e30bea2b6c1d141eb83561ef43e2834303d606ac16487c492630d341728adc85931f0c3de8b970f4a0b241d483c307c617cc2e98ae316b2026c3e4856f145a0d343e082b3177d24361a68ad28f6b15bc284852a879f14242b341eb8f8e1f143e183c303561ef41f085f515b60ea41d182950f7e07ac164c71b013e19fc34080c717c202c401c820d00ca01520f5c7c503561ef43e383410f860f0c1f085f515b60ea42fb85c907460a543df85f90c2a17fc2c6867f0d020f3c0f58be1041a0114164808a874713dc1ba4397874602ca16fc505173907ae16f87c30f8a0ea40d587bd0f8e0d041e183e30bee17242ff858d0bf2185402282c90116012c02785f503d61ed41b182e507b219fc34087c516860f0c27b8397074e0dbc5d4439787b20e5c5b483c08f6b1f143e183a903d606ac3de87c706820f0c1f185f70b9219fc34087b508820b1c15882b300c61f0400f83d917051ed63e283a903d60f0c1f185ff0b1a14ac2bd8bad010d0b26221819705920b1c04684c5052a0ac4159806b09221efc3e082e5064d0b7e3e287c703561ef41a087c307520f0c1f185f50b9a0b7c3df8479052a0bf216fc7c30f8a0ea40d587bd0f8e0d041e183e30bee172416f83cf07e7083405943cf8f8a06ac3de87c706821f0c1d483c307c617cc2e98ae307320e7c0518be30f4a1ed45ac87c90a7a0f0417283630f822eb41598b8085bf022c0d28443032e011c164890d126624b41b9851d12610abe034808700ba01641e741ab8f8a2f6416f87c303561efc19e8051009a014c0228457055e0d443e082e3172e1e941e183a907c617fc2c683f30e36027c5d280c687e70ea41e183e30be6174c57181eb16b2026c03787c901860c5c2b78231092215aa157cb970f7e0cf40458a2705b22ba415783f301ee273a513cb97067a022c0218aeb139f289c4e780ff137506ae33f868100a201341d48063003e027404b822f0356088410c87a516a21c6c5ac81eb179a1f220f5c50d0a1207ac3d282450f912e861d280b495c3175c2fc461b813e02d22edc39106290f3e037861a85bf1f0c57087bf07860ea41e780af013e1c6c2ed832905be0f8a2edc0af0746176a570c67f0d022f8216fc5f515b617cc2e9845705be0d443e0806f09ee2b841ba829305b5176e22b82dc85bf17d456d845717420b7416f820707420ac414987a50136176a5f1c0a3013e1e9438d8b9b847e02e45cd4bd98f861f143e3834707860ea41f185f50bfe17345a1858d17b20d1c33f868117c20114029808b032e023a5f0c0af00ca018c0508b9297032f7c3e483190bc62e0404d87a497bf125c5eec319062e0e445edc3b701792f663df847909ee15125ebc3b505f52f565aa85d317a714c424b8555071e0c625d0cba101652f461b483c106fa00bc1818ac2979f0df401782aa979b12942b6407980f2031a5e5c05900d12eae1a88baa97930d6c5854bc78152098c0644bc58b920b1a2a2c2fb076a15125d0c3a3074a0b6c5d085289787083c1174bc189f60a841bd4b0581722c125dfc06f0bc5) (ReplayFast.packedGroup 6 0x3242152c2a518a10a7e1a682e5061a0f6415a8baf0a7e121414f890c8a7f103429f8b7a992b0ecc1f14c938a22093c2b54c9185c6323e03785b097cf164c57185d70be62f9a49cc93914d203f453c4a8784ca2a1c0f84b6d873202845b64c8d85720e9a645c9c501f6275a644c18f04e9321e2de866913ed32162c78274990710ac1564c818b66167a616c25718590abe15785bc98ff026c11c80c298fb2d7c5624c01847a300248fc91f0989176660e81890f3d00fe01f80f6817b17642cb80bc98f713642454c7984721dee04d877a989b31342fa4c778b7e09d263ac18d04e931ce2978b8096bb11ec2a340bf96ba02fa638c4ab189531be1e58c218a6630842a44c6d833201bc6054c6b86060df2634c34b1615319e033822e98cb0f1c1f24321864216d2261c18f0985318e23f8bd7177d318630a862a98bf08ac0d248e7848a239a62ec1930f3d316e30b80b298b3144412d8ad298af2c441384bbf879a2efa62ac3cd16cd314e5b38b1104e511d623a82ea98a314fc1e04c4f89222b4a1adc33905c60d6a626cb430a8d16160c78278811b16140464c4b8a2209942b64c498a2209945824c478b120232622c5310a6620e2621c09b187d310611e8239105530fe1e6847f187b09cc58c8c3b8b6e0ee43124c3994e226ac0df8aac854f0a9c5b34c07887603da4c4c40708060a444c4417f9826015401d817e84130df410480b700a600ac53f454387ea0fdc2a142ab85a6185c15542fd845a122a17cc2f9075e0bf24d2ca3d1349189e603862a85a30b443134c37845a122c51b4c3580de0c52053c1e903e2029c0da4c33947a26944c3899f8372267a2f4c5110ad50f561ea85e89863016c0344c2f88522bf2616c141030530ae1ec82b515bd01ee03d801e98531dc431146a595b22d9a192c3510649094e1298b0485f711fc17d46a38d461a9400f45df8076015219bc337052a177c1f1436586460c9c15a8364984f11fc2a34545968617341e6847f0a89309627a837e980308e411a87fc951f2a3c6008744984709c4588854698432c4413a4c1f832606340454c1d832a063c0454c1b831a09e25ebc3b117ad306623c85468fc71c9c03787e2982f051c1fa80e6967b0a3c1b583a6950f05cc0b7856c94ff0df459e837e9493292453f815102962a1a53fca9b029e29fa04bc09d012d30561cc80b083df036406a81ee980308d46004c13807230460138054981f0df416980ae8bd302e42f44c0d84ca144405182030c4119263238649003d2f6e1be837f084e2f6c1554325894e0c92601c34f16150dde1e48376980308cc11b8738979b0f345e64b9f81362e7a305c4f70c152a0611d8a8097c70f6c6014b538a622d4a522c02914892cce24b8be30ab12c6e298823d166516be10a85af0b5a2c6c31a8c0098172d740604c0987c20d042fc8c078c2a131a196c32d05660c4a602c2e314b5300e1b5828f0a120e9a345c1a913051a16342847908fe1a2a342c6e308f61a12520cb43161d269e10585090ae614aa4c4c54307811f0e10587c2925b014c16d49299306269c0dc89888bfb0f0c3184117822e24b42fe8a41021a24a216dc28d051e0b6a600c0b917ff090c5fec55717f30e4c05f4a8395922a0c0a88a7c9593052c0a78a9288b70a34147845b159129d61ed836b051e29462888bf8925b045c4968a5101fa29d216cc28d051e0b62096c12d15e12fee1b5828f0a1a2fe605183a697ef082c0584bf580de25125f9c56f079d2dd619f8b7497e30d4430e40f181e22fbe12b81f08a9f064426145478a8e0ec42a744c388f6130a5f6c24504861e8a5f5c33910a52fa607881ee8b83033c2e04acb917a23140a588c094f722f446981511189249e22c857a81c71084099802901c523c61718531124d23be03788a491db29ec3a948e784861fc246dc3111595236646d88e711b2043c47748e7820a03ec47348db91b623c407f88ec8bcb14142f24aa1875a214254fc3c70f892a3e11e823b046e1ca23c5c3db07ba1e2c1ed83dd151e1c241218798951f0f6c1ee8235046e1c52540c24504821cea075c03501d529ee11f883889d300dc07543bb89d20eea3c5c7890e0e08f43c540eb886203aa536c3e707d20ebc1c1831491af0ea446b41dd889217c42cf41db83ba0e4c0ed4a5b85660cb418a4a4b838a06ec5254a3d947a07140dd8a5a947b29840df8a9e894325f44e281c514350c3625082b9063d0a96172834d090a0a941864a3185621244193441f85aa107c01582ac8b9f0eac2e749f7875a0fa2493c331092e18e42aa8385071e0f8c57083128c7318e431d85d70cd20c4c1c183e2924328d44fb84bf1461247e30a85f8822f24840878105022e247a490c921022a03fc4934921947a2482501c9b3139603fc5014a49949229b40a68a5494bb07044d54a59829e25da51ec10b1479283650681b9136d29160958aea93432a3c52f8151155526764ce89a11516052c52d49a1829a053c525499d950229ec0a88a44930726744d08a5d0392260a4d0c1c7038a26824cecaa1133a072c52c4425884a03825f3c31717cb0ebc1f1403180620df25b4cb6907c92f8e1da831297c306c427884ef0ad12f6e017837c82c700b40b140c987ee06c2052c0a501912f661718316979f09440664bcd88f214cc2a54bcb84a615aa2e7c3c9052a173a2f5c5eb0c59))) (q (q (ReplayFast.packedGroup 6 0x16fc13985af84622d42043c3d50e6e0824404809f018e2d44585806b04620ca459780af03ea011413980870b1616f21eac209101214cc10780bb017208d41ea882919d220b41358bff0b5e16d413981bb12dd0f5610488090a660f1c305882506fe13d41bacb670c4618b4571866916820e1c63242099a16082459d8736841308244128cd9102e0cf446b85f50be60ea466c8817041220941e4836704521fec1ea853316862b6c1e484f706ea0bbc2a6420999b2205c1048787045a0bf406f87b101ba11fc4df4cd9967e20a4687843d101e0dfc27a82290ff60eb41a183e90bea2d0c66c4d0f904a2cfc41483a918ca17d45a183cb0f9208a43fd4d0d813a02c2685cb3f105134261bf88249a0f036406a81e89273341c51f810b1271341e06d81151271335e286820719ad341602980b49a072f8c36d4079814201e2680c0d901ae0892613c0af026a02c21b6c36d03692e466138b9105f50a9e11f82a699ff0a4c1be4cfd8e8606a439b4cef817213dc1534797983e06ac0c5c18b03221e5a675c9f913d207044d84bdd879a0bea5b6c44313e529461ed8a508c230284308448f838627a2184c309091d289e04e8b6c893f127c513441199de10743e14373866a2f7214cc02108220b041b98299192332442254bb382b229125c0c21f0369187e24b83350a622dd4309838f8ba62d5430f838f0aa92cc629b80b9048616ba157c2af04e914e628485711661049e0938054893b127429c8bf2962b07dc67542a78a6606a415344c1973614cc57184c084d309a45a844378b6a10dc2c78b55070a2eca429c26317011dee58a8b868c2f07dc3bd45ed8c2e29fa235c28b0bd904f6235813c83cb14242b5404183ca0102197c1bf0386270a021ccf91389010602180f700820e9a006c853065e2192002c00d000a015267dc03916a201fa5c0c0a900fa0332155c37f06fa109c05b82ab161529de1d98b80821b04340e281bf154504364d481b9134503f607e810d14ed33e64be81bf141533de00c800b00d133d60d78095015d3356316866911ad095604f8254991f09441434bcf813e2f3a5cac4ed0361031605c809b047e0312209c4130b820a5c2e2859a919f0ccc600447388e6051a466c8cd119e0f024c2c3dd166d0c5e2e98b55062d07fe0ff8b288f7b0df427e461d805203922a1c9850386298a21dc43b0f7913ae275854309f918662e98ae3191d0d261a4861c87070f1419e83e68627184c30c85d30cd20f9c1f483af07060c4a4d5c9ab15720714538455d86d21572381cb95185615761b684fc872714442b6431786320c5c1c78bb4817b0ccc5ee85f319aa02f218dc0c301820e441c983b707720c6c381855c97cf0ccc6678be7192b17cc64a45678a7a159a679c007000a087c0a98147080206d2678cc9d10a60d144384cef841614aa676c23b0eee2d4a675c23304e533a62b88b2c83d714242b781ea99cf06645a78b9299cb125c4a84ce3847a3332349c69303df028c28681ee99c32b545d7817b02fa07c23e3c5730a121f1a66fc43d112907be10381ee99b7336c46b4c718a7631c2666cb5515c6333264ac0c301820e1c64a4cd7970a149c20e8cd697bb174c5718bdc97cf164c5f385d707060c6205ec3e707d20ebc05e4c01878e0f9a5efc333177332942f98bb88c1f13ec3074a8f98022a3a58dc3a917bd0dde1d583768b5323142d445db878e2c6a1e9c3d30bb5094e284857304a50c561d6831499bb0e3c2ae4315868601bc18a4cdb8bea2d0c3e446a5878e1a946324cd9878e2d9a66bc4ed09f92ffe05c8b5515c614dc5ff4acf81362b3a662c239047a209a5dcc06f066633141f483b3075e0e0c0608bb9186902f61c380bc99ab0ecc1f340bd80de02f418b4b238bfe16fc5914cd38a1233462588cbc8f8301bc1998cc507ce08c42f9856d15c6174c24887c0958f2b142f98ae3158e0ee43054caf83ee09da63bc199172631dc2ff4ca7994e0dfa20fc771195d0c561598314855b107c01582ad084e14a2667c3331949333606080c307720e32665c34313ed332627b8b0e998f07f413c4cc586660f9c65285f2998709d4660cca50b69178e199806f075a17ec15985f3062a174c2f14cbf83ee2e3265ec25f15a532ee19884c299732c641398b8187722e042db4cb7894a2fca301c4590a5510de11e85b50b7a180c5aa8669086e0e3265ac531169707dc5a54c0988863022659c4f716b932c6122806f06662e7c65283b1195f17cc1f34a41948217d2656c42309f932ae5d6860f01cd32a6298854a8ab7156c1c78b32994f13d42374acf8a0a2b3a652c5d315c601bc491c0c301820e444914ca389621fd25afc34716be0fa2229c7c50fe1113e229844f08192cde1b58b3699430f1c2a54c9f868e0fa2427c333109d32761a1834710a9288e051820317d1012e0258a2299370f1c5874c99840603c2191c2e50645325e248854e98a32b642a54bdf87860dd2486c37f100916c623d854a861b06640c687b0854b0da41ec82e5069a0c34152453f866601bc242c5d315c60ee41da85b089070f64172834d061a243424284830a7d01ee0378bde80eb01d403d47c198a21f02648c5c50c0d1f0619987c097bb01bc5ee4c5187220c62263c191098d2f962588baf85ca0d2451343158b262b8c2eb85f317ca0c525bdc333078a0f8c2f98ae30ba6) (ReplayFast.packedGroup 6 0x840a680db0046258c4858bb312d1008e06d802300020b0448782bf118226ec45e88b9029200cc0dd89b309da00d418083c104422e5c0d84035804e01a400a8b97160100ce0e489c2804700041608021029a22fc011896f00462ecc0e48916804727e45d9891c800300840a680db0046000406f89b08003008c06f80230042036c0a48001135a020c01981711282015c20b846302de05cc4db89c1096e10b401a82f105ea0bbc4dd80cb01a2170c2d085ef027e12644e2823704860a14270875081a3258c4e0842d136e22dc45d828b01a204c408d81190c0a17bc1f880e90a6a126208cc90f138210b42248119136a047614081a509c2271208dc42d116e22ec45e88b9004e2b0c29780e90c0a1112074c0d10b4217bc1f8813f093208441098553077500d620b8035052d020e06d8001135a105c1768173138200d40198296806b10b425b85c70069017614289c48003036c000890f0216047a000c083085e036c01080230882052408d89b5050201644a081a5004e02b407488bd1172105c23180c712c6000417682f100d22b0c4dd805d000a13441678185074e078c2b18091843a09aa000c03700ae03a414580d108d60a5c27385c30b32000457280ef0122024c50181cf036501660138059182605e44688baf00d1046e013842f08820a4c0a481f5021211f4572894100b2304c01c8069165e0d2403f408381b600ce01289628047008406d8033004600944b18083029a04ac0ee4083829a111c48a40338042053406d8149006610bc04189b1139200b408e8412810700cc2178149010604a408d89cd005a2eb44ea81c912c9020e06d8033085e10b426b403381f200840a680db029200cc4d88447005a07745d689f9053225a2019c03303c203e420b81490106046c4a1844b005a016430380690b8a2312041c0db006607844a0804982e226b2019c0f908fa105c01080db15ca15f430386090b8a160c14b82ed0106123c01980488afb03e420b844a89af26b40b989c0891f123c488811b121d123e091812b135911f620b859b09ae167a0f0c0f9023e105c010814d01b605240ee844703c20bb46488296888f05244d88029025e104e5d689eb13f207244b441e18256172c4a041dd8292243c48a8129005a245c5d6891d0392242a08fc42f0582008c20b84130b8211f40ee408589c2069201ac609088900860f089dd023e277c04280db135e052445f8035025e04a4489802112cd00d64f28417057a2bac070800700520fdc21089671226278409885c30b3200d20f0c0db135e22fc4f281c912cd04c601285a2823f036c4d780ed829211c2042c0db135e047c0768129117e02144f240ed81b616744d740358386276c0d981cf03c2271c01a842f021603b2042c08512cd047e06d89af029200b4575814901b626bc016811f1226259c01089df15e632ac64140218292036c4d7802d13b22eb44f284150042171c304813101090a6e2108af4826303e408e8131138e278421782c1097e1122010c0210292036c4d7802d175a279420a85a3058215f44f0411f81b626bc23b81490052038c4f0840f11a6276425f8bad13ca279c07c811f138e10bc22386070b8a123c1bf82ed1906259c14d89de93cf0524491c02915d5234e06d89af02922912468c17519f523161768296891b0b4c15440db829e123406d8966891b053c24689e50a3e279a246c4770396123206dc0db038a23064da814f13b922fe0a48af689af17142f8829708fa1122246ca5912cd03d62cc85c0810b07244ee4083891e05244608acb117e021404180f509190216461814b1171020e04189690296258a041c423010627e40e589b081070524245814b010a243c0138082810b021426b40838292052c245806900b2250404184d79376135c4e248bf91822b2c0a4848f117e26bc4b380f5091a108c0e589e49183058c247c149091e230446988d113c6052c4df802d12ee2b0c0348bad002a28dc49181c3140923060a48151029a26bc46088bf005a01a45618015175a248c46289da92470884278c4f1036923164b381c313c9123e0a489d913ea2314461814f136200b40348ac3002a25a4016892315ea2eb41fb89f9036a123a4b7c1c913d5248e4b4802d04422eb44f481c313f118862868620905b028c64c42a994fe0aa2414c5970c7a164c2eb806f17a50e3631a85910a6e0e345a045d58baa16444914825847a2ffc4f8481f817202fa17cc47f05f1205e59a855885f70b8c17d44f38a1213ca407c5090ade12742924809990e09da03cc09f00f202c4057820d18211fee04f807d018d1ec65da832c8f0f0a4c162473780d61cda16ec45d05b91cde12e80cc8c630d0c3184209813e031c0ba8b50810f08240438b6b0ff5082610488090e6e205c03387b1061a1e1c4148ce9161620b4194834b047a330c40f47878412202404387fb078e1e1c2ff85bf18ea08c44074817810e1fec40b882510521e1c19e85f50b9a2d0c631896e904b1cdc104880919d220b411e8531102e0f3404387fb104a152431785bf18ea25be11587b0904b13d427b8d08901f08f4416853d0a1215b43e084b1103d1e1e1e38ac5070617ec4128817087a203a2f5c37f0a3e0aaa1eac53306ce17ac3e4408787aa1cdc04381f5165d021e04388290a66182c41283c707aa1cdc3c38c2516cd1e1e10488090c5e)) (q (ReplayFast.packedGroup 6 0xc86118829b0016007400c80130496021c19a831b97720c561288648851326cc10bc1c513f90316060829b167e083c14483d717f61a5403780c50b26175c2c880b90a66085c36482e306560f3419042178a660f5c5fd869500de031418d86d7066a085c67486da85130fb432842178b2e18f42c985d7092e090c66e83188183030420783bb0536085c05c823507ae2fec596857518da021a10bc0c1081e0eec05c829b165a085c33581b4842f02e411a8c6c836b15c42ba87008183103c1dd831505360f4406082e3079a02e4146837d07aa1bc2060c3150c7e103c1dd80b9046a0a6c146828906fa1bc40da86f900de03042c88ae30b2e16b45a185b50c7a105c37e8537079632a45ce8217161e31d420a84630902140c280860c882f02e411a836b051e07ac52886750d4207ec0c98020836b0c5420783bb017208d410781b50d42026c0fb8b18836b12d414d8403080e0dac00e828f07fa29445fd82070a1a1bf42598497036a23ec511841383fa19d2207c3dd041e0d641f9c36b13110fc627b8b4887db0f741b58b2d0ae226221ddc29b062a197c2a0866300260064005801d07ae2fec324823304da083c20183fd19d2199c259826b092e288218ac29b062a14cc1e383ed046a02e41c4c58f077609cc1c38c650be617d42d5838887db0fb4299828d0cce08dc1c584f506f6182c32d43ed97c60264147836b14a2002c00e801900260eec32482331646233a1ddc3c70a6608d405c8b19168216442d68389968608540de8b66862b0d641e3853307ba027c59e83890be617d45aa8b43062a2e1c14c87c90de90e2656283dd17f60a341be869d196a1bd21acc09f17c50c861e885e7071230d218dc57506b103a610280e8862b13fc28686a9046e155a183c5090ade2dc2178c1a904662a7215fc3d7166d0a6e15f869b05e21bb414d8cb50d950bd61eb8bfa85e30bc467486ea85e30a341be86e905361b2c1b5828f05e21bb45f18a51013e1a6c563865685e30a341be86e905df14c430542c3930624a40dd81bf14c50a6e14d869b057f0a64374840707f213f427b88d517f50aa6099861c85370a6c59f86ea85370a6c3768299080e0fe427e87c285370a643748b591676195a14cc28d06f90a5e28683dd01522cf2123c76f00de226a0acc15915f1084e5c580b484230f1c66d41e78cd230020f1cc65070a2e72064c0c915f9078603e835e83bb125c5bf41ad833208ec0908b2a830b08e411e87b282f30f041808ac282571434102812a82ef143c0d681ec82e714245694023804605be1068b2e827f064c663413d8a222a1a098c56f189104ae2ba8602823f0cd408f412196aa174c24b83350ab5046602983f280f301e459f8119045d046e50689fe82332c2c1948c03179233a408d8b3f0fde1f8408c81ab047a32942da8cb504ea021c5c18c1e8237046c08ecb3f0355046e08d8b0b0652300c5e483ed04da066408e8b83034a16a208ec199065204745b5811f0c3e1c7a08fc23d0215047665a87aa8237300c5e48ce907da1f6c59f81ab03322dac3f1848b08f227d44a781a502ea05c41068b83143e274450a81d50f6504665b58724818f027c063410b892e046203ccce9165a2cfc58587d50aea06ac19487d300f20d2c3e6849702161c7411e8119905201bc18d410b99d21f5459f81ab16160ca459685750fa601e41a587cd021616d40cc8b51046209c40fb8bc70f4d042e5aa8bd516a601bc3d38bc70e3901e659f81ab165a15d43e98199161633a43ea87cb09160d7c23c80790e3a08f450f89f5034a05dc0ba816f02d203e44a78a3513c6274424a8493027903d63bb855881db32d43f740e9815214345db40db80622eb2068c3a10a0e2ec2065cafb08750176123828680b301bc18a8ccf1929015e0d18c8e809306d40f6403d8a1207942198568805f142424e852a8047027c0638c13015d0086190826e800b106c26484888003036c0118149004208bc00089b9117a22e400282210121001606d8023000a23044b181bb1365008606d80230042053402e89b08047001400080ed141e05240168bad144a07244b84005800200840a680db0292001457a80df08562b5a002c023081e26c44dc802f007a26ec1838005023a03e409089ad085e17042cf85f105520af422540059376243c1698004807b00bc45e88b90092243c09a80ad007a26b401d8055059a0e9c0f38c06807b04d41408059034a00bc05684bd065222f445c840f0882118c23b80570c0a032c15e80550c2200f428c84e2819710bc2224057928200dc21780570b3216842f780ef027e032c46d89c08197083c2528177136e0334540823f04661d4a024c4bd081e0b0c0408941009205c44d680cb02f22702065c42d089203d430240498216012201ec4cf1389008e01e8022812300bc57f8ac2807b024423889ee800300840a680db0292000401e802301220a6c4f940918252037a011c9b1137a0a0409b8023034900f600080db007a23044de829312c606ec4d98033083a020e27687bc807b000401a8149005a2eb45198a13039225d201ac1490535008e26e89c4800300840a680db0292000415e82c1057e008c002c00501be04a40978914800b22e445e89b1121e26ec1408135004e06940028055182602b42688069007600f406381850c220c042b181e301220f02011c0010582) (q (ReplayFast.packedGroup 6 0x406356822b035503de0d1825303061b040a0868c811b0f1c06283330a6202345dc8c01173e08c411e85f30bea174c2e680f706b604040ce818302821abc34882010d5903de07b86b082030d6c17d86830cfa08040d540f786662ee411e82290d910236046864c818b0ccc03786550c9a2e3c3338531016a1244046ccf7033a023205ac3c505c618e41c785550be60e141f1408d8282002c00e8019002630b40c1864904620b7c31d8669119d017602e83df06c2004c00c807f05360ccc024840307f2121c05a808d0a1214f4062895d01ee198c37183c50f8103de19980f7177202f41188c4e81ef11e432a40c5866601bc32a86630ca232f40cc849106262dd2046c3f90806121c1ef83610026006403f829b066602342bd8abb12c201bc331405d87be0d84009801900fe0a6c199804908060ff405a82490966031403786550cc6017433340c587f2100c243833312ba257c34280c50cc6040437140c58972066c4ac40b587f2100c24386b10c9a1af4037847912b901ee02b8049053601ec05a86b10d7a01741ac86c0816b0fe4201807b090e0f7c1b0829b066609645148685044e041c2bd8a2c811b1b8c2bd80c50dcd01ee59d829b009201ec0f283c706660ff400983e70be617d42e98b550b9a0a5c04686950d921b6c16f82fb0a620e3c11881ab092205040ce8183030201ac07b8c0508b224b4362408d8536012459d807b078e0ccc0f283e70be6174c14b85f50b9a2d5408482fb03ca0a6c19983fd0026027c39b8c0517b2124412e80b516a619f4046869682131b9c5a98698816b0ff4009868d0dba02360a0819d08b603dc0c0407b8d5a233c2f98b5500f60a5c348407b96a60c1c360405d878a23c202cc6130a9d015e02c829b0666015c005801d0032004c03d806f172e19240468653075a042433183c707c617cc5aa8b8f0cce02d45a9805d0ca104261d68c9f0be6174c5aa81090216199a084c5050585023614d807b00de016400e800b0026006402b8333172e192420183fd05b20234331864101ee065c08586670966125c18989d3098a04240d68a170416194202ec1a30aee017205ac1f50416083432886410476064c404407b8026006402c807f0536015c4528bfb00f6042c05a86a9114a2fec1998bb912a602f411e84970d2a15dc04340b580f6004c00c805900fe22945fd829b0666252c1ef83fd016a0d8c04680f712862ee4122823903aa1b6c1058946816b254c19985771772091411c86da80f7004c00c805900fe22945fd828d1292002c203801d0c92092c5f18b3d00f606dc16c80b50ca62534160890900aa08344a381d303662512125c0130032016403f88a517f60074005864900ae026408581b78026006403f88a305360f44333850500f60b6432982b3075a0e543b985d70be6296c1d785fa80f7199c14d840307fa198c2598ce480b32dac02bc29b0092016435e80570d5e02341998c010be6101c1fe801d0032004c03d86c106b229d403f864d036e1a4407b806f199e2fd40ec894280f7174c571807b024216bc32641d7892e14142aa405780921af414d80570be6332a02bc2b30666174c0eb831914b6125c02b83af0d821ab418a82da83af2d542e9806b00de19341ac8297179e1b04348824b0d590166024829b05b21abc14c86ad05360124199828d0032004c1058b3b06fa01fc32686b511de01bc02c83c317f6251c2f181d70d210a6616c86af075a0ccc14c86b507860c54326835916a2261414b86c1046214bc5d38690862b233c2f9806f0bc6338c04c8be30d810b661ab82d885b70d6432640578922125c02b86c08587125c3d8424b84762cca083c14104be14f4203801d020d0796284856f1779042e29e83db166d041e0d9822482030cac56040cd87520cda062c29b08060ff425a849709660d8455e40c18586260c0de81c10a85015e28485731795012602b820b041e00742038049039e06dc146800b07f20df411680e709fa1a2a02bc049018a030414d828d0da60ccc02b8651013e340c29b850504820df436783a90bf902d600580130a36116422b80550169015e3698333047e2ee2024c0c10536006400980490d2a2fec14b865100fe23ba024c0c50092092c02b408d80a6117416d405784620a6c005801d0032004c350833306350126024820b018a0a6c005801d0032004c04686a1066603342bb81eb08b6015c35486970c92090c02c40cd85360314024808d0d420ccc105800b0806007400c83fd0026021c0f2864904aa027c35484b31a0a125c1b18a2a811b082c05186208093082c1078407003a03342bb810b00ae01241fe80130cda03dc06286a10536002c00e8019002601fc324808d0486094c354408d80de0ccc4ad8955199e041c080808c821703342bb820b018a0a6c005801d0032004c118824b0d420ccc08583a5013e2d6c32480590d2d042e066824b018a1a84118829b0016007400c801317c61aa429b810b00aa0b641ab8699062a0f14171833307a202e403785d516f60e042f3410b841602d2066c0c5041e0a6c1b5828f019a1be4350833514a20a5c1dd86fd0cbe08c408540cd8416083c14d800b003a006400983210776021c3368335032e07943248255013e186c06686a9008a01ac24b8317011907965dc80bd04861244354857303c90eee1058407003a0126051850d0091) (ReplayFast.packedGroup 6 0x130441d43138a1204ac44382f111120c4c65e41958256221c1788889032a20ec62c8313892212c443f8331062632ec11587d6832b04ac44382f1111208d4084819507a10bc60f5879b03fa04ac44383c705b20bc2095c12b0a8222221e8cc0d0f3504ae1ea888b0ae20f440cc88130efa04aa1eac0e9196a204a1e8c23919d2221c1e8888903ee041a1e8c23903d61e6c0c9810905e32e3c41d412b907604ac11b8ce9111504ae13a85b519d2222c5ff8bc70eb103a609580e9107504ae0958887161a1d6411e8257045615043eb848b111211ec50f412b878e04ac3ac823d0f8a074c41d850d04e620b41e8412b81d2096441d40e9846e04ac44383c705e21f140c9875901d21e6a095cbc70eb220940cc8193111204ac3cd43d183fa1e6a1e4c5311642189431a43c5880a0fec2bf43bb93ca270c0a589f885b70b6c5518a5f038e2ab21d2c8ab11ba070c474439591be22b40e188ea863f28ec0e5897c85b70b6c53281c115710a3e1478291063e004a10bc3c9042d0ab61568980864f322c4fd414d829a0c9a1c7c00114290c9e1938a4c81c700040a380e313e9051e00089e281c7052c4df40298052038c5d6852c81cf051c67980e681b7036c1bd414d9506291c0a68a60855b0c840a6898682a3054451e899f1349043608682ad13150e06051850d03e10db623983c086b70d6c1b68997037e2a221b6c1c5037226521adca4d149626021acc1cb132e052c4c7435393560d4c0e381c913150d4e4d481cb14c9051e1fa83f71732051a1a2c1a915510cde0d881af080200540a3414f829e2662193cac914f90c864c8898d02a225fa18dc3fb081213f218cc9bb142206e450043178a1215a218ac3bf0aca0c9a186c1b1172a13bc29342fb84762e9a17bc09f015d0bd629e822485e309d42da85bd03c72d5433481e285cf07dc17842db837206f453841d9935a26dc0ec89b285b302e411a858f04e50b0e0f7869e857f02dc08682a9055b29940dd8a5e85472f142fb429b800e015214ac4af0a3e17a2113c439057507762d585b4830b081c589417986de0db2076cb9719d203b207ccc1f03d60c32076c0ed01f2147c59640f981f21ecc07684f50a822cbc3f78727033208e404d827514ee02fa07ccb9701da2c2c2a080f90116083427a8b2f02f2061467682c10cd60ecc5a441858aa2021c38b811f030a1eac1a5848b0efe1ea20bcc55104da09ac58583d7016e3054027821d02f103e62a0826d01f206943cb80ed03ba2cb403c851d172e2db404341dd84da03e43cb81fb04762e2416f40ed81da07741368ce906fe08bc5b5872700f61c82076c0ed183e022c0ee81fb04da08e413b85b50ee233a42a0837f034a1fa427b89f883bb03b40ee8b97183e022c13682270a820692113c079008e27ec48a85750ae2021c3d98185088620944f689f30f46148c071822683bb03b460f808b172e1c5c04f8b6b0f4633a43d981dd0a82021a0eec07908860d1414a87a916160d2c3d5835303b90a5623c8627179905be5fc8b9c81db03b41d1837f041a0a6c0588b9700f20b2405b809d0cf619f43d6830d057a14a4156804f027227bc5d482950f5103b610682a3053605bc0cc80ec82df0dfc10682a3057e05bc16182390ee227c2161c20d054632d439342c183321c9215fc7e903ee13dc50c429b8aea12b214cc46717450a5e214852884bb10c427482539902126a125c3690781089e10c80c0842f0eac3ba420186722f720f2c3e9078e31420e9c23d086d01061d28040836f142420840cd878a0332002c4670009057e0af8c7a82b70b9c24f412d82b604b202fc05f08e902ae68380aa836b0f2417b41ad87961f220cdc23d11cd050611a881e821f066405f8275070e2d7a084c0b9078e3212083c19918f209dc1d985bd0cd22e4a079c0f303e1041628f837e82032afc5378115127903fe0df81c314e103de07b80ff149e041453440ff81fe03ec54b40f794f229cc0878a3e818b10041fa84fc816b2a2c52981bf13310176490805d097212ec517405d93ea12dc4f94057837e085a024c331062632ea009c057167e004c02e80490c9a015c14d8541018a199c3318651092e0cd40cc861f0caa0a341be80670cb619141e5847b098601fe6308ca8802702d407b80130202031436d40138aa202d402b805d0536100c00c83fd0026040408385750dae12cc24b807e820f2cb402b4101967e015a07bc0b500ae012459f86ac816b015c17a805700920a6c005801d0032004c05a86910a821a8c062811f0d51031629c8056816b015c05a8ce907ae0fca05ac0570a7208e402b8cb5057e14bc1468b2d06fa06d437a83cb09ee07dc2a4862f0b7e0664138407b87960fc202bc05700921ae403d810b0df901fe037807f12a101ee02b807b0da6012411486b880f7015c02e865f00921ae403d823d0a1a095c5fd882d040e104c47b405d80ae012402e8b6b0d71023600089f480f732d4350405d96d60fb202bc05700920a6c00c801300f601fc02e80c5011a124405a80bd0c9902d6248829b066602d4284856f177608c45f3865517b22b8446740b589220a6c19980bd0caa199c29880b4811b023407b864d0cce14242b7856681ef04041e3833317be30042fa85cd01ed04063588b8f0dcd03de11882fb01ee040411c81070d2204c43604107971e1a34354819d1859))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec262847b031e08ac585857907ae0c0418484c7043a0f041cc88f3184e0692263cb0b0602047c23d822b0af20f5c26188ff034a291409a83c114ce2ac411081b915491316043818d19d9130e0c7847b152908ee11d80f5010d13060518203016112fe04f836f074e1464597435196160ca408f80450aea32d4063806b16a208c41a884bd83320fb61f68274844b14bc11244b7866a2c9a166c2cd15bd128e2988bbf094511060d38b3086ef110443741b5879a0ddc0da85dd076a18a42a5447388e6215a251cca9079600f224bc82f0bca2002239c3c90ffd110601e8805079a0f243a641d78a6210ac3098b550946075c037872a823f15c408f42f7843a2f4208fc2f70aea11cc08f8b3f0ea221d425b886d08820f2c587862315a22d541f5808688e70bdc2394331892e21643a58331100511ce05b8b3f0a46047c239822b02ca0574103826b0336287c4f684bf143912ee38487830f1217943cc4473816e2cfc2ba85230a3e047c0d5819116160c242398205097511ce1bf81ab03222c2c18481ab041a069406f847b08e62a64497811514a512ee23d81a513e911ce38487830f260b8c3cc4331879a0f220cac19515e9066e0cd88ed10150b8e1e583c88337066c540872a85c311ec0c78c89017e0ecc61d42439686090a08fc2f716160ca413684b715a233a4239811f05c231a41aa82e3045633d4547826b06621d1439c876905ce06a427b851f154d0cc619883cb09ee06646108275198220fa171c2e30e4e1da43ab847b196618ac30a84c7088602dc106871485c72b4409084f70976119c0764121998a1fa444a812118e90b865688ce905c608ac54782e10eba1ce43b48199096711e40fb84f718450b8621d8479066213dc2a382e10c5d0cc61988844887720f45a6881885c72c2c1948ce909661c9c3ae876908f613dc21d85cf05c61d5c601876289672b446748485096612ee0fa80b6896703b425984f708cd12ce4138cc5188512163ed803d103213dc0fb84678b0a2c445ae412180de0cd42da85b708ce2b8c2428b43072204843d2446780de16d42db85d3090a2d0c2338c3488e7047c2ba8ce908e60bdc3b7447395a2021c0fb8b0b065233a411c84b3112231a4239889a89672b44043815f813608e40fb8ce9169a30fc425822b01d9047e08f8b0d02bd119e1d785b082bf2b440af442b892e0cd42a743f188f2119a0afc11f045615d421584b701ea33b40c780ec81eb2c2c19480f5069e0d2c0cc83f1047a057a1f8c7170e661cb4397847b05bb13dc2e7415f8a6209d42db8b4301da2efc659803c81eb06640af823d01e9057e39887170e66125c16e8cb281eb14c413a80f50b6e125c5a187ab1966206a090c3b30b61047e17b855104da2b441358a8f19ea12dc259811f02be0fc43998121035a13dc6018c690c5a1cb439785e1042d0fc61f8807b05ce083438741218e621ccc09086230359057e394807b0e7d047e08f8c69085e057a25cc4f708f2173a0afc19913da32d40af877f0fe5047e217811f196a1fd2259c57515a2021c25b82f700f612ca25bc7bf06fd12ce42185e50ecd12b619a8ca48957097c17a44a3866a2f5224fc149045d0d465e3808685430a841a8449d879a00f224cc001123506be195833d10c9025604a81ae892b13e42924493800e06ba247c33d0f1d094e01385de824f0904122874281d710c412980ea800b0524002403b8076049a240c41b10e2065c3ca447d829201a223ac149034911ce6528b3888e313d40fa8c5288d720d45a6880688cf0f34654446388f21d2222ec1930f410fde23d847f11210c861fb8b06855b000451a414f855a0c840a5814e88b700044bb41038206290a225c923016d112659a82de81b711c406d40f38a2603ca223c47b08fe217a222cb4d10910e861228ace86a30d441d08c2a888313dc4364109846a0422020c3990081098629e82608533132c14c415b86a2056a21dc3cd1721034628580d0805f15bc01744398ade13ca1c6c39f144d090e121838c87430e842878bb086230c4412e443792722462219c3d90a263232217c1991049041e11c8106885b328c2b6442b996a021a214c1a714450f561328c4b1a0e0f52210c4f909f610761ea8cbc85c316fc170441b8332317220bc4a317e5086e5b0838283db086c10f81ec882b07dc0fe87848827115c5f84411847632ba207c50d10590fc63bd8b7c87df1434051820719ae07b21f6cc470b750986130822487d32d1463243d58962004c25541dd83ee07721e8c2390c2d0cc65a6882686270d941b042f198522c3a16ecc610a9d077611981a903ba09c214bcce704e60ecc1d881dd83ba085212ac2071599093e1278c0d1839093e3f38189181a1e720f3c6f50de6007a0dbc35700a60b720cac421052d04ae0f3862c81d314242b6403d825600f459d8758807b065441d803d111603a454f8886832b08a442d82f116d61d6201ec2550eb2065442d803d049220ea01ec2550eb2065442d86e10dbe15cc4d381b7007a093c5a6881284ab0c4c12a885a82570c4c42d40e999d204ac3ac80e907de216a074c88b01d2204c5a9863d0b7e08ec5968575111204ac3ac809f00462df408c879a825704ac59f885a86270f5444582f104d21d62178c2f110260654074888a85e3065465a888a832b0bc4444812b110e065440982390626) (ReplayFast.packedGroup 6 0x2acc54885b7034a136427084dd16862ac4557852905e6093a091c17b0fbe01c43f68103035632d43d780a30a1a095c103840f19c207c40458c1f0fa207f40238a91024624d20bdc0710fda040c0d58b6b0e4601bc65a817b0f5e103c60f417b84ea33342da4071820606ac5b587230a122e3c66887eb0fbe0664038410396d61c8c0d58231047a08e43f687af0a7a142462c80a3040e103c668813d03e2022c60f87df02f607f4081424f89ea2c3a124c3c705b1042608487e501da042408e87e48213042439080c716a2027c0358231049206ac12787cf04aa1f74199826304e609d40fa8d05183d098e2da85bd0ba619a4536425582121fec390424f82121c840638b79049206ac66585f30ba60d0c1d681090e42031c0358b5114b60ed41d7824f0fd20bec13187ac849f042413487208493042459d8720821304243f482490f5a093c2f287b6849f093c11481aa849f04243f48249196a1eb2124c1090fd20f7c1e381ff0356074c11e81e10356081c2868b0f04e613d40fe82550a52249c0454109821206ac2b982490f5a324c24880bd0f8e1f72124c109035609243db81a9039e15cc105830d1415042608487ad078e08e404d86890d0e07dc5c6827316320e142da85b70772169c5a181df0a92069c27a8439020e1f9a084c2d70f6e0424098824e85af316424884b1017a1f72039c07312d90ace03582b2825704ac64d42a388860f841a082a2806316040188c2f06f50b4e1d883a0858f14141d68630822329ac55a81111275040e03789568193124c06440fd85a60b1c07e810285a70b1c49280fb12550b1e49980fd14ad003e576800f01650a6e4d981bb136903ce0798c70801f003c14d42b3868e065c0238443056628c416342c9832e2ba2039c1c712c5013622b8ba500a2013400f807305d22eaa15ec343109d0ad61998866822f148c08b42b387c20d04221891e83a3286c50581d113ad0aae15a83bd17550a5619d812a84a700ac246424d82921762091c12304a5091e283849480830e7c020424384ca0a5211dc1c706b101de03e801300ed074e11e81d284432cc40d38a23183d0876199885883c70fcc5d4417d82ea05f427241e18c46078c31641d38b6a074c5718b5507660ec45fe41d787522a820dac3c707d1066e1338b5083170e0c56c8383067a17d42e68c6282ff0634157415f86860cf4426413586fe2102090c47f079a153208fc37f10d502d60008a38811320c45cd880280ff090c587407980f6021a01cc039165901c625689f080bb066461040398ae201e42f58b0b065201e401c8579011215d402e8071172e066c0bf80b500fe047c0af84790269047e3a3874d09721d4202ec57501122c2c03c80390af2047c1eb805300a2300c16b82cf00ba2e5c25d819b024205fe437880b0ea620e403f8cee824302d40cd8c450242057c23c83f10662205a0afc8370bca021a090c74b0ea2065c30f40b590c2125c3a4405d8026031c5a884bf02fa05d403b83fb080a1b54243805c81132c2c03c80390af215d4044834f045606ac223832916d602d4090807f172e04d623982dd06ed048603f886107922e5c40040b58e921d1c16e874c811300e42bc822b035601e42ba844709162c2c08f83d706be014c028818b034a248c4798ac3044202d203cc5710e3615e46338579007215d403c8b0b06aa0d2c0908329023e011411581ab172e04d44378869032232cc037862d0b16022209acb0b069611ec05d81d710c60b8c401412190ea2154436886707560d9c15983d301e901e658586810af2319c2bc80390aea2c2c1a5822b03562c3403c407f8796127203cc7510ea61d343a5847b079601fc21540398ae2057c0cc81350af204840af803900f22e5c547826b02fe11e44f68601143d05fe21d875c82bf00e4090857500f21dbc4258b4d01e900e60af8135023e0484585857500f201c40cc803880e30784063403987ae0fcc063803916a208c404f8b0b00a20b3c60784bf049a01c403b81e70dca12cc353415f823e2d44118809f02422c2c2ba80791096008c029845d00a6303c3d0889f03fa315c0d6413580ce04842bc822e824315d411581210af201e408f815f091606640768b0b065211ec4fa81a5148a04d40298b97137e0aac50a81f7038a121440881b5104d057e2ba8121161a01e43b7889102be03d2090c22b01da047c03c8b0b065215d4586822b18d205fc3408045043a048425e82e100de026c5cb8820824301e42ba8b0d16161a0408f8329045631a40bf821d008a08e45cb8199024220846598add096d08763b484f708ce07dc5cb873882ff01143f7876f048e06341f6823901eb2e5c043407986a203d41eb811f0af2154403c8c03172e31a42f6826b045e15441f9802702ba05540b0806102fe305405882c90c22027404a801f07f6102427e80c082ff009c106817e81eb01e46018c690aea0d441158bdb172e03b4262847b0946188c5aa8b5301e901e603c8b0b023e15d4184835f05a60df416782d700a2004c2bc855106a20f5c5cb8a8f04d6087405882c90a5213ac18d838c843b02b428c851f074e24040bc88b1038623d203cc575023e2c2c184835f00a608ac60f8579034a0af403c848b05a60df4028835107ae2e5c262823b08f6130c479821d15850c26184857918cd0c265858681045615d41a880ed172e)) (q (ReplayFast.packedGroup 6 0x1a4c06a80d3041a19bc055864f064e0f1c2b7851f0db217941e486ab08ee08ac00c80708157010400b8693011610241fd81ab16a21b3427e823109ee006c2b786d90892326a00dc0d301b230e200bc01b0012005c00880ab019a035c11880f9196a07bc5a8864881f32d4433240d7819a022c06980d901ae0e1408483a901f21bca084c5310716070458440f9819a02ac0d5866481af0f1c06980d501b20f9415785ff030e16fc13981f503fa030408684f50a3a0e2c09d8678819b02ac04583c7019a10241fd810901ae14cc30580f90356063a07cc0d301b219642b7837f08e2043206bc0ab01ae041c32540d781160334055810901ae036413080f916c606ac35941098462045c08483070c95042611983070262191a055c0cd0116102406983fb01b2042405584fd023a043a08bc0d701b20bd2087c0d301b2043c0e88116821f035c06c8231047a1bcc35f82250c1502ae0878231047a08e405580cd0ade1424582410f81b2034c0458109078e074408b81b301f209cc2db810f0b1d07460e9846f04e6070627a81f50181045e08b81f7015506ce29e83db019a101400b824b03660c0c20b82ea836710241fd87bd06f506ae04f83dd06d20dfc1be8b2f015e008c28a8b24831f13f408ec56f01f9019e033807082170f1c170818f070e0aba066c08b078e033408586bb01f2339a08bc3c70036002400b801104e62d8c2db858f03ce043e5a183b91639042e020808b07be041c2bd840501ae0fec1158071091202d2083c0d701b212aa066c10704d2041c020808b078e0f7c06980d90af6042c0fb81a9019a297c5a481cb1345042e083808b0b5e0f1c5e38c77010d041e04580d301b2041c084c24903ea047427a80c0820f041c06a80d9021208c411986470a22028c0f9410981160f1c63b8660820f083c04583df0082006c004801701b200442bd8107021207bc324826b0689042604580b90212043c37f41098172176a083c235046e199207ec0d301b2271450581c1147503e60f781f70d1d033637f81ef16a21a9c11881a9052d02ae0f786a6811703e406680fd021219740458199060e1bda045c0f901b2035c06680fd0212197413086b7020e1a7c11985330156077413883b30b6e2d0c0d6808b16cd042606b80d9021212ac35b4109969a0b0a083c51101aa036413380a903e503f602086d101f333a4066c03900821b4437d8cb5058502ae0fb82c281173094377401981ae034c06c80188083010413f8285045a035c06a808b078a0602045c04105060a14116807101ae034c06c8061829a26740dd814e80830184020820b050d018613d80d301b20432020c00b045a01c4204840501a6006c004801707f6036413e8281015601040d18489010e11ec5558ab7037229ba020c28101aa03640e8401d80c201c200cc14f133a070c5244013845601c2005c00b00ce100c1fc808b05220dac00983d9003212241e0810b18d201c411482230af602d200cc0130016019c1ec83f300261f1c117400b851a0df420383f909fa101c00983d917f600740d98117021200640058069045a0a341be829108060dac1fe803902c208ac236815d01f203041e08be303ea083402080ad030208c42af80cd082603f433a86770c8219b40838670819b033407e8675043619ca066c6d30d9e1b1436484f70199045e005801d081601dc06341098032002c0348013096203e6115801307b20fca076c9cd139606e44d6408b80260d34253828e80e3022c0d5822901da082c5cb807102120dfc06d8b3b172a128413f857302361eec3d9823f0e4d01c65cb808b0356082c11480ed00e20ea45bb84f70d4a02c43dd8095134e15cc15f408b84da2f0c03882550212182c297826d045e2b142ff85bf0786093c076808b0f66142407c80ed0f6601c413c81f5165e045c38b408b80e20954084826d045e2b142ff85bf0a1a09dc13c81fd105a022a13bcc1f0a1a09b4416822e84ab093c136822f04ee097c12a427781da2e5c3d942558a1214f41be828d06fe2b4c68084ae849f01c40fb8255070e0ea4084837f09ea09b4038822f078e098c12783dd05ee2d42131c2391971093e1bf837d084e03b43938643049d09560fb80ed00e232fc12a8109158a2d8c2ff82310b7e2d4413c87190e4e2e3c160425580e232fc0fb826d01da0df41bf842709ea08bc63281b50bfe14bc2df827304622d446808727049f13e4284841c82f707dc083411d878e0dd208bc7c1022d03b60768109184a04740ff811d02f601c41148bed071504760d5811d02f703b4084817b01b60dfc27c8b970e2e32d40d5822904161c640d881a9051225aa08ec071078e03b4084823d03c204720bdcb3b0cfd0476127837e81db0bbc038c071023a03b4038411799a21eaa081c11701f901c6038826902f501c639182550f5e01c43dc8103035608d405c817b04ca303460f8c0b00de1f7c2588b6f0725095603887b9020606ac110c235013607dc58b417b8fda01c43dc817b0f5e040c0d58537169505ee0bd8bc70e4505ee3f68103035601c43dc850d04422092081c10316761c8a081c0710205048e05c82a68207082c3dc8b9701621ebc04a81a90bca1fb44d38573057e268a078c3cb199101c611481ab01e21ebc0388cb50fd903c608181230fb206ac051850d040e01c407882570fda022c60f81fd04ee) (q (ReplayFast.packedGroup 6 0x594038410582c201c207ac15500e103860ae80708187054c03840798292038201dc19d00e1009e01d808703fe009a01dc0270452211c59d80c2804f00ec043807900e208ac42380c3004e09a445040c3969a1daa01dc07900e200ec01388a1018609a43b540f384ca0df41bf8427020a13e407940c3804e2284132853310e208d405c8c0d030a1e7c0d381fd042a16b42db848104e100ee1158846804f154403c807110e208ac423857b046e009c482890316a21dac5b2808701460fbc2868207170a0df40f880b318b60b2c01d40278aa2030c01381ab1139030e438807900e208ac42385510ed609ac4128b310a1a10a420d407980f2030c5e3876a818721c406188a1047a042403c80f5049a081c08882570af62aca088c825108d03d603c82030146030c450850d081e03d45f441098186228403c887103ea07f43cf850d178e028c4168be90ed603d622088468187052403c887101463034103879f034a042203cc49f00f22dac3b5407980f2225c043809b10e208e40c680c3108e09d42da877119a62282061c18d028101e6043809b10e208e40c6806f01862b8c2da8cae806308d43bc8b40804f2cec43888a1178e01e200bc017007221c4018857b0a1203d41e38b4d106e14f43e08cd110cd005e2b9822900122fdc050809d073e082c05b802703c6005a018c03116a20944087c03101f700e4134857a806300c43a880fb167e1daa07dc0310ea215cc0188751078e1dbc298820b002e03ec3b38229165210f43a180870eaa090416340fb89ee326c3118b9704522d54043812705bd00c60878ce90a1209a4330876b172e021c01883a3041a02c405b809d009e014c00f8755075a0d0c4fb85f30bfe174c2df8b150e8632f4668822b028612443b0807100020cb41da81e48063043c134871319d22e5c3b586610a1203ec3b3837f0062040c28f84f9197a06c402b40fb810e07ec27b81110e8633f411981ad0c4618a431785a70b4a16fc0ed81cd01f609c2088ccd104561d840388189169e233a087c26d015504260fe80dd031a05245268923016501d600089be8017002c03a40f3801603ca026c00b0099041e00582a0820b002c12140d180160342017c00b005d040e00584ae8203002c40740ff801610e207ec00b089d03e6005848281ef002c14f40d980160a9206bc00b09510356005853a81a7002c206401f8016007a066c111019a044c08a8936819b2d5c53240ab807215ea039c08708f22002019c0730156071401940ab9432072c4da40578156015c14d40ab92d625b40dc896280e701cc4bd40a5814a08a40ab40a582c602ac11680a5174608b403880cd136227ac11d81c5133503361168071019a052c069823b1509034e0a581c50476264a066c22d00e226d44b181c90775029623483f502c6005c1858305015608b4190807104521ef456580a5018102ae11680ab033e1092055c22d064202ac656828506a502ae00b830b06f902960bc83c080ab029410c8632802f015411680710002005c11680ab07ea2bd2055c22908d9022e0e18a1880ab0bf451c822d002e2bdc14182fd142a0bf461b81c912ed010611682290031005e114808b050a0a04020801700aa001c576835280ab0a1417e822d00e200044838054811708b4038804105fa038a034c37d059a29fa030c1c9149101560bc8069158600542784041802e08b423684011702001c618401b91f20714459401785fa005c00d8041050a0432020c22d00c201c200dc22d00e20a0407140178036005c116828105fa01c453d846d07ea08b42ae8018802f08b403882fd00aa01040b6816b15ce00e400b4055845a015404580ab0376238400c40ab91ba0062045c22d1156006202ac8e311be06ec456404182a20d6a00dc22d00360e541d28018803708b403882fd0036030414189a101fe297200dc281050a0b6a00bc3650626005c18c401995ce016c1b640178032005c19583331119006619a833f068e220200bc897067a220a008c00114510026020801700320044004869301160f1c06980d9165e193c086856f05e21b62008c0090082005c349808b00aa1aac008801a80ab00641e3812300372cbc327401989ea0332008c041002e022c36a8693078e0d1c20f81070db1002600480170082022c0558693078e193c5a686ab171e1b6420f8b59067a0d0c36686c7087a1b0a004c08b0082005c36a8019041a101400483fb0022015406a85230a42006c27b86cd087a0dec363848705a22aea06ac0410116005c10680190022015436a866f080a034c1fd81a5068e035421e86c7090e11e4082810081ab022c02080170d9a084411586aa80ab1b540c3866f078e0f7c06980d507fe0fec361845f075a0d041f08c09086e17dc2ff84790b921634363836305920b9415940118116010400b820d0012004406b8055015a1b54106866f01a6035406c834701fa14642918a03139e0cbc45482cf114e0e9a06bc0ad01160f7c02080170daa0834204840507f6147c28a84fd01ae1c0c21e83610d8e121c55d40d78012004402a4019802e0104106866f01160f1c20480d301aa0fec00c86d50206011405680d70a2a148427e88d915be0ac407b86c3075a0a8a07bc2cf068e03da06bc6d501ae033627b80cc81af083433780d301b2065c5468a55037e266a066c37f0d990066020808b002e) (ReplayFast.packedGroup 6 0x2fc200cc01901e900a60468028814f039c0614099823a0422049c03900161ccc17787348123202c0058738811b04bc4f340859a1a2c0203fc509084101de106852880df02a404a406d874e0dbc03b406b843209aa00dc01b11c9017e18f89c480bb0cf45f5404780ba011c678405d867a0cfc013404780ba011c5d7834710bd011e02382b480bb009c42e8baf008d016e1a383430ea900de1a3803680b300e4388800b0f29011e1a3833510c900de19a80390ebe002c432402f80721d6c005885c804b0384000802d005e0a040b3816b08ea12d40b4816d01be011c111821f00b2016c048805d135a258c4e089b3137207644a080cf01261184218828b004a00dc077859b0b3e10642d9806d0935017601680df01c200040b4802f0502011c10f80590446016c1e0816702d611d425a816d01ba01740df896512f224fc230831104ba25cc187830100bd017606e800102ce05ac23a84b5128a281c4e58461062228040428cf8808f037c023801902f2016e45c88a7037e231a023c8bd119603743c5402f81c2000401680df005d00b60cf80e1000205b40b4802d02520814018849f034205cc0234059917a22a40df88c8808f00e42bd80428063087c0a0402d81c20004018802d005f059c017402d82d2016c0b680e1007222fc01681170a5a06840b9857a806304dc092812d005f0384000803300ae13b410f814102f205a4053839d003100860e4845a8017008400580b9046a14cc1e38388804304d401c8b970012008413680bb0016083c017826b0202009c0cc837f104608d402c8c6e805f04d401c8b9700420dfc411800b046a083c0048059079600bc018856f17c203fa018c135172e00e4010837f10460f2c02c800b00fe20aa017c05d004d008609a8b97007200bc10687850a3e14540fa84f5001602e411a8009032609bc01880210b6e16e404c8387072201ac0378adb1686172440e8047004e10bc41584b1079e15ac1df8315035a0d9415c88230c1e0352023c3d912620aac40a880d0672011c10b82c519fe208a017c009007202fc046802f0155023605f808d172e002c11a820f026a02ec1368039105609ac217802708b2115c20a8785101a011c49a40bf972e0234154851d0016083c5ca810c811b13d45cb800b017208d409a8039011a009c0658045033210bc4158509184231b460580bf04ea0f2c1e6881d00d602641c383910b72208c40a84b118560c8c2e4837d101a0ca43c340cb811a00e4055c027001602e411a8199017e0264059408d8f6a09b45cb800b041e127c0058039026a20ac27a8bff0c4631540338814810f134c055400b972e002a024c0a3040e143412d81f102ee31643be853d07b607b4009813d07aa334446180cb08aa2bbc09d808c801704d400581310072004c024882b188214c409a805902c231d202cc03909ea13dc1bf8822809304c42848cd1026a00e4005881d0a1204c40098b8f197a009c2488058801704c409a800b0a7a012465b80868093002c28481310a7a004c09a800908f6042c0a482310ada12440248cd31036040c1bf400b82a608f409881350026062c40c800b198a0dfc21e8c6b0d0213d440883ad068606d429788cc801704d40a9823d0262004c0c588190012182c0a48ac508f600042f98087043e14fc04b80651042002c4984153878e04c409a80130012042c043815303162f7c0bf881910420ea406c882682a7074c63a41318262054c0b1813502ba30341bf84f5078e002428481eb0206021c63b8b93046217d4639856c82bb054c09883c702c604d460687f70a1207ac3058ac5010e0ee41da852f0be60d1c63b8619046210b2098c131026a2e5c3c0413183fa054c1e38163026a04fc67385bd0cd22b140ae87f70262210a0aec3c70b6e2d0c1bf84f50a920ee4297858f04622e5c0ae808682c7058c09a8b970ff9058e0a98135194e0bbc5cb87f682c316d42db8ae316aa2d0c58f816e82a700e409a8b970ff104d60b0813502c607dc04d8239001232fc58c8273070a0ecc2da85a703be069c0a94161844204d40b0801303ee026c11c8b6316320ecc13184f502ca0dfc421416582f604d60fb809b04722c5c09a4101894a040209ac161002607dc04d823900722c641d9826309ea13dc09a4163996a05840098039088a058400981f7013608e458b8b63163221141d98c2504c505861368163093e2e3c0b0415382a6098a0b0c26d02c207dc0c68239195e16d40b183d1076631dc667849f0a12026c11c8cd116c6098c612889282c7058411c818d195e16d45718c7f00d616f433483d107720ecc0e9809b03ee31dc66785fb02ca058c43e8ad507ee30f20b2c8790316182c66f888482c70c94498838310ed05861368161093e026c11c803905c22e3c0134161813608e401c82e1196a009c0c68caf07a216d42db83b715c6173463f806b00de22644988325111e080443d4127824e32da0aec56f062d055e051800901e503e600480f9093d055623d801280b30dcc19a8058805f1294017415389ea03fa0a8c4f710c5052656284f7189902160a480848033052400c40e78292039a06dc14901b5052e0a4844a80e308b4038414382920652014c149005105060a483368277052414c409182920242093c14916dd04760a48ba2822f052460b411582922bc2089c149084904460a48bd08213)))) (q (q (ReplayFast.packedGroup 6 0x2d0c56d85f3007e06d464d8c450a7e21bc430801310d22c6c14980f880371d1c065834315b227da00cc009000600e400c803d008e1cac051803b040e1434568805100a630bc026857b00de0df421e808d00d2094c3a481af0035013602883db0ade043c1a3805d0e9a10f40344047807a00e45a881ab009a15bc0cd85870ac220143f88047042101360d5803d000600e42bd804d00aa0964402880b19aa03c202ac1ab178e201410887f0809b031c5a8800906520cf4199804d093e04240be404d84b2200407b8802807b00641e38009000600e4030857b00ea2d4404f81ab0462046403c833d066601fc29882df0c6a2d0c2a480f102a200f4033804d00aa127a03fc00910c221a403380f7093d01e65a8823100f217cc5aa82df10de08445b5883880f30f1c46b83e310de1e4c1c3838505be07e431b859503be06a45b5883280eb0f1c3a9806f06fe0df421e84f505261d24587833d0c4618b45aa85d1170e0be4039c0130e7501be3a680cb09ee18b433485e111ae2c6c199829317e21d2a030c01907b615bc087834700ba0184009853d0222161c3a64061803215bc087834700ba018413484630e921cec29982951941018621e82690e99017627b821111ae17d45a18cb30a8e0116009847918ce20ba00cc045169a017400c856f002e0d1c60085f50b9a2d0c0308149196611e4009882e80c30d1c004806108f22f5c6504061905e00f403f837e8033018400c837f09ea00fc0358860803321bc01e833d0031018627b8b59007e218202ecb4d000610f402e856f00c220e45ac883280c30d5c00480f700c201ac4378869029202f423b8491015a1392035c3c7161e09140f0406189ee0544658886e80bb10f45a681cf007215ec00b8509068e30042fc861500ba13dc4198cbd192e004a02ec347180217d45a185f315c60f1c2a48b5d0a7e004c5f28088808b011402e862d0cd22b145cb8801087a201202ec045172e200421e880501e206b440587f10ade004c6598016808b0f1c1768045070617d45a1805d00e611fc2b7801308a6202a02ec547029213d44864045800600ec27a803f0ade005c23c82950a8d00fe1e3833d070617d45a1854519362d9c00988388077081c577403593fa022c4b64031843e029a010c021146d006620f83b305a5000e28e85230032000c08280c08033147401a80030a460302001c51d00060a0c11481790062029c02e80188063000c0188285050601c428e80350075000e29180030a3a00ca002c0b101460252001c1050006148c28b851d093e087c10c8173000a00fc0a1803a807f000c291803f027202da01fc56f08e9000e01c8045010e147401c8003043e004c2bd852308a2116403c803a8007000c01f8b9700d500fe03080390af6116422684cd0302060c5cb803e80c3127c07a405d80ba23f447581c51169017602e81c7039622ba02ec8ad0392238a022c4dd0af5000e291851d0066145c1ee8039006a004c0bc806f0af610d41d3845908ae0394064800310a60aea01dc14d00c2053a018c28309a60292012c16d01d1007e18e82cf06b9003600684748023279c057400d807600445d980c3003e068c0d08187007202e400681f500220114018878f0f2a2ecc25084d9004a071c0e2805d06f20d0c3c9843d0f1900c63ca833d011e16242fc83828023068401d800d0176004401880dd03ea2e842948159004900c60fa84d902260332008c0bb001a07d40d1801f00720684018801109b2136c3ca821316e61e32018c1a10346007c006803b02d2059c0fa814b01a20e0401840118342068c00f80110922129c10480748023068c00f81a100721e5401d84b5000212640a382ad08ca02d42708081002205c419980eb13a102ee00681a3003e00ec0d084dd09aa137c08a80bb019e05ac05a40cf819e02040b480d1043e127a068c1f503d203b408d81d50f05033e0b381710103004400084990102253a05dc03b0342135406e81150049003610481a3003e00ec0d0800d0922133c253807501ba037c4e2407580721e5438480bd0f21003600680bb0346007c05c803b0342030c03a4025804a26fa056c025029101d601c87950f320bbc3c9400d817602e400f80390076068c0d0800d06520dfc27a80cf0342068c01d801f017202ec00684df09c20dfc27d824709b6127c06e80ad00ea0da4004803902ce088c0a280d3087e0ae41cd82b706ba0f0417f837c815b14544da400d807200341bf84f5015a033e02e8794815b03744dd405d82561e62006c49f001a02b41be400d801200e402e800d01b2057c017400d857a0032056c00900720a745e080cf01ba26d405681af043a00ba056c45706d20f645d280d1015a2c92067c48f0f29032e3a980f10e99007e05d803b003e030e06e8025137e13644e240bf80161da463e813e8177068406f40b98346049c01d401f803e06840d1820900b1007e05c817516a202e40ba8171001600ec0d08187003e002c05d85ff0b7e104460d870503ea0e0205cc00b0342061c05c80c7017617fc2df8411172e1c1205dc383158a332c386870f087a1c2a05cc0c70016007e01d81a30342049c38a401d803a007a055c0ab0326065c43640ab8f2606643ce40658aee0292031c06500c6007a00ac015000e11f2041c4230616020a054c4fb06fd02360ad8369185610cc287810701fa) (ReplayFast.packedGroup 5 0x1d040098ad319a2124401b854e803f00e465981ad00261d0200dc011003215bc00d8b97001600e400f876d0eae02441d48ccb09ee07dc35285ff0e8a16fc60d8012803f0dc403d8092803715bc00880190036004c1b8800b0072007c3b680bf03161c543ae820d00a60e5c0db401f801600e4177807b01e21cd43178b830b7e04fc02c401b801600e400d876d0e8213dc1e5807b046e1cd46108b830326016200dc00b075213dc35282ef0e89006607d8b6b0035004601c80110af609a40058011021e00e42bd800300321d940cc8347078e300467385f503ea07dc5a18b030e6613d40248b670e7d006601c857b0016043c00580390032007c0fe81f70e22303439a401f83320dfc27a800b001200e42338279002616dc3a08b430a662d9c1d981dd004e1cd200cc37f09ea13e405483690a120f1c005800918ee339c5c9823103fa07dc2fa8b4316ba2d9c2a480130a5e1ca4383856d14a22e0c02580d7044d004600c8b51013e006c0098219165e0634106851f00220034675401b818e027c5a883dd0012000c01c849f021205f403e8b2f015e319c28c835d003e014403640198ade00645cb800b151e09ac00d837f09ea147c5ca8023196a0b9c3a24023801600e439a838b012100665cb856f0026063400d837f01b6147c042835b09b2003401680188037002c3b48cb50e6500665cb80851865005e01c80170046006c1ed802510d60064009853d0221006601c801700321d3c011801b004a21ac0ab846a804f028c0794025972e000c00b80190046006c2b7802f06e2031404c83cb0072147c013874f100e048c41a80130a7a064423d80850076097c01284aa80772a4c45f8a8b0372294a017c039004e1424011874f00760dfc03b880710d6016424083cb024620d40098c5f08f6037454d811314a9008e01c84f509ee047a00dc017007221cc29880190e9e002400d80a30142027440383eb0bca18d441a8b4300260484031802e8037005c01c887300321d3c5cb880707d618d45a180f110d60dfc28f80b08033005c01c8b51035608c443584f7079609a44398b0f0c462d5416f8bc7100d005e00c802300320f1c001801b0ade142400b8c9d007a00fc27a84f700760dfc03b8805015621443c98b4d18120554419403f878e006400d856f002e32741f385f516862d742a38b67008900f61e3874700ba0f843a685f506fe2d0c27a8b5d16ce01ca00dc019078e00e42bd8b9700360dfc27a803d0e8e1d4c1a18a4113ed00f61e38009007e00f4405885710c2026c09185e310720364434403d8a6201ac0da83ad0ffd006e1e381d7003600f427b880516d221ba01ecc650bea)) (q (ReplayFast.packedGroup 3 0xc06f80010085001600180df0002017a001c001041a000c2968b47016604cc1a94003841a02dc00080030052083426080850219000e1d18009009e000c04b801c8007004c10680048003000c141806500060a0c1428071000200cc02b80e314f613b45c0836f0081000645f800b00620004010838e801700d4005897b03762822005c1bd039225aa001c0170016000c01c80110032006c2bd810f001613dc00f8023004a18b46598066804b19a42f088d7163600dc02d82930691008e27b800b158a17d45a18cb3035a3064009873c803f14240058039003e18ac31786150b7e2e5c39a800b0072066465782310466) (q (ReplayFast.packedGroup 1 0x40038cd70146081c5c2850d000a000c568837d05aa00ac00785df17dd001e002800300122e541148013001a2c040038c2f043e005404180e28013) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18957 : (runProg 6 (evenMask 217) (s18957,get4 s18957 0) p18957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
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
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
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
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h76 h78 h87 h90 h94 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s18957 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5664,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u124 Z1446 124),(R (R Z7347 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2515 113),Z3765⟩,⟨⟨(R u8 Z360 8),Z5818,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u94 Z1662 94),Z7584,(R u94 Z1662 94),(R u94 Z1662 94)⟩,Z2757,Z4332⟩,⟨⟨Z994,Z6622,Z994,Z994⟩,(R u70 Z1973 70),(R u43 Z3011 43),Z4720⟩,⟨⟨(R u87 Z1196 87),(R Z7190 u74 74),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u43 Z2210 43),Z3322,Z5352⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 Z1499 94),(R (R Z7374 u16 16) u80 80),(R u94 Z1499 94),(R u94 Z1499 94)⟩,(R u113 Z2552 113),Z3868⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z5865,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1771,Z7695,Z1771,Z1771⟩,Z2819,Z4496⟩,⟨⟨Z1020,Z6781,Z1020,Z1020⟩,Z2044,(R u124 Z3093 124),Z5216⟩,⟨⟨(R u87 Z1234 87),(R Z7246 u74 74),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u107 Z2238 107),Z3517,Z5414⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5738,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1585,Z7406,Z1585,Z1585⟩,Z2628,Z4192⟩,⟨⟨(R Z748 u16 16),(R (R Z6244 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1853,Z2856,Z4552⟩,⟨⟨(R u87 Z1070 87),(R (R Z7053 u16 16) u80 80),(R u87 Z1070 87),(R u87 Z1070 87)⟩,Z2066,(R u109 Z3151 109),Z5263⟩,⟨⟨(R u26 Z1316 26),(R (R Z7304 u16 16) u80 80),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3620,Z5466⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),Z5767,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1614,Z7449,Z1614,Z1614⟩,(R u49 Z2682 49),Z4238⟩,⟨⟨(R Z931 u90 90),Z6310,(R Z931 u90 90),(R Z931 u90 90)⟩,Z1890,Z2886,Z4628⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),(R Z7162 u64 64),(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,(R Z2099 u72 72),Z3246,Z5294⟩,⟨⟨Z1388,(R (R Z7327 u16 16) u80 80),Z1388,Z1388⟩,(R Z2456 u64 64),Z3713,Z5490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5668,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z1456 76),(R (R Z7351 u16 16) u80 80),(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u113 Z2519 113),Z3799⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z5824,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1678,Z7633,Z1678,Z1678⟩,(R Z2782 u126 126),Z4348⟩,⟨⟨Z998,(R (R Z6732 u16 16) u80 80),Z998,Z998⟩,(R u70 Z1985 70),(R u124 (R u107 Z3031 107) 124),Z5198⟩,⟨⟨Z1212,(R Z7200 u74 74),Z1212,Z1212⟩,(R u43 Z2216 43),Z3395,Z5363⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5698,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 (R u78 Z1548 78) 94),(R (R Z7384 u16 16) u80 80),(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,(R u113 Z2557 113),Z3876⟩,⟨⟨(R u107 Z557 107),(R (R (R Z6172 u16 16) u74 74) u80 80),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1779,(R Z7711 u64 64),Z1779,Z1779⟩,Z2827,Z4512⟩,⟨⟨Z1026,Z6801,Z1026,Z1026⟩,Z2049,(R u124 (R Z3102 u108 108) 124),Z5247⟩,⟨⟨(R u26 Z1255 26),(R (R Z7256 u64 64) u74 74),(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u43 Z2243 43),Z3575,Z5446⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5746,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1602,Z7421,Z1602,Z1602⟩,Z2651,Z4208⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z6252 u16 16) u80 80),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z1863,Z2867,Z4560⟩,⟨⟨Z1095,(R (R Z7061 u16 16) u80 80),Z1095,Z1095⟩,Z2076,(R (R u62 (R Z3181 u30 30) 62) u64 64),Z5269⟩,⟨⟨(R u26 Z1323 26),(R (R Z7308 u16 16) u80 80),(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u45 Z2334 45),Z3654,Z5472⟩⟩,⟨⟨⟨(R (R u70 Z296 70) u72 72),Z5773,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u87 Z1618 87),Z7474,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2712 113),Z4254⟩,⟨⟨Z936,Z6342,Z936,Z936⟩,(R u109 Z1931 109),Z2916,Z4652⟩,⟨⟨(R u87 Z1176 87),(R (R (R Z7176 u16 16) u74 74) u80 80),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u109 (R u107 Z2129 107) 109),Z3260,Z5302⟩,⟨⟨Z1407,(R (R Z7332 u16 16) u80 80),Z1407,Z1407⟩,(R (R Z2460 u16 16) u64 64),Z3733,Z5498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5679,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1477,(R (R Z7356 u16 16) u80 80),Z1477,Z1477⟩,(R u49 Z2524 49),Z3825⟩,⟨⟨Z406,Z5834,Z406,Z406⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7644,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2787,Z4472⟩,⟨⟨Z1003,(R (R Z6765 u16 16) u80 80),Z1003,Z1003⟩,Z2006,(R u107 Z3044 107),Z5203⟩,⟨⟨(R u8 Z1217 8),(R Z7223 u74 74),(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u43 Z2223 43),Z3462,Z5375⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1572,(R (R Z7389 u16 16) u80 80),Z1572,Z1572⟩,(R u49 Z2588 49),Z3880⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108),(R Z6202 u74 74),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108)⟩,⟨Z1784,Z7744,Z1784,Z1784⟩,(R u87 Z2833 87),Z4524⟩,⟨⟨Z1030,Z6827,Z1030,Z1030⟩,Z2057,(R u62 (R u45 Z3108 45) 62),Z5251⟩,⟨⟨(R Z1302 u90 90),(R (R Z7295 u16 16) u80 80),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u45 Z2300 45),Z3596,Z5450⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5755,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u87 Z1606 87),Z7429,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u124 Z2665 124),Z4216⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6278 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1875,Z2876,Z4570⟩,⟨⟨Z1108,(R (R Z7065 u16 16) u80 80),Z1108,Z1108⟩,Z2081,Z3211,Z5273⟩,⟨⟨Z1362,(R (R Z7316 u16 16) u80 80),Z1362,Z1362⟩,(R u45 (R u43 Z2393 43) 45),Z3677,Z5476⟩⟩,⟨⟨⟨(R u87 Z340 87),Z5779,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z7488 u64 64),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2719 113),Z4276⟩,⟨⟨(R u87 Z967 87),Z6476,(R u87 Z967 87),(R u87 Z967 87)⟩,Z1955,(R u113 Z2937 113),Z4676⟩,⟨⟨(R u87 Z1180 87),(R (R (R Z7181 u16 16) u74 74) u80 80),(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2155,(R u124 Z3296 124),Z5315⟩,⟨⟨Z1411,(R (R Z7337 u16 16) u80 80),Z1411,Z1411⟩,(R u49 Z2505 49),Z3756,Z5653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5686,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1493 94),(R (R Z7360 u16 16) u80 80),(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u49 Z2530 49),Z3831⟩,⟨⟨Z512,Z5846,Z512,Z512⟩,⟨Z1755,Z7678,Z1755,Z1755⟩,(R Z2809 u23 23),Z4484⟩,⟨⟨Z1009,(R (R Z6773 u16 16) u80 80),Z1009,Z1009⟩,Z2021,(R u124 Z3085 124),Z5211⟩,⟨⟨(R u8 Z1221 8),(R Z7234 u74 74),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u107 Z2234 107),Z3498,Z5381⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1578,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1578,Z1578⟩,(R u113 Z2613 113),Z3884⟩,⟨⟨(R u45 Z634 45),(R (R Z6234 u16 16) u80 80),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1827 107),(R Z7768 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2844,Z4536⟩,⟨⟨Z1034,Z6869,Z1034,Z1034⟩,(R u8 Z2062 8),(R u109 Z3143 109),Z5257⟩,⟨⟨(R u26 Z1309 26),(R (R Z7300 u16 16) u80 80),(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u45 Z2311 45),Z3616,Z5459⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5761,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1610,Z7434,Z1610,Z1610⟩,(R u124 Z2672 124),Z4230⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6296,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1884 u108 108),Z2881,Z4586⟩,⟨⟨(R u94 Z1132 94),Z7112,(R u94 Z1132 94),(R u94 Z1132 94)⟩,Z2089,(R Z3235 u64 64),Z5286⟩,⟨⟨Z1371,(R (R Z7320 u16 16) u80 80),Z1371,Z1371⟩,(R u109 (R u107 Z2419 107) 109),Z3688,Z5483⟩⟩,⟨⟨⟨Z344,Z5801,Z344,Z344⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z7552,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u62 Z2748 62),Z4310⟩,⟨⟨Z989,Z6548,Z989,Z989⟩,(R Z1966 u6 6),(R u124 Z2975 124),Z4696⟩,⟨⟨(R u87 Z1184 87),(R (R (R Z7185 u16 16) u74 74) u80 80),(R u87 Z1184 87),(R u87 Z1184 87)⟩,Z2178,(R u124 Z3309 124),Z5321⟩,⟨⟨(R u26 Z1415 26),(R (R Z7341 u16 16) u80 80),(R u26 Z1415 26),(R u26 Z1415 26)⟩,(R u113 Z2509 113),Z3761,Z5658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z1447 76),(R (R Z7348 u16 16) u80 80),(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u113 Z2516 113),Z3773⟩,⟨⟨(R u8 Z363 8),Z5819,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u94 Z1664 94),Z7593,(R u94 Z1664 94),(R u94 Z1664 94)⟩,Z2763,Z4336⟩,⟨⟨Z995,(R Z6626 u64 64),Z995,Z995⟩,(R u70 Z1976 70),(R u43 Z3016 43),Z5193⟩,⟨⟨(R u87 Z1198 87),(R Z7191 u74 74),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u43 Z2212 43),Z3357,Z5353⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5693,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1501 94),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u113 Z2553 113),Z3873⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z6105 u16 16) u80 80),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1772,(R Z7696 u64 64),Z1772,Z1772⟩,Z2821,Z4498⟩,⟨⟨Z1021,Z6788,Z1021,Z1021⟩,Z2046,(R u124 Z3096 124),Z5217⟩,⟨⟨(R u87 Z1236 87),(R (R Z7247 u64 64) u74 74),(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u107 Z2239 107),Z3521,Z5443⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5739,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1588,(R Z7410 u64 64),Z1588,Z1588⟩,Z2647,Z4194⟩,⟨⟨(R Z749 u16 16),(R (R Z6246 u16 16) u80 80),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1856,(R Z2864 u64 64),Z4554⟩,⟨⟨(R u87 Z1082 87),(R (R Z7054 u16 16) u80 80),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u8 Z2067 8),(R Z3153 u126 126),Z5264⟩,⟨⟨(R u26 Z1317 26),(R (R Z7305 u16 16) u80 80),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u45 Z2330 45),Z3632,Z5467⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),Z5768,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1615 87),Z7451,(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u49 Z2688 49),Z4240⟩,⟨⟨Z932,Z6312,Z932,Z932⟩,(R u45 Z1892 45),Z2887,Z4636⟩,⟨⟨(R u70 Z1140 70),(R (R (R Z7173 u16 16) u74 74) u80 80),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R Z2100 u72 72),Z3250,Z5297⟩,⟨⟨Z1393,(R (R Z7328 u16 16) u80 80),Z1393,Z1393⟩,(R Z2457 u16 16),Z3716,Z5493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u124 (R u76 Z1458 76) 124),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,(R u113 Z2520 113),Z3800⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z5827,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7639,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2784 u126 126),Z4356⟩,⟨⟨Z999,(R (R (R Z6748 u16 16) u74 74) u80 80),Z999,Z999⟩,(R u70 Z1988 70),(R u124 (R u107 Z3033 107) 124),Z5199⟩,⟨⟨(R u8 Z1213 8),(R (R Z7201 u64 64) u74 74),(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R u43 Z2217 43),Z3397,Z5372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5701,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 (R u78 Z1553 78) 94),(R (R Z7385 u16 16) u80 80),(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,(R u113 Z2558 113),Z3877⟩,⟨⟨(R u107 Z558 107),(R Z6174 u74 74),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1780,(R Z7729 u64 64),Z1780,Z1780⟩,(R u87 Z2828 87),Z4514⟩,⟨⟨Z1027,(R Z6805 u64 64),Z1027,Z1027⟩,(R u8 Z2053 8),(R u124 (R Z3103 u108 108) 124),Z5248⟩,⟨⟨Z1292,(R (R Z7292 u64 64) u74 74),Z1292,Z1292⟩,(R u43 Z2244 43),Z3589,Z5447⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5749,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u87 Z1603 87),Z7423,(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R Z2652 u60 60),Z4210⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z6264 u16 16) u80 80),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z1866,Z2868,Z4564⟩,⟨⟨Z1096,(R (R Z7062 u16 16) u80 80),Z1096,Z1096⟩,Z2077,(R (R u62 (R Z3182 u30 30) 62) u64 64),Z5270⟩,⟨⟨(R u26 Z1327 26),(R (R Z7309 u16 16) u80 80),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u62 (R u45 Z2335 45) 62),Z3671,Z5473⟩⟩,⟨⟨⟨Z300,Z5774,Z300,Z300⟩,⟨Z1621,(R Z7482 u64 64),Z1621,Z1621⟩,(R u113 Z2713 113),Z4256⟩,⟨⟨(R Z959 u23 23),Z6344,(R Z959 u23 23),(R Z959 u23 23)⟩,Z1939,(R u113 Z2924 113),Z4656⟩,⟨⟨(R u87 Z1177 87),(R (R (R Z7177 u16 16) u74 74) u80 80),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u109 (R u107 Z2139 107) 109),Z3262,Z5303⟩,⟨⟨Z1408,(R (R Z7333 u16 16) u80 80),Z1408,Z1408⟩,(R (R Z2482 u108 108) u110 110),Z3735,Z5499⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5681,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1480,(R (R Z7357 u16 16) u80 80),Z1480,Z1480⟩,(R u49 Z2525 49),Z3826⟩,⟨⟨(R u1 Z414 1),Z5839,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1731,Z7648,Z1731,Z1731⟩,Z2789,Z4474⟩,⟨⟨Z1004,(R (R Z6766 u16 16) u80 80),Z1004,Z1004⟩,Z2017,(R u107 Z3045 107),Z5204⟩,⟨⟨(R u8 Z1218 8),(R Z7225 u74 74),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u43 Z2224 43),Z3464,Z5376⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5711,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1573,(R (R Z7390 u16 16) u80 80),Z1573,Z1573⟩,(R u113 Z2602 113),Z3881⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z6212 u74 74),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u43 Z1789 43),(R Z7747 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2834,Z4530⟩,⟨⟨Z1031,(R Z6828 u64 64),Z1031,Z1031⟩,(R u8 Z2058 8),(R u62 (R u45 Z3115 45) 62),Z5252⟩,⟨⟨(R Z1304 u90 90),(R (R Z7296 u16 16) u80 80),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u45 Z2301 45),Z3613,Z5453⟩⟩,⟨⟨⟨(R u76 Z187 76),Z5756,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u87 Z1607 87),Z7430,(R u87 Z1607 87),(R u87 Z1607 87)⟩,Z2666,Z4220⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6280 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1876,Z2877,Z4572⟩,⟨⟨(R u94 Z1126 94),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z2083,Z3229,Z5276⟩,⟨⟨Z1363,(R (R Z7317 u16 16) u80 80),Z1363,Z1363⟩,(R u45 (R u43 Z2394 43) 45),Z3680,Z5477⟩⟩,⟨⟨⟨Z341,Z5782,Z341,Z341⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z7506,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2725 113),Z4284⟩,⟨⟨(R u87 Z980 87),Z6478,(R u87 Z980 87),(R u87 Z980 87)⟩,Z1957,Z2942,Z4690⟩,⟨⟨(R u87 Z1181 87),(R (R (R Z7182 u16 16) u74 74) u80 80),(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2175,(R u124 Z3297 124),Z5316⟩,⟨⟨Z1412,(R (R Z7338 u16 16) u80 80),Z1412,Z1412⟩,(R u113 Z2506 113),Z3758,Z5655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5687,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1494 94),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u113 Z2549 113),Z3837⟩,⟨⟨(R u43 Z531 43),Z5849,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1756,Z7683,Z1756,Z1756⟩,(R Z2810 u23 23),Z4488⟩,⟨⟨Z1016,(R (R Z6775 u16 16) u80 80),Z1016,Z1016⟩,Z2022,(R u124 Z3087 124),Z5212⟩,⟨⟨(R u87 Z1229 87),(R Z7236 u74 74),(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u107 Z2235 107),Z3500,Z5391⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5726,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1579,(R (R (R Z7397 u16 16) u64 64) u80 80),Z1579,Z1579⟩,(R u113 Z2616 113),Z3885⟩,⟨⟨Z724,(R (R Z6235 u16 16) u80 80),Z724,Z724⟩,⟨Z1833,(R Z7839 u64 64),Z1833,Z1833⟩,Z2847,Z4538⟩,⟨⟨Z1037,(R Z6877 u64 64),Z1037,Z1037⟩,Z2063,(R u109 Z3145 109),Z5258⟩,⟨⟨(R u26 Z1310 26),(R (R Z7301 u16 16) u80 80),(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u45 Z2312 45),Z3617,Z5463⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5762,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1611,Z7440,Z1611,Z1611⟩,Z2673,Z4232⟩,⟨⟨Z883,Z6304,Z883,Z883⟩,(R Z1887 u108 108),Z2882,Z4588⟩,⟨⟨(R u70 Z1133 70),Z7129,(R u70 Z1133 70),(R u70 Z1133 70)⟩,Z2092,(R Z3236 u64 64),Z5287⟩,⟨⟨Z1381,(R (R Z7321 u16 16) u80 80),Z1381,Z1381⟩,(R u109 (R u107 Z2420 107) 109),Z3708,Z5487⟩⟩,⟨⟨⟨(R u87 Z345 87),Z5810,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u94 Z1652 94),Z7567,(R u94 Z1652 94),(R u94 Z1652 94)⟩,(R u62 Z2749 62),Z4322⟩,⟨⟨Z990,Z6560,Z990,Z990⟩,(R Z1967 u6 6),(R u124 Z2986 124),Z4706⟩,⟨⟨(R u87 Z1193 87),(R (R (R Z7186 u16 16) u74 74) u80 80),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R (R Z2202 u108 108) u110 110),(R Z3314 u126 126),Z5322⟩,⟨⟨Z1418,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1418,Z1418⟩,(R u113 Z2510 113),Z3762,Z5659⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5666,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u124 Z1448 124),(R (R Z7349 u16 16) u80 80),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u113 Z2517 113),Z3793⟩,⟨⟨(R u8 Z372 8),Z5822,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u94 Z1666 94),Z7595,(R u94 Z1666 94),(R u94 Z1666 94)⟩,Z2772,Z4340⟩,⟨⟨Z996,(R Z6628 u64 64),Z996,Z996⟩,(R u70 Z1979 70),(R u43 Z3018 43),Z5196⟩,⟨⟨(R u87 Z1200 87),(R Z7192 u74 74),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u43 Z2213 43),Z3392,Z5358⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5694,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1518 u77 77),(R (R Z7381 u16 16) u80 80),(R Z1518 u77 77),(R Z1518 u77 77)⟩,(R u113 Z2555 113),Z3874⟩,⟨⟨(R u107 Z551 107),(R (R Z6108 u16 16) u80 80),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1774,Z7708,Z1774,Z1774⟩,(R u87 Z2822 87),Z4500⟩,⟨⟨Z1022,(R Z6792 u64 64),Z1022,Z1022⟩,Z2047,(R u124 (R Z3099 u108 108) 124),Z5218⟩,⟨⟨(R Z1253 u72 72),(R Z7253 u74 74),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u107 Z2240 107),Z3566,Z5444⟩⟩,⟨⟨⟨Z141,Z5742,Z141,Z141⟩,⟨Z1591,Z7412,Z1591,Z1591⟩,(R Z2649 u60 60),Z4196⟩,⟨⟨Z750,(R (R Z6248 u16 16) u80 80),Z750,Z750⟩,Z1859,(R Z2865 u64 64),Z4556⟩,⟨⟨(R u87 Z1083 87),(R (R Z7057 u16 16) u80 80),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u8 Z2068 8),(R (R u62 Z3179 62) u64 64),Z5267⟩,⟨⟨(R u26 Z1321 26),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u45 Z2331 45),Z3633,Z5468⟩⟩,⟨⟨⟨(R u78 (R u70 Z291 70) 78),Z5769,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1616 87),(R Z7452 u64 64),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u49 Z2694 49),Z4250⟩,⟨⟨(R Z933 u90 90),Z6328,(R Z933 u90 90),(R Z933 u90 90)⟩,(R u109 Z1918 109),Z2889,Z4646⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),(R (R (R Z7174 u16 16) u74 74) u80 80),(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,(R Z2101 u72 72),Z3252,Z5298⟩,⟨⟨Z1394,(R (R Z7330 u16 16) u80 80),Z1394,Z1394⟩,(R (R Z2458 u16 16) u64 64),Z3719,Z5494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u124 (R u76 Z1459 76) 124),(R (R Z7354 u16 16) u80 80),(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,(R u113 Z2521 113),Z3810⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5828,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7641,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2785 u126 126),Z4368⟩,⟨⟨Z1001,(R Z6752 u74 74),Z1001,Z1001⟩,(R Z1990 u110 110),(R u124 (R u107 Z3035 107) 124),Z5200⟩,⟨⟨(R u8 Z1215 8),(R Z7215 u74 74),(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u43 Z2221 43),Z3399,Z5373⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5704,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u94 (R u78 Z1559 78) 94),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u94 (R u78 Z1559 78) 94),(R u94 (R u78 Z1559 78) 94)⟩,(R u49 Z2576 49),Z3878⟩,⟨⟨(R u76 Z599 76),(R Z6176 u74 74),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1781,(R Z7732 u64 64),Z1781,Z1781⟩,Z2830,Z4516⟩,⟨⟨Z1028,Z6824,Z1028,Z1028⟩,Z2054,(R u124 (R Z3104 u108 108) 124),Z5249⟩,⟨⟨Z1293,(R (R Z7293 u16 16) u80 80),Z1293,Z1293⟩,(R u43 Z2247 43),Z3591,Z5448⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5753,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1604,Z7424,Z1604,Z1604⟩,(R u124 Z2659 124),Z4212⟩,⟨⟨(R Z776 u77 77),(R (R Z6270 u16 16) u80 80),(R Z776 u77 77),(R Z776 u77 77)⟩,Z1867,Z2871,Z4566⟩,⟨⟨Z1099,(R (R Z7063 u16 16) u80 80),Z1099,Z1099⟩,Z2078,(R u62 (R Z3183 u30 30) 62),Z5271⟩,⟨⟨(R (R u26 Z1329 26) u30 30),(R (R Z7310 u16 16) u80 80),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,(R u62 (R u45 Z2337 45) 62),Z3672,Z5474⟩⟩,⟨⟨⟨(R u8 Z304 8),Z5775,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1625,Z7484,Z1625,Z1625⟩,(R u113 Z2714 113),Z4268⟩,⟨⟨Z960,Z6356,Z960,Z960⟩,Z1943,(R u113 Z2928 113),Z4672⟩,⟨⟨(R u87 Z1178 87),(R (R (R Z7178 u16 16) u74 74) u80 80),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u109 (R u107 Z2140 107) 109),Z3263,Z5306⟩,⟨⟨Z1409,(R (R Z7335 u16 16) u80 80),Z1409,Z1409⟩,(R (R (R Z2483 u80 80) u108 108) u110 110),Z3737,Z5502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1489 u30 30),(R (R Z7358 u16 16) u80 80),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u49 Z2527 49),Z3829⟩,⟨⟨(R u65 Z446 65),Z5842,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1742,Z7663,Z1742,Z1742⟩,Z2792,Z4476⟩,⟨⟨Z1005,(R (R Z6767 u16 16) u80 80),Z1005,Z1005⟩,Z2018,(R u124 Z3082 124),Z5207⟩,⟨⟨Z1219,(R Z7227 u74 74),Z1219,Z1219⟩,(R u43 Z2225 43),Z3465,Z5377⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5712,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1575,(R (R Z7392 u16 16) u80 80),Z1575,Z1575⟩,(R u113 Z2603 113),Z3882⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R Z6228 u74 74),(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u107 Z1815 107),(R Z7762 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2840,Z4532⟩,⟨⟨Z1032,Z6840,Z1032,Z1032⟩,(R u8 Z2059 8),(R u45 Z3117 45),Z5253⟩,⟨⟨(R Z1305 u90 90),(R (R Z7297 u16 16) u80 80),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u45 Z2309 45),Z3614,Z5454⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5757,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1608,Z7432,Z1608,Z1608⟩,(R u124 Z2668 124),Z4224⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6288 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1879,Z2879,Z4574⟩,⟨⟨(R u94 (R u70 Z1129 70) 94),Z7087,(R u94 (R u70 Z1129 70) 94),(R u94 (R u70 Z1129 70) 94)⟩,Z2086,(R Z3232 u64 64),Z5281⟩,⟨⟨Z1365,(R (R Z7318 u16 16) u80 80),Z1365,Z1365⟩,(R u45 (R u43 Z2395 43) 45),Z3682,Z5480⟩⟩,⟨⟨⟨(R u87 Z342 87),Z5785,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z7507,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2726 113),Z4296⟩,⟨⟨Z982,Z6502,Z982,Z982⟩,Z1960,Z2946,Z4692⟩,⟨⟨(R u87 Z1182 87),(R (R (R Z7183 u16 16) u74 74) u80 80),(R u87 Z1182 87),(R u87 Z1182 87)⟩,Z2176,(R u124 Z3307 124),Z5317⟩,⟨⟨Z1413,(R (R Z7339 u16 16) u80 80),Z1413,Z1413⟩,(R u113 Z2507 113),Z3759,Z5656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1496 94),(R (R Z7372 u16 16) u80 80),(R u94 Z1496 94),(R u94 Z1496 94)⟩,(R u113 Z2550 113),Z3861⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z5853,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1768,Z7689,Z1768,Z1768⟩,Z2815,Z4492⟩,⟨⟨Z1017,(R (R Z6777 u16 16) u80 80),Z1017,Z1017⟩,Z2029,(R u124 Z3089 124),Z5213⟩,⟨⟨(R u87 Z1231 87),(R Z7238 u74 74),(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u107 Z2236 107),Z3501,Z5404⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5731,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1582,Z7399,Z1582,Z1582⟩,(R u113 Z2617 113),Z3886⟩,⟨⟨(R Z746 u16 16),(R (R Z6236 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1837,(R Z7841 u64 64),Z1837,Z1837⟩,Z2852,Z4540⟩,⟨⟨(R Z1065 u23 23),(R Z6880 u64 64),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u8 Z2064 8),(R u109 Z3147 109),Z5260⟩,⟨⟨(R u26 Z1311 26),(R (R Z7302 u16 16) u80 80),(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u109 Z2322 109),Z3618,Z5464⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5763,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1612 87),Z7442,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u124 Z2674 124),Z4234⟩,⟨⟨(R u26 Z894 26),Z6306,(R u26 Z894 26),(R u26 Z894 26)⟩,(R Z1888 u108 108),Z2884,Z4620⟩,⟨⟨(R u94 (R u70 Z1135 70) 94),Z7159,(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,(R Z2097 u72 72),Z3237,Z5291⟩,⟨⟨Z1382,(R (R Z7322 u16 16) u80 80),Z1382,Z1382⟩,(R u109 (R u107 Z2421 107) 109),Z3710,Z5488⟩⟩,⟨⟨⟨(R u87 Z346 87),Z5813,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u94 Z1653 94),Z7568,(R u94 Z1653 94),(R u94 Z1653 94)⟩,Z2750,Z4324⟩,⟨⟨Z992,Z6564,Z992,Z992⟩,(R Z1969 u6 6),(R (R Z2997 u90 90) u126 126),Z4708⟩,⟨⟨(R u87 Z1194 87),(R (R (R (R Z7187 u16 16) u64 64) u74 74) u80 80),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R (R (R Z2203 u74 74) u108 108) u110 110),Z3317,Z5323⟩,⟨⟨(R u26 Z1424 26),(R (R Z7343 u16 16) u80 80),(R u26 Z1424 26),(R u26 Z1424 26)⟩,(R u113 Z2513 113),Z3763,Z5662⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5667,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u124 (R u76 Z1449 76) 124),(R (R Z7350 u16 16) u80 80),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,(R u113 Z2518 113),Z3794⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z5823,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R Z1676 u80 80),Z7628,(R Z1676 u80 80),(R Z1676 u80 80)⟩,(R Z2781 u126 126),Z4346⟩,⟨⟨Z997,(R Z6700 u64 64),Z997,Z997⟩,(R u70 Z1982 70),(R u124 (R u107 Z3028 107) 124),Z5197⟩,⟨⟨Z1201,(R Z7198 u74 74),Z1201,Z1201⟩,(R u43 Z2214 43),Z3393,Z5359⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z5697,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u94 Z1547 94),(R (R Z7383 u16 16) u80 80),(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u113 Z2556 113),Z3875⟩,⟨⟨(R u107 Z554 107),(R (R (R Z6170 u16 16) u74 74) u80 80),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1775,Z7710,Z1775,Z1775⟩,(R u87 Z2823 87),Z4510⟩,⟨⟨Z1025,Z6794,Z1025,Z1025⟩,Z2048,(R u124 (R Z3101 u108 108) 124),Z5221⟩,⟨⟨Z1254,(R Z7255 u74 74),Z1254,Z1254⟩,(R (R u107 Z2241 107) u108 108),Z3572,Z5445⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5743,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1600 87),Z7413,(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R Z2650 u60 60),Z4206⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z6250 u16 16) u80 80),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z1862,(R Z2866 u64 64),Z4558⟩,⟨⟨Z1093,(R (R Z7058 u16 16) u80 80),Z1093,Z1093⟩,(R u8 Z2069 8),(R (R u62 (R Z3180 u30 30) 62) u64 64),Z5268⟩,⟨⟨(R u26 Z1322 26),(R (R Z7307 u16 16) u80 80),(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u62 (R u45 Z2332 45) 62),Z3639,Z5469⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),Z5770,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1617,Z7464,Z1617,Z1617⟩,(R u113 Z2708 113),Z4252⟩,⟨⟨(R Z934 u90 90),Z6332,(R Z934 u90 90),(R Z934 u90 90)⟩,(R u109 Z1930 109),Z2893,Z4648⟩,⟨⟨(R u87 Z1175 87),(R (R (R Z7175 u16 16) u74 74) u80 80),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u45 (R u43 Z2103 43) 45),Z3258,Z5299⟩,⟨⟨Z1395,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1395,Z1395⟩,(R (R Z2459 u16 16) u64 64),Z3721,Z5495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5676,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1466,(R (R Z7355 u16 16) u80 80),Z1466,Z1466⟩,(R u49 Z2523 49),Z3818⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z5831,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7642 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2786 u126 126),Z4470⟩,⟨⟨Z1002,(R (R Z6764 u16 16) u80 80),Z1002,Z1002⟩,Z1996,(R u107 Z3041 107),Z5202⟩,⟨⟨Z1216,(R Z7217 u74 74),Z1216,Z1216⟩,(R u43 Z2222 43),Z3460,Z5374⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z5709,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R u94 (R Z1567 u90 90) 94) u126 126),(R (R Z7388 u16 16) u80 80),(R (R u94 (R Z1567 u90 90) 94) u126 126),(R (R u94 (R Z1567 u90 90) 94) u126 126)⟩,(R u49 Z2579 49),Z3879⟩,⟨⟨(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108),(R Z6196 u74 74),(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108)⟩,⟨Z1782,Z7742,Z1782,Z1782⟩,(R u87 Z2831 87),Z4520⟩,⟨⟨Z1029,Z6825,Z1029,Z1029⟩,(R u8 Z2056 8),Z3105,Z5250⟩,⟨⟨(R Z1301 u90 90),(R (R Z7294 u16 16) u80 80),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u45 Z2299 45),Z3595,Z5449⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5754,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1605,Z7428,Z1605,Z1605⟩,Z2660,Z4214⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6272 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1870,Z2875,Z4568⟩,⟨⟨Z1102,(R (R Z7064 u16 16) u80 80),Z1102,Z1102⟩,Z2080,(R (R u62 (R Z3184 u30 30) 62) u64 64),Z5272⟩,⟨⟨Z1360,(R (R Z7314 u16 16) u80 80),Z1360,Z1360⟩,(R u45 (R u43 Z2383 43) 45),Z3675,Z5475⟩⟩,⟨⟨⟨(R u8 Z309 8),Z5778,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z7485 u64 64),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2718 113),Z4274⟩,⟨⟨(R Z962 u23 23),Z6384,(R Z962 u23 23),(R Z962 u23 23)⟩,Z1949,(R u113 Z2934 113),Z4674⟩,⟨⟨(R u87 Z1179 87),(R (R (R Z7180 u16 16) u74 74) u80 80),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u109 (R u107 Z2141 107) 109),(R u124 Z3295 124),Z5309⟩,⟨⟨Z1410,(R (R Z7336 u16 16) u80 80),Z1410,Z1410⟩,(R (R (R Z2484 u80 80) u108 108) u110 110),Z3739,Z5505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1490 u30 30),(R (R Z7359 u16 16) u80 80),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u49 Z2528 49),Z3830⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z5843,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1754,Z7673,Z1754,Z1754⟩,Z2795,Z4480⟩,⟨⟨Z1008,(R (R Z6769 u16 16) u80 80),Z1008,Z1008⟩,Z2020,(R u124 Z3083 124),Z5210⟩,⟨⟨(R u8 Z1220 8),(R Z7228 u74 74),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u107 Z2232 107),Z3467,Z5378⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5713,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1576,(R (R Z7393 u16 16) u80 80),Z1576,Z1576⟩,(R u113 Z2604 113),Z3883⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108),(R (R Z6233 u16 16) u80 80),(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108)⟩,⟨(R u107 Z1818 107),(R Z7765 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2841,Z4534⟩,⟨⟨Z1033,(R Z6847 u64 64),Z1033,Z1033⟩,Z2060,(R u45 Z3121 45),Z5254⟩,⟨⟨Z1306,(R (R Z7299 u16 16) u80 80),Z1306,Z1306⟩,(R u45 Z2310 45),Z3615,Z5458⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5760,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1609 87),(R Z7433 u64 64),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u124 Z2671 124),Z4228⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1882,Z2880,Z4576⟩,⟨⟨(R u70 Z1131 70),Z7108,(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z2087,(R Z3234 u64 64),Z5284⟩,⟨⟨Z1366,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1366,Z1366⟩,(R u109 (R u107 Z2409 107) 109),Z3684,Z5482⟩⟩,⟨⟨⟨(R u87 Z343 87),Z5795,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7511 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2734,Z4300⟩,⟨⟨Z986,Z6540,Z986,Z986⟩,Z1964,(R u62 (R u26 Z2965 26) 62),Z4694⟩,⟨⟨(R u87 Z1183 87),(R (R (R Z7184 u16 16) u74 74) u80 80),(R u87 Z1183 87),(R u87 Z1183 87)⟩,Z2177,(R u124 Z3308 124),Z5320⟩,⟨⟨(R u26 Z1414 26),(R (R Z7340 u16 16) u80 80),(R u26 Z1414 26),(R u26 Z1414 26)⟩,(R u113 Z2508 113),Z3760,Z5657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5689,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 Z1497 94),(R (R Z7373 u16 16) u80 80),(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u113 Z2551 113),Z3866⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z5859,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1769,Z7693,Z1769,Z1769⟩,Z2816,Z4494⟩,⟨⟨Z1018,Z6779,Z1018,Z1018⟩,Z2043,(R u124 Z3091 124),Z5214⟩,⟨⟨(R u87 Z1232 87),(R Z7244 u74 74),(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u107 Z2237 107),Z3506,Z5408⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5737,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1584,Z7405,Z1584,Z1584⟩,Z2626,Z3954⟩,⟨⟨(R Z747 u16 16),(R (R Z6242 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1849,(R Z7845 u64 64),Z1849,Z1849⟩,Z2853,Z4550⟩,⟨⟨(R Z1068 u23 23),(R (R (R Z7037 u16 16) u74 74) u80 80),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u8 Z2065 8),(R u109 Z3150 109),Z5262⟩,⟨⟨(R u26 Z1315 26),(R (R Z7303 u16 16) u80 80),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u109 Z2325 109),Z3619,Z5465⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5764,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1613 87),(R Z7443 u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,Z2677,Z4236⟩,⟨⟨(R Z930 u90 90),Z6308,(R Z930 u90 90),(R Z930 u90 90)⟩,(R Z1889 u108 108),Z2885,Z4626⟩,⟨⟨(R u94 Z1136 94),Z7160,(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R Z2098 u72 72),Z3241,Z5293⟩,⟨⟨Z1383,(R (R Z7325 u16 16) u80 80),Z1383,Z1383⟩,Z2435,Z3712,Z5489⟩⟩,⟨⟨⟨(R Z348 u72 72),Z5817,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u94 Z1655 94),Z7576,(R u94 Z1655 94),(R u94 Z1655 94)⟩,(R u62 Z2754 62),Z4330⟩,⟨⟨Z993,Z6614,Z993,Z993⟩,Z1970,Z2999,Z4718⟩,⟨⟨(R u87 Z1195 87),(R Z7189 u74 74),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R (R (R Z2204 u74 74) u108 108) u110 110),Z3319,Z5326⟩,⟨⟨(R u76 Z1445 76),(R (R Z7345 u16 16) u80 80),(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u113 Z2514 113),Z3764,Z5663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18957 ok18957)
