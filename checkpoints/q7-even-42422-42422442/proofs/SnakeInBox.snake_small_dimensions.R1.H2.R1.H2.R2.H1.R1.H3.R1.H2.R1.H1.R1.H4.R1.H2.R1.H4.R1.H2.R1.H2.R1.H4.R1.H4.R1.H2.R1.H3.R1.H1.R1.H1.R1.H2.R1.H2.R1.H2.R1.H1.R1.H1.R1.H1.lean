import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s22628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144024269602144328) (lf 57349) (lf 57349)) (node (lf 100617462112403) (lf 14227767360) (lf 100617462112403) (lf 100617462112403)) (node (lf 974931) (lf 12617777172) (lf 974931) (lf 974931)) (lf 9335178535360133824700)) (node (node (lf 1006739467) (lf 1135019264605519888) (lf 1006739467) (lf 1006739467)) (node (lf 138001528610987) (lf 1135023666544738388) (lf 138001528610987) (lf 138001528610987)) (node (lf 1040479) (lf 936838887815708708) (lf 1040479) (lf 1040479)) (lf 3162411)) (node (node (lf 12282159251) (lf 12482723868) (lf 12282159251) (lf 12282159251)) (node (lf 57729796874309) (lf 116011094310920) (lf 57729796874309) (lf 57729796874309)) (lf 15503777959) (lf 3178861)) (node (node (lf 303139) (lf 10604118046) (lf 303139) (lf 303139)) (node (lf 100949364644900102929465358) (lf 1071972723750453328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727329415253) (lf 138546787147804))) (node (node (node (lf 1204363) (lf 229392) (lf 1204363) (lf 1204363)) (node (lf 29140480991253) (lf 123159530176596) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568218308758) (lf 134148203675668) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 17114833121)) (node (node (lf 9887797112474035109892) (lf 7526983234382605828120) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 69823350956091) (lf 1144016568390123578) (lf 69823350956091) (lf 69823350956091)) (node (lf 876645) (lf 8781587021274110623786) (lf 876645) (lf 876645)) (lf 3408193)) (node (node (lf 88520954929289) (lf 1008905279020367900) (lf 88520954929289) (lf 88520954929289)) (node (lf 1044949476249747652) (lf 116012436029460) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7449960491) (lf 3391869)) (node (node (lf 12148056197) (lf 918821190502973470) (lf 12148056197) (lf 12148056197)) (node (lf 8781650092016033906830) (lf 7674584199774221926408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443416757) (lf 1144021518340046878))) (node (node (node (lf 13221568645) (lf 12080021520) (lf 13221568645) (lf 13221568645)) (node (lf 135802505322675) (lf 900818886352961588) (lf 135802505322675) (lf 135802505322675)) (node (lf 1810635) (lf 91270202982438) (lf 1810635) (lf 1810635)) (lf 3293455)) (node (node (lf 44531361898509) (lf 837769596450062360) (lf 44531361898509) (lf 44531361898509)) (node (lf 565315) (lf 1135020364117164096) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1071961177536184382) (lf 1990851) (lf 1990851)) (lf 3342667)) (node (node (lf 12550627475) (lf 112155286831132) (lf 12550627475) (lf 12550627475)) (node (lf 42336231399437) (lf 1098994318561935396) (lf 42336231399437) (lf 42336231399437)) (lf 13429788191944845590604) (lf 1597456)) (node (node (lf 1908903) (lf 1144001175227334686) (lf 1908903) (lf 1908903)) (node (lf 62128917192777) (lf 87970325921804) (lf 62128917192777) (lf 62128917192777)) (lf 2023669) (lf 15033983072))) (node (node (node (lf 13356032135) (lf 123157516910608) (lf 13356032135) (lf 13356032135)) (node (lf 11584834533905444192282) (lf 900822192269885498) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8389402717) (lf 114361827065936) (lf 8389402717) (lf 8389402717)) (lf 3522845)) (node (node (lf 46731190542357) (lf 9371954879332323426328) (lf 46731190542357) (lf 46731190542357)) (node (lf 125908377247941) (lf 9372081006510169096264) (lf 125908377247941) (lf 125908377247941)) (lf 16443547845) (lf 3359067)) (node (node (lf 88521357582479) (lf 1008922871206674460) (lf 88521357582479) (lf 88521357582479)) (node (lf 130306960662733) (lf 1098994319501459506) (lf 130306960662733) (lf 130306960662733)) (lf 139654017663182) (lf 107212987154460)) (node (node (lf 1548459) (lf 15033876576) (lf 1548459) (lf 1548459)) (node (lf 1990867) (lf 882793497424855054) (lf 1990867) (lf 1990867)) (lf 16846315707) (lf 112163273752652)))) (node (node (node (node (lf 155655) (lf 1144030866671910996) (lf 155655) (lf 155655)) (node (lf 102816619585683) (lf 17046683712) (lf 102816619585683) (lf 102816619585683)) (node (lf 581655) (lf 130852622024724) (lf 581655) (lf 581655)) (lf 14093884496544902398014)) (node (node (lf 10403029131) (lf 10200776728) (lf 10403029131) (lf 10403029131)) (node (lf 9224227824150620029098) (lf 954865381221597242) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2089183) (lf 1062952877159186468) (lf 2089183) (lf 2089183)) (lf 3162419)) (node (node (lf 6715326495144419672198) (lf 13825064988) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99135164195684672269221896) (lf 950363984375562252) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1621357445551800420) (lf 3408241)) (node (node (lf 1351843) (lf 810734798640676894) (lf 1351843) (lf 1351843)) (node (lf 131405666967755) (lf 7674476113383164837896) (lf 131405666967755) (lf 131405666967755)) (lf 68727329169461) (lf 13087522846))) (node (node (node (lf 7158066364012550996100) (lf 109955994845200) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64325255864357) (lf 15033303136) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 134153036005396) (lf 6510288969) (lf 6510288969)) (lf 3162371)) (node (node (lf 1171471) (lf 12215058456) (lf 1171471) (lf 1171471)) (node (lf 105015911309471) (lf 1008916274136809536) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892581) (lf 936852088532107314) (lf 1892581) (lf 1892581)) (lf 3522881)) (node (node (lf 87971199107208) (lf 12214337564) (lf 87971199107208) (lf 87971199107208)) (node (lf 1044949476249731208) (lf 14161281080) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 15906726091) (lf 3506557)) (node (node (lf 161630826807302) (lf 86868935311390) (lf 161630826807302) (lf 161630826807302)) (node (lf 44535523155985) (lf 936823494652919816) (lf 44535523155985) (lf 44535523155985)) (lf 2023543) (lf 1597622))) (node (node (node (lf 882795696314450053) (lf 13422362640) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 855784546461073558) (lf 1135006070465888308) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056415) (lf 103365502828586) (lf 2056415) (lf 2056415)) (lf 3522833)) (node (node (lf 1225023080250851340) (lf 1144014371111813144) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1663171) (lf 1144030862041055296) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1062957276816310340) (lf 7047258149) (lf 7047258149)) (lf 3490125)) (node (node (lf 10478164980977407000588) (lf 7516717084) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 59928551661581) (lf 116009885696042) (lf 59928551661581) (lf 59928551661581)) (lf 1135037413930598604) (lf 89620398440472)) (node (node (lf 15637717129) (lf 113261777895476) (lf 15637717129) (lf 15637717129)) (node (lf 114912858317001) (lf 1062937482385784844) (lf 114912858317001) (lf 114912858317001)) (lf 2056315) (lf 17046986878))) (node (node (node (lf 9739988966106397196292) (lf 109955995140112) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11585104749883086422042) (lf 109963377180736) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241820701) (lf 134153036365940) (lf 6241820701) (lf 6241820701)) (lf 3473695)) (node (node (lf 83418980840614172431630340) (lf 100066161573916) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8412634141899923931268) (lf 1144026463994773580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1892455) (lf 3318163)) (node (node (lf 105014031999119) (lf 1135030259721961500) (lf 105014031999119) (lf 105014031999119)) (node (lf 121509793800333) (lf 116011631607876) (lf 121509793800333) (lf 121509793800333)) (lf 62129856913489) (lf 1597468)) (node (node (lf 1351821) (lf 12482773050) (lf 1351821) (lf 1351821)) (node (lf 102762974726248130400632900) (lf 1098966279539032078) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14020088513050675347548) (lf 139651064447102)))) (node (node (node (node (lf 1138821) (lf 139651063988336) (lf 1138821) (lf 1138821)) (node (lf 8929061901273753084066) (lf 116561923440716) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2023635) (lf 103365099159572) (lf 2023635) (lf 2023635)) (lf 17114816759)) (node (node (lf 13624270987) (lf 954846689523630104) (lf 13624270987) (lf 13624270987)) (node (lf 9224227823600260169882) (lf 8265060181606887161914) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457348696) (lf 9002947946860493013028) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211577)) (node (node (lf 31337759285257) (lf 16912449564) (lf 31337759285257) (lf 31337759285257)) (node (lf 114912455614661) (lf 1062965519932293132) (lf 114912455614661) (lf 114912455614661)) (lf 1908967) (lf 3178869)) (node (node (lf 1315079680977813508) (lf 900819991636017182) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 131405666967695) (lf 936823494652624904) (lf 131405666967695) (lf 131405666967695)) (lf 16443662549) (lf 918841536971112478))) (node (node (node (lf 2483101701) (lf 138546786828304) (lf 2483101701) (lf 2483101701)) (node (lf 134702322573477) (lf 17046683760) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007709) (lf 765702107344224292) (lf 1007709) (lf 1007709)) (lf 3285391)) (node (node (lf 113810124955787) (lf 112160387203096) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015844192414) (lf 927853678659469376) (lf 105015844192414) (lf 105015844192414)) (node (lf 1876131) (lf 127555966140472) (lf 1876131) (lf 1876131)) (lf 3260741)) (node (node (lf 1946378251) (lf 139650191573020) (lf 1946378251) (lf 1946378251)) (node (lf 99740291179273090748661770) (lf 127557510103144) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040943787) (lf 3408255)) (node (node (lf 12282290311) (lf 9298059819944828796958) (lf 12282290311) (lf 12282290311)) (node (lf 53331750412305) (lf 1062952875280138248) (lf 53331750412305) (lf 53331750412305)) (lf 2089207) (lf 1597504))) (node (node (node (lf 2617368583) (lf 917520) (lf 2617368583) (lf 2617368583)) (node (lf 1107989974220062870) (lf 7822347327737772490804) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728667) (lf 103366039699506) (lf 1728667) (lf 1728667)) (lf 3408153)) (node (node (lf 1543675923) (lf 918817891968090136) (lf 1543675923) (lf 1543675923)) (node (lf 97926681079912863791333380) (lf 1144052852273938496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 1062977068025610344) (lf 7852564549) (lf 7852564549)) (lf 3375445)) (node (node (lf 1302559) (lf 1135017065582231580) (lf 1302559) (lf 1302559)) (node (lf 114912724082885) (lf 950373881993625642) (lf 114912724082885) (lf 114912724082885)) (lf 69826572574799) (lf 107214598766616)) (node (node (lf 1342104577679573002) (lf 138550545711156) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 114912791199944) (lf 7674701295563557027852) (lf 114912791199944) (lf 114912791199944)) (lf 8523833403) (lf 1135014320561684532))) (node (node (node (lf 110511187370119) (lf 7516717072) (lf 110511187370119) (lf 110511187370119)) (node (lf 138001528627387) (lf 123157516910656) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101305045) (lf 1071961175657136190) (lf 15101305045) (lf 15101305045)) (lf 3195173)) (node (node (lf 1677910035) (lf 927828389891653660) (lf 1677910035) (lf 1677910035)) (node (lf 5302198343) (lf 9298167932724164952142) (lf 5302198343) (lf 5302198343)) (lf 7986798631) (lf 3473761)) (node (node (lf 8191210140627843072142) (lf 12215107614) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8707800064226900869260) (lf 129757338894444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1657386792527921232) (lf 112155286855708)) (node (node (lf 1941645) (lf 116560715481146) (lf 1941645) (lf 1941645)) (node (lf 1098999269653364932) (lf 1062952875682791438) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1711436585663037532) (lf 112161125400640)))) (node (node (node (node (lf 1138823) (lf 10200743952) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 139651667968076) (lf 1482805) (lf 1482805)) (node (lf 1826967) (lf 103366038798356) (lf 1826967) (lf 1826967)) (lf 17114783935)) (node (node (lf 1155085) (lf 86871619387416) (lf 1155085) (lf 1155085)) (node (lf 16980091061) (lf 9371900854828492554298) (lf 16980091061) (lf 16980091061)) (node (lf 15101304993) (lf 8781587019075087368230) (lf 15101304993) (lf 15101304993)) (lf 3506491)) (node (node (lf 10330573011789929414664) (lf 98960341893148) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 128107132035269) (lf 14161281044) (lf 128107132035269) (lf 128107132035269)) (lf 7449976939) (lf 3449251)) (node (node (lf 10773348927598900822020) (lf 837756396404949022) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8781650092566125297862) (lf 882793497022201864) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16980549845) (lf 1008913529518686238))) (node (node (node (lf 2483200005) (lf 100066161573904) (lf 2483200005) (lf 2483200005)) (node (lf 134152566751396) (lf 1008906384169500724) (lf 134152566751396) (lf 134152566751396)) (node (lf 1007643) (lf 855774099891798052) (lf 1007643) (lf 1007643)) (lf 3547567)) (node (node (lf 113259295359110) (lf 10201464856) (lf 113259295359110) (lf 113259295359110)) (node (lf 175926223028280) (lf 1144026463994478656) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892515) (lf 1098992666072973368) (lf 1892515) (lf 1892515)) (lf 3408201)) (node (node (lf 3959676955) (lf 927843783054671900) (lf 3959676955) (lf 3959676955)) (node (lf 15772278987) (lf 950357388916310052) (lf 15772278987) (lf 15772278987)) (lf 1941613) (lf 3539327)) (node (node (lf 1035927981061849222) (lf 954849989938020382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388905489) (lf 8781587002582412951560) (lf 44535388905489) (lf 44535388905489)) (lf 16577880247) (lf 14228676692))) (node (node (node (lf 13355786375) (lf 98960341893136) (lf 13355786375) (lf 13355786375)) (node (lf 171527639564312) (lf 1135006070466281524) (lf 171527639564312) (lf 171527639564312)) (node (lf 9224371956932425629850) (lf 129753110380600) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391773)) (node (node (lf 945853788618670227) (lf 1134990677303099416) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 125907840344261) (lf 7822347338732888768584) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 8707800059272789360708) (lf 16443580645) (lf 16443580645)) (lf 3490133)) (node (node (lf 10551960982613777367054) (lf 1144026463994478620) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 112713566560397) (lf 1098994318964588586) (lf 112713566560397) (lf 112713566560397)) (lf 140203773452495) (lf 1008913529116033048)) (node (node (lf 15772115115) (lf 13423263816) (lf 15772115115) (lf 15772115115)) (node (lf 1728595) (lf 738678309348737038) (lf 1728595) (lf 1728595)) (lf 16980598971) (lf 1144021519816441908))) (node (node (node (lf 13490004101) (lf 1008916274136809488) (lf 13490004101) (lf 13490004101)) (node (lf 105015911276715) (lf 1144024268729729096) (lf 105015911276715) (lf 105015911276715)) (node (lf 16980353229) (lf 801730897383931940) (lf 16980353229) (lf 16980353229)) (lf 3326245)) (node (node (lf 10671562903) (lf 1134993975837704220) (lf 10671562903) (lf 10671562903)) (node (lf 15503843527) (lf 9372081013107238862932) (lf 15503843527) (lf 15503843527)) (lf 15638257863) (lf 3162467)) (node (node (lf 123156108132504) (lf 112160789856286) (lf 123156108132504) (lf 123156108132504)) (node (lf 1695823) (lf 950373883738456132) (lf 1695823) (lf 1695823)) (lf 16577880243) (lf 123158389325852)) (node (node (lf 1466419) (lf 139650460008506) (lf 1466419) (lf 1466419)) (node (lf 729171) (lf 8781587005880947834894) (lf 729171) (lf 729171)) (lf 16980549853) (lf 138549404860480))))) (node (node (node (node (node (lf 90117) (lf 1144026468625399884) (lf 90117) (lf 90117)) (node (lf 133602945179827) (lf 15033172032) (lf 133602945179827) (lf 133602945179827)) (node (lf 679959) (lf 104464342564884) (lf 679959) (lf 679959)) (lf 2089087)) (node (node (lf 2885787659) (lf 1135023662652096528) (lf 2885787659) (lf 2885787659)) (node (lf 102816351084699) (lf 1135030263614505056) (lf 102816351084699) (lf 102816351084699)) (node (lf 778271) (lf 1098968476816965668) (lf 778271) (lf 778271)) (lf 3195179)) (node (node (lf 10671546503) (lf 524316) (lf 10671546503) (lf 10671546503)) (node (lf 44535120437257) (lf 950337596096102412) (lf 44535120437257) (lf 44535120437257)) (lf 9076870068535266164902) (lf 3244397)) (node (node (lf 319523) (lf 138549069316126) (lf 319523) (lf 319523)) (node (lf 100949364644900102929432590) (lf 1099008065611399276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727329415221) (lf 138551552344092))) (node (node (node (lf 1335435) (lf 98959536390160) (lf 1335435) (lf 1335435)) (node (lf 64324987412517) (lf 14227996756) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288981) (lf 104466221613076) (lf 6510288981) (lf 6510288981)) (lf 2089185)) (node (node (lf 13758472331) (lf 711652311524687896) (lf 13758472331) (lf 13758472331)) (node (lf 69823350956063) (lf 918844280247222336) (lf 69823350956063) (lf 69823350956063)) (node (lf 876647) (lf 103366038847538) (lf 876647) (lf 876647)) (lf 3440961)) (node (node (lf 87971199107208) (lf 1135006070465789980) (lf 87971199107208) (lf 87971199107208)) (node (lf 936859236700815496) (lf 129756532932628) (lf 936859236700815496) (lf 936859236700815496)) (lf 7181262891) (lf 3416479)) (node (node (lf 15369412773) (lf 927828389891932190) (lf 15369412773) (lf 15369412773)) (node (lf 1712209) (lf 7674611221371986198536) (lf 1712209) (lf 1712209)) (lf 139104664461493) (lf 1490979))) (node (node (node (lf 11074117765) (lf 1490960) (lf 11074117765) (lf 11074117765)) (node (lf 100617327796375) (lf 918833285130879028) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 103365234393126) (lf 2056413) (lf 2056413)) (lf 3375377)) (node (node (lf 44531361898505) (lf 918834389742878744) (lf 44531361898505) (lf 44531361898505)) (node (lf 614467) (lf 1008922871206674496) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1098982775300456510) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375437)) (node (node (lf 12550627467) (lf 113254932676636) (lf 12550627467) (lf 12550627467)) (node (lf 59928820162629) (lf 950352991003951142) (lf 59928820162629) (lf 59928820162629)) (lf 15906726093) (lf 13087719440)) (node (node (lf 15637733513) (lf 12215287860) (lf 15637733513) (lf 15637733513)) (node (lf 53331750363153) (lf 103364831576076) (lf 53331750363153) (lf 53331750363153)) (lf 2023657) (lf 1597552))) (node (node (node (lf 7305658333200028598407) (lf 138550679928848) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11585104751532957909034) (lf 1008908583326974010) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321693) (lf 127555966599272) (lf 6510321693) (lf 6510321693)) (lf 3359007)) (node (node (lf 46732801155093) (lf 1134990677303492632) (lf 46732801155093) (lf 46732801155093)) (node (lf 117111747289221) (lf 927853680941187148) (lf 117111747289221) (lf 117111747289221)) (lf 16443547813) (lf 3391835)) (node (node (lf 105014166282383) (lf 116555749425180) (lf 105014166282383) (lf 105014166282383)) (node (lf 121510062301325) (lf 129756532932664) (lf 121510062301325) (lf 121510062301325)) (lf 139654017630414) (lf 286748)) (node (node (lf 1400973) (lf 1491056) (lf 1400973) (lf 1400973)) (node (lf 1728659) (lf 936836692953399310) (lf 1728659) (lf 1728659)) (lf 16846250171) (lf 116561320263764)))) (node (node (node (node (lf 155659) (lf 1135030264486920288) (lf 155659) (lf 155659)) (node (lf 133603213631667) (lf 112163608428616) (lf 133603213631667) (lf 133603213631667)) (node (lf 974871) (lf 134151156957204) (lf 974871) (lf 974871)) (lf 14093884496544365527102)) (node (node (lf 13624254603) (lf 837753097467166744) (lf 13624254603) (lf 13624254603)) (node (lf 9224227824150620029082) (lf 102262098100282) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826975) (lf 1098981674178215972) (lf 1826975) (lf 1826975)) (lf 3227955)) (node (node (lf 1253401) (lf 14227767324) (lf 1253401) (lf 1253401)) (node (lf 99135754491495030974873608) (lf 1004407179904008204) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 13282160193960349040712) (lf 3457393)) (node (node (lf 1368227) (lf 810734801861902366) (lf 1368227) (lf 1368227)) (node (lf 114912858300559) (lf 720654014831771656) (lf 114912858300559) (lf 114912858300559)) (lf 13724936101522781798452) (lf 878300893987373086))) (node (node (node (lf 1089541) (lf 112155286536208) (lf 1089541) (lf 1089541)) (node (lf 64325255864341) (lf 138553498501216) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288921) (lf 1071971067906097172) (lf 6510288921) (lf 6510288921)) (lf 3187075)) (node (node (lf 17043571204103) (lf 102264782405656) (lf 17043571204103) (lf 17043571204103)) (node (lf 140200551866551) (lf 109958679560256) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925349) (lf 1062952878098710578) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 10738671752) (lf 112162400469020) (lf 10738671752) (lf 10738671752)) (node (lf 1663051) (lf 14161510560) (lf 1663051) (lf 1663051)) (lf 15906726059) (lf 3539325)) (node (node (lf 161635054706722) (lf 1134993975837982750) (lf 161635054706722) (lf 161635054706722)) (node (lf 53331750412361) (lf 882808890184990728) (lf 53331750412361) (lf 53331750412361)) (lf 8523800691) (lf 12483584058))) (node (node (node (lf 1105927) (lf 13690830864) (lf 1105927) (lf 1105927)) (node (lf 1107989974220161190) (lf 1144013269854847028) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826971) (lf 1071950180540858410) (lf 1826971) (lf 1826971)) (lf 3227925)) (node (node (lf 1225023080250851336) (lf 837753097870065688) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1613893) (lf 123152819290176) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1044949475376562256) (lf 7852630117) (lf 7852630117)) (lf 3359055)) (node (node (lf 1279072873654468628) (lf 138546787123228) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 100344827939109294114947140) (lf 116011094589482) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1957999) (lf 107212584484888)) (node (node (lf 1908873) (lf 116560312827956) (lf 1908873) (lf 1908873)) (node (lf 123709085573325) (lf 1071944681640542220) (lf 123709085573325) (lf 123709085573325)) (lf 8523849851) (lf 17047249022))) (node (node (node (lf 9740205138888510980100) (lf 112155286831120) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 94905178124557991190806554) (lf 112162400469056) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369933) (lf 882809991307231294) (lf 8389369933) (lf 8389369933)) (lf 3490079)) (node (node (lf 83418980840616371454885892) (lf 837756396002066460) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8412670170696942895236) (lf 9372081008709192351820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449944167) (lf 3375457)) (node (node (lf 8191075032088930599054) (lf 139646433361948) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 130305886822541) (lf 116012436914256) (lf 130305886822541) (lf 130305886822541)) (lf 62129722695761) (lf 12215148572)) (node (node (lf 1941669) (lf 109963645616186) (lf 1941669) (lf 1941669)) (node (lf 102762089264516544363790356) (lf 7674584203072756809742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1711436586065756268) (lf 102265520652346)))) (node (node (node (node (lf 1204357) (lf 1144052854756982908) (lf 1204357) (lf 1204357)) (node (lf 8929043885775664726162) (lf 123158993305676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728663) (lf 936838887815544852) (lf 1728663) (lf 1728663)) (lf 17114816751)) (node (node (lf 11476885643) (lf 1008889885857382424) (lf 11476885643) (lf 11476885643)) (node (lf 12685107381) (lf 9371864826031473524794) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401457348688) (lf 936852087726800934) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227961)) (node (node (lf 48932092846101) (lf 17046683676) (lf 48932092846101) (lf 48932092846101)) (node (lf 110514274869385) (lf 116009215311886) (lf 110514274869385) (lf 110514274869385)) (lf 15638241481) (lf 3277173)) (node (node (lf 1315106070263537698) (lf 927841589400289310) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 113813078204559) (lf 738678308946083848) (lf 113813078204559) (lf 113813078204559)) (lf 16443662517) (lf 954849988058570782))) (node (node (node (lf 1409392645) (lf 139646432673808) (lf 1409392645) (lf 1409392645)) (node (lf 103366241173668) (lf 139654889193596) (lf 103366241173668) (lf 103366241173668)) (node (lf 761883) (lf 801730904363253796) (lf 761883) (lf 761883)) (lf 3293443)) (node (node (lf 113810124955783) (lf 113259898847256) (lf 113810124955783) (lf 113810124955783)) (node (lf 1144019321196298398) (lf 1008918473160097856) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925351) (lf 129754989428792) (lf 1925351) (lf 1925351)) (lf 3293509)) (node (node (lf 3959660571) (lf 102258876825628) (lf 3959660571) (lf 3959660571)) (node (lf 13893214411) (lf 129756533358700) (lf 13893214411) (lf 13893214411)) (lf 16846250155) (lf 3441023)) (node (node (lf 15503646887) (lf 9371846796239801221150) (lf 15503646887) (lf 15503646887)) (node (lf 62127843434513) (lf 1071960074534895624) (lf 62127843434513) (lf 62127843434513)) (lf 2023655) (lf 13423370312))) (node (node (node (lf 9597689991) (lf 16912449552) (lf 9597689991) (lf 9597689991)) (node (lf 9076653868811560468630) (lf 954862084565925940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 12617777208) (lf 2056395) (lf 2056395)) (lf 3424537)) (node (node (lf 3422724115) (lf 927825091357048856) (lf 3422724115) (lf 3422724115)) (node (lf 97926681115941660810297348) (lf 8265060189303468556360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 1071984267280367720) (lf 7852564517) (lf 7852564517)) (lf 3391829)) (node (node (lf 10551960965571011592206) (lf 1144024264971190300) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 130306155323595) (lf 1044951123436044330) (lf 130306155323595) (lf 130306155323595)) (lf 69826438324303) (lf 89620398735384)) (node (node (lf 1342130965958639626) (lf 139650057355316) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123159329751244) (lf 7674728317161321299980) (lf 123159329751244) (lf 123159329751244)) (lf 17114833147) (lf 1144013269854748707))) (node (node (node (lf 13490004103) (lf 138546787123216) (lf 13490004103) (lf 13490004103)) (node (lf 103916399648939) (lf 138550679928896) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305037) (lf 1098992669026058320) (lf 15101305037) (lf 15101305037)) (lf 3227941)) (node (node (lf 2080579607) (lf 954849988058529820) (lf 2080579607) (lf 2080579607)) (node (lf 13893181639) (lf 1144027563506401358) (lf 13893181639) (lf 13893181639)) (lf 6912794663) (lf 3490145)) (node (node (lf 8191210140077751713934) (lf 102265185058846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8707854109071898132620) (lf 134154580099188) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7852679219) (lf 116559171977244)) (node (node (lf 12684927117) (lf 123157785346106) (lf 12684927117) (lf 12684927117)) (node (lf 120960574963908) (lf 7674701296663068655630) (lf 120960574963908) (lf 120960574963908)) (lf 16980599029) (lf 123156241842240)))) (node (node (node (node (lf 1204359) (lf 100065758871568) (lf 1204359) (lf 1204359)) (node (lf 31339638579237) (lf 116562057658446) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023623) (lf 1098976173398310932) (lf 2023623) (lf 2023623)) (lf 17114718399)) (node (node (lf 15944059559947) (lf 819742003800817688) (lf 15944059559947) (lf 15944059559947)) (node (lf 138551150198964) (lf 1008908578629353530) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101206689) (lf 936852087995236394) (lf 15101206689) (lf 15101206689)) (lf 3244351)) (node (node (lf 10330573028832560988180) (lf 900818886352863260) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 114912455598217) (lf 14966587412) (lf 114912455598217) (lf 114912455598217)) (lf 7315742795) (lf 3187075)) (node (node (lf 1482917) (lf 837756399626174494) (lf 1482917) (lf 1482917)) (node (lf 8191291231262545068174) (lf 1062937482117349384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16980549813) (lf 107212987826206))) (node (node (node (lf 4630683653) (lf 900806791724777488) (lf 4630683653) (lf 4630683653)) (node (lf 134153036538020) (lf 1144014372990861364) (lf 134153036538020) (lf 134153036538020)) (node (lf 104576584825608356753915930) (lf 936838893184614436) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293449)) (node (node (lf 113260302033034) (lf 138548666662936) (lf 113260302033034) (lf 113260302033034)) (node (lf 21475369022) (lf 954876376337989696) (lf 21475369022) (lf 21475369022)) (node (lf 1990891) (lf 936853188714823742) (lf 1990891) (lf 1990891)) (lf 3424585)) (node (node (lf 10671579283) (lf 1135009369000722460) (lf 10671579283) (lf 10671579283)) (node (lf 13893197963) (lf 116009483042852) (lf 13893197963) (lf 13893197963)) (lf 62129722662989) (lf 107212987195422)) (node (node (lf 1368229) (lf 9298113863140357341214) (lf 1368229) (lf 1368229)) (node (lf 62128917192781) (lf 7010402336126691033100) (lf 62128917192781) (lf 62128917192781)) (lf 17114783975) (lf 15033172003))) (node (node (node (lf 10134610055) (lf 102266795671568) (lf 10134610055) (lf 10134610055)) (node (lf 1405158271937314840) (lf 1144013269855240244) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1810525) (lf 134151156957240) (lf 1810525) (lf 1810525)) (lf 3440925)) (node (node (lf 46731190509587) (lf 1143997876692058136) (lf 46731190509587) (lf 46731190509587)) (node (lf 112713432342661) (lf 954873079682203720) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 8781695128555888640080) (lf 15638241477) (lf 15638241477)) (lf 3539285)) (node (node (lf 88521357615255) (lf 1008919572671741980) (lf 88521357615255) (lf 88521357615255)) (node (lf 121510062301381) (lf 116010422566962) (lf 121510062301381) (lf 121510062301381)) (lf 1144045712696983758) (lf 107212585173016)) (node (node (lf 15771984011) (lf 13691699276) (lf 15771984011) (lf 15771984011)) (node (lf 696403) (lf 87970460139534) (lf 696403) (lf 696403)) (lf 17114816755) (lf 107214867447866))) (node (node (node (lf 13490135177) (lf 1135017065582231568) (lf 13490135177) (lf 13490135177)) (node (lf 105015911276699) (lf 1008918478931624012) (lf 105015911276699) (lf 105015911276699)) (node (lf 1135030266232471756) (lf 846774597486788644) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3162407)) (node (node (lf 10268893319) (lf 1144001175226662940) (lf 10268893319) (lf 10268893319)) (node (lf 13893165191) (lf 116009886015530) (lf 13893165191) (lf 13893165191)) (lf 16577847527) (lf 3228003)) (node (node (lf 123156108132504) (lf 113260301500446) (lf 123156108132504) (lf 123156108132504)) (node (lf 61028331806735) (lf 1062965523690389572) (lf 61028331806735) (lf 61028331806735)) (lf 16846315699) (lf 13087146012)) (node (node (lf 11289668610479358230546) (lf 13422362688) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 729159) (lf 90170691190804) (lf 729159) (lf 729159)) (lf 16980549821) (lf 138551552344128))))) (node (node (node (node (node (lf 155653) (lf 1008922877850550356) (lf 155653) (lf 155653)) (node (lf 102816485367955) (lf 917568) (lf 102816485367955) (lf 102816485367955)) (node (lf 778263) (lf 114359947362324) (lf 778263) (lf 778263)) (lf 69826975227967)) (node (node (lf 2885804043) (lf 138546787516432) (lf 2885804043) (lf 2885804043)) (node (lf 138001260109995) (lf 918836583665762362) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 855787294299766820) (lf 1843423) (lf 1843423)) (lf 3244331)) (node (node (lf 12282224791) (lf 13422362652) (lf 12282224791) (lf 12282224791)) (node (lf 57729259970569) (lf 950352989259120652) (lf 57729259970569) (lf 57729259970569)) (lf 1908841) (lf 3285391)) (node (node (lf 352291) (lf 139648580960286) (lf 352291) (lf 352291)) (node (lf 100949364644899552838074382) (lf 720652915320127496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 68727329300565) (lf 139648916504604))) (node (node (node (lf 1597579) (lf 12214042640) (lf 1597579) (lf 1597579)) (node (lf 64324987412501) (lf 138552693194836) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385289) (lf 114361826410516) (lf 5973385289) (lf 5973385289)) (lf 2072801)) (node (node (lf 13758472325) (lf 9371657641756916432920) (lf 13758472325) (lf 13758472325)) (node (lf 69823216705567) (lf 927851479636181056) (lf 69823216705567) (lf 69823216705567)) (node (lf 942183) (lf 1098976173398360114) (lf 942183) (lf 942183)) (lf 3473729)) (node (node (lf 10738671766) (lf 1144013269854748700) (lf 10738671766) (lf 10738671766)) (node (lf 1044945627757707400) (lf 116009886548010) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040960235) (lf 3441021)) (node (node (lf 12148056197) (lf 954849988058808350) (lf 12148056197) (lf 12148056197)) (node (lf 53331750412365) (lf 103363220275208) (lf 53331750412365) (lf 53331750412365)) (lf 139104664330421) (lf 1491107))) (node (node (node (lf 13221601413) (lf 12482723856) (lf 13221601413) (lf 13221601413)) (node (lf 105015642742935) (lf 954862082686713908) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 1098969579281874982) (lf 1810587) (lf 1810587)) (lf 3408145)) (node (node (lf 44531361882121) (lf 1008906382290452504) (lf 44531361882121) (lf 44531361882121)) (node (lf 1614019) (lf 116555749425216) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 936856487249707076) (lf 7315726437) (lf 7315726437)) (lf 3391821)) (node (node (lf 837756402512576650) (lf 116553870213148) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 44535388872717) (lf 116011094556710) (lf 44535388872717) (lf 44535388872717)) (lf 15906676941) (lf 13086752784)) (node (node (lf 1351817) (lf 102266661453876) (lf 1351817) (lf 1351817)) (node (lf 62127843385361) (lf 855771899526365196) (lf 62127843385361) (lf 62127843385361)) (lf 2007273) (lf 16912769148))) (node (node (node (lf 1122313) (lf 139650191573008) (lf 1122313) (lf 1122313)) (node (lf 11585104751532957909018) (lf 1135009372893577274) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820749) (lf 129754989854828) (lf 6241820749) (lf 6241820749)) (lf 3408159)) (node (node (lf 46731190509573) (lf 10603446300) (lf 46731190509573) (lf 46731190509573)) (node (lf 125907840311429) (lf 1008918474234003532) (lf 125907840311429) (lf 125907840311429)) (lf 15369543845) (lf 3490139)) (node (node (lf 87421577519247) (lf 1135023662652096540) (lf 87421577519247) (lf 87421577519247)) (node (lf 130306155323533) (lf 134154579509304) (lf 130306155323533) (lf 130306155323533)) (lf 62129856946281) (lf 1335324)) (node (node (lf 1941675) (lf 16912924796) (lf 1941675) (lf 1941675)) (node (lf 1744981) (lf 1062937482520002574) (lf 1744981) (lf 1744981)) (lf 9372081034555501134010) (lf 123158390030432)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144037463741677664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133603213598867) (lf 116561655005256) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038938879508502) (lf 801730896981164052) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 14093884494345342271550)) (node (node (lf 10403045515) (lf 918817891967795224) (lf 10403045515) (lf 10403045515)) (node (lf 9224227824150619963546) (lf 1135009369000771642) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 7674701308757696561188) (lf 1843297) (lf 1843297)) (lf 3326259)) (node (node (lf 31337759301653) (lf 15033171996) (lf 31337759301653) (lf 31337759301653)) (node (lf 99135754527527676485877768) (lf 950367282910494732) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1621353597059760200) (lf 3482023)) (node (node (lf 1400995) (lf 837769596852715550) (lf 1400995) (lf 1400995)) (node (lf 131405666967751) (lf 7010402333927667777544) (lf 131405666967751) (lf 131405666967751)) (lf 13724904574675183108148) (lf 100066498166814))) (node (node (node (lf 872488965) (lf 113254932381712) (lf 872488965) (lf 872488965)) (node (lf 64324987297813) (lf 139653010145376) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973286937) (lf 1098992666072973332) (lf 5973286937) (lf 5973286937)) (lf 3227907)) (node (node (lf 43432789811215) (lf 10201071640) (lf 43432789811215) (lf 43432789811215)) (node (lf 140200551866527) (lf 1135017065582231616) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990885) (lf 104466221613112) (lf 1990885) (lf 1990885)) (lf 3178821)) (node (node (lf 1269787) (lf 113261912113180) (lf 1269787) (lf 1269787)) (node (lf 5302231115) (lf 14966816928) (lf 5302231115) (lf 5302231115)) (lf 16846282987) (lf 3359103)) (node (node (lf 1324114368157466630) (lf 1144001175226941470) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535523123217) (lf 936852085713534984) (lf 44535523123217) (lf 44535523123217)) (lf 8523800679) (lf 13087752250))) (node (node (node (lf 1006706695) (lf 14227767312) (lf 1006706695) (lf 1006706695)) (node (lf 1107989974220161174) (lf 9371846808334429126708) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728715) (lf 1098971778305130538) (lf 1728715) (lf 1728715)) (lf 3277077)) (node (node (lf 1225023080250834952) (lf 9371783742546483036184) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 46734412161093) (lf 138546787516480) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1062963873886077008) (lf 7315693637) (lf 7315693637)) (lf 3440975)) (node (node (lf 1279072873654468620) (lf 139646432968732) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 100344237589254090412032012) (lf 1004407181917274154) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69826572574827) (lf 878288798956634136)) (node (node (lf 127554490237064) (lf 123157382692916) (lf 127554490237064) (lf 127554490237064)) (node (lf 123709085573321) (lf 936852085981970444) (lf 123709085573321) (lf 123709085573321)) (lf 8389615723) (lf 107214598996020))) (node (node (node (lf 9740205143286557491204) (lf 113254932676624) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 105016045559987) (lf 113261912113216) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241755165) (lf 936853186835775550) (lf 6241755165) (lf 6241755165)) (lf 3522847)) (node (node (lf 83418980840616371656237060) (lf 900806791724777500) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8412670172895966150788) (lf 954876378217087054) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047274535) (lf 3408225)) (node (node (lf 8191210140627843104918) (lf 1144052852273938460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8707854109071898132676) (lf 127557510332520) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1657386792662171728) (lf 13087719452)) (node (node (lf 1548429) (lf 112162668904506) (lf 1548429) (lf 1548429)) (node (lf 102762974726248130400632852) (lf 7674611224670521081870) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1711436586065756252) (lf 1008908582051905594)))) (node (node (node (node (lf 1335429) (lf 1144052856904466556) (lf 1335429) (lf 1335429)) (node (lf 8929061900174174208146) (lf 13691125836) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827015) (lf 1098968476816801812) (lf 1827015) (lf 1827015)) (lf 17114816703)) (node (node (lf 13624500363) (lf 1134990677302804504) (lf 13624500363) (lf 13624500363)) (node (lf 139100906021045) (lf 954865383100809274) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401457315920) (lf 1062952877293404198) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359035)) (node (node (lf 48932092846089) (lf 100067638149148) (lf 48932092846089) (lf 48932092846089)) (node (lf 128107132035271) (lf 122606285078542) (lf 128107132035271) (lf 128107132035271)) (lf 1908965) (lf 3342709)) (node (node (lf 1315106069256880132) (lf 1135007172259708958) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717199) (lf 87970057486344) (lf 131405532717199) (lf 131405532717199)) (lf 139104664576181) (lf 954849988058832926))) (node (node (node (lf 2483134469) (lf 10603446288) (lf 2483134469) (lf 2483134469)) (node (lf 1098981675319574692) (lf 837769598329110580) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1007691) (lf 90170691354660) (lf 1007691) (lf 1007691)) (lf 3326211)) (node (node (lf 86871016292486) (lf 116558433779736) (lf 86871016292486) (lf 86871016292486)) (node (lf 139650796044446) (lf 112157702848576) (lf 139650796044446) (lf 139650796044446)) (node (lf 1990887) (lf 134153036005432) (lf 1990887) (lf 1990887)) (lf 3342661)) (node (node (lf 2080595987) (lf 900822184887795740) (lf 2080595987) (lf 2080595987)) (node (lf 15772262603) (lf 130856044986478) (lf 15772262603) (lf 15772262603)) (lf 15772246187) (lf 3473791)) (node (node (lf 15503515783) (lf 918821192918990878) (lf 15503515783) (lf 15503515783)) (node (lf 53331750395977) (lf 7674701293364533772296) (lf 53331750395977) (lf 53331750395977)) (lf 2023607) (lf 13691805772))) (node (node (node (lf 10134560903) (lf 17046683664) (lf 10134560903) (lf 10134560903)) (node (lf 35737953542169) (lf 9298113875234985246772) (lf 35737953542169) (lf 35737953542169)) (node (lf 1663131) (lf 104464342564920) (lf 1663131) (lf 1663131)) (lf 3522841)) (node (node (lf 12013723795) (lf 954846689523925016) (lf 12013723795) (lf 12013723795)) (node (lf 97926681115943859833552900) (lf 918844282663174216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 1071986466303623276) (lf 6778560549) (lf 6778560549)) (lf 3424597)) (node (node (lf 10551960982613777399830) (lf 1008918473160097820) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912724082829) (lf 1062965521945559082) (lf 114912724082829) (lf 114912724082829)) (lf 69826438291535) (lf 918841536568459288)) (node (node (lf 10994736881380117200906) (lf 12483739706) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123159329751240) (lf 8781587004781436207116) (lf 123159329751240) (lf 123159329751240)) (lf 16980599027) (lf 1144013272338382900))) (node (node (node (lf 10268778629) (lf 139646432968720) (lf 10268778629) (lf 10268778629)) (node (lf 103916399648923) (lf 139650191573056) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832804045) (lf 1071984265401319528) (lf 14832804045) (lf 14832804045)) (lf 3260709)) (node (node (lf 1677910023) (lf 1008893184392282140) (lf 1677910023) (lf 1677910023)) (node (lf 15503794375) (lf 9371954912317672259668) (lf 15503794375) (lf 15503794375)) (lf 16040927463) (lf 3514795)) (node (node (lf 123705863954585) (lf 10603724830) (lf 123705863954585) (lf 123705863954585)) (node (lf 8707854107422429315212) (lf 1062972120357503038) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16846332147) (lf 116561319460892)) (node (node (lf 15906349197) (lf 12483166266) (lf 15906349197) (lf 15906349197)) (node (lf 134155184283858) (lf 8560226076996030562318) (lf 134155184283858) (lf 134155184283858)) (lf 16980598973) (lf 10939662400)))) (node (node (node (node (lf 1335431) (lf 83567178874896) (lf 1335431) (lf 1335431)) (node (lf 31339638579221) (lf 123159127523406) (lf 31339638579221) (lf 31339638579221)) (node (lf 1630359) (lf 12616925204) (lf 1630359) (lf 1630359)) (lf 9408965512754617893054)) (node (node (lf 42333143965709) (lf 6862900447727854010392) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564735) (lf 9298167921729048674362) (lf 1564735) (lf 1564735)) (node (lf 1013431976714698912) (lf 1062952877561839658) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3350935)) (node (node (lf 10330573028832560988168) (lf 918833285130780700) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 128106595131529) (lf 116009885581332) (lf 128106595131529) (lf 128106595131529)) (lf 7315742763) (lf 3219847)) (node (node (lf 1351813) (lf 9371783745845017919518) (lf 1351813) (lf 1351813)) (node (lf 8781650092566125297806) (lf 1071944681372106760) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16443547861) (lf 1134996726899245086))) (node (node (node (lf 4630814725) (lf 86868935032848) (lf 4630814725) (lf 4630814725)) (node (lf 105015642841255) (lf 837768491032854580) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827037) (lf 1071946882005975076) (lf 1827037) (lf 1827037)) (lf 3178765)) (node (node (lf 113260302033030) (lf 139648178307096) (lf 113260302033030) (lf 113260302033030)) (node (lf 21475369016) (lf 1008919572671742016) (lf 21475369016) (lf 21475369016)) (node (lf 1925315) (lf 1044939579771912254) (lf 1925315) (lf 1925315)) (lf 3457353)) (node (node (lf 10671579275) (lf 1144016568389681180) (lf 10671579275) (lf 10671579275)) (node (lf 8634004080183119200394) (lf 116011094540324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727060930637) (lf 13087719459)) (node (node (lf 11208532105) (lf 9371900839435329765406) (lf 11208532105) (lf 11208532105)) (node (lf 53331750395921) (lf 7674485122781442850828) (lf 53331750395921) (lf 53331750395921)) (lf 17114783927) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 12214337552) (lf 11208351879) (lf 11208351879)) (node (lf 1531963) (lf 9372080995515052818484) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 104466222415934) (lf 6510321749) (lf 6510321749)) (lf 3473693)) (node (node (lf 15944596496389) (lf 954846691403137048) (lf 15944596496389) (lf 15944596496389)) (node (lf 125908377215173) (lf 1008916275210747976) (lf 125908377215173) (lf 125908377215173)) (lf 16443613413) (lf 3473751)) (node (node (lf 88521357615247) (lf 1135020364117164060) (lf 88521357615247) (lf 88521357615247)) (node (lf 130306155323589) (lf 116011094655026) (lf 130306155323589) (lf 130306155323589)) (lf 139654017663206) (lf 1135014318682636312)) (node (node (lf 1053944578863022218) (lf 13825917006) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1745107) (lf 103364831592462) (lf 1745107) (lf 1745107)) (lf 17114816747) (lf 12215148608))) (node (node (node (lf 900803497552822404) (lf 927853678659469328) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 138001528610995) (lf 1144026467752984652) (lf 138001528610995) (lf 138001528610995)) (node (lf 794719) (lf 9002812838871671652388) (lf 794719) (lf 794719)) (lf 3211559)) (node (node (lf 12282175639) (lf 12080021532) (lf 12282175639) (lf 12282175639)) (node (lf 8486430125394151096454) (lf 116009215262728) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911047) (lf 3309923)) (node (node (lf 15033704606) (lf 116558836432926) (lf 15033704606) (lf 15033704606)) (node (lf 100949364644900102929465414) (lf 1062963868517163088) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9224480056519836713138) (lf 138546786885660)) (node (node (lf 11289920812058490978322) (lf 13690830912) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974937) (lf 97867272699924) (lf 974937) (lf 974937)) (lf 16980353213) (lf 139651063988288))))) (node (node (node (node (node (lf 90119) (lf 116561319690324) (lf 90119) (lf 90119)) (node (lf 133603213615283) (lf 16912449600) (lf 133603213615283) (lf 133603213615283)) (node (lf 974919) (lf 129753110380564) (lf 974919) (lf 974919)) (lf 14093884496544902529118)) (node (node (lf 9597722763) (lf 711652306021744664) (lf 9597722763) (lf 9597722763)) (node (lf 7010609527555859234970) (lf 927843783054721082) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 936852087592583204) (lf 1827023) (lf 1827023)) (lf 3309867)) (node (node (lf 12282159239) (lf 13690830876) (lf 12282159239) (lf 12282159239)) (node (lf 57729796874249) (lf 116011094343692) (lf 57729796874249) (lf 57729796874249)) (lf 62129454227529) (lf 3375473)) (node (node (lf 417827) (lf 819754098831556638) (lf 417827) (lf 417827)) (node (lf 114912858300615) (lf 7010393326728413020168) (lf 114912858300615) (lf 114912858300615)) (lf 68727329300533) (lf 139651063988252))) (node (node (node (lf 1597587) (lf 102258473926672) (lf 1597587) (lf 1597587)) (node (lf 31339638464533) (lf 139652204838996) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385241) (lf 129754989428756) (lf 5973385241) (lf 5973385241)) (lf 17047716064)) (node (node (lf 112159649513604) (lf 98966247473176) (lf 112159649513604) (lf 112159649513604)) (node (lf 1432213954964701214) (lf 954873077803057216) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 106994141370981130044981282) (lf 855787295239290930) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506497)) (node (node (lf 10268885128) (lf 102266795671580) (lf 10268885128) (lf 10268885128)) (node (lf 1044949476249747592) (lf 116010423418930) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16846266603) (lf 3473789)) (node (node (lf 1368103) (lf 1008893184392560670) (lf 1368103) (lf 1368103)) (node (lf 62127843434573) (lf 855758700152291336) (lf 62127843434573) (lf 62127843434573)) (lf 9298262528114529304756) (lf 1491011))) (node (node (node (lf 13221798021) (lf 524304) (lf 13221798021) (lf 13221798021)) (node (lf 135802505322663) (lf 1008905279020466228) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 93469226237994) (lf 1827019) (lf 1827019)) (lf 3457297)) (node (node (lf 10035389073414974177288) (lf 1135007171857055768) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1630403) (lf 1135023662652096576) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1044942878306795588) (lf 7047258181) (lf 7047258181)) (lf 3457357)) (node (node (lf 1279038238836817932) (lf 123151745286172) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 59928820162573) (lf 950357389318963242) (lf 59928820162573) (lf 59928820162573)) (lf 16980484301) (lf 139651063988240)) (node (node (lf 1908901) (lf 12080119860) (lf 1908901) (lf 1908901)) (node (lf 62128917192721) (lf 882793497290637324) (lf 62128917192721) (lf 62128917192721)) (lf 16510779624) (lf 16913031292))) (node (node (node (lf 40133852274697) (lf 102258876825616) (lf 40133852274697) (lf 40133852274697)) (node (lf 11585104751532957843482) (lf 1144016572148334650) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389369941) (lf 130854501482606) (lf 8389369941) (lf 8389369941)) (lf 3440927)) (node (node (lf 46732801187861) (lf 810734797835190300) (lf 46732801187861) (lf 46732801187861)) (node (lf 7822338331541218279556) (lf 1135019264605814860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9003074085041038983332) (lf 3539291)) (node (node (lf 105014032031887) (lf 1144030862041055260) (lf 105014032031887) (lf 105014032031887)) (node (lf 130306960629957) (lf 122608298721342) (lf 130306960629957) (lf 130306960629957)) (lf 62129856946257) (lf 548892)) (node (node (lf 1548453) (lf 17047142526) (lf 1548453) (lf 1548453)) (node (lf 64327135043605) (lf 1071944681774759950) (lf 64327135043605) (lf 64327135043605)) (lf 2072701) (lf 138551552819324)))) (node (node (node (node (lf 1106053) (lf 138551552344176) (lf 1106053) (lf 1106053)) (node (lf 6863008549520194945170) (lf 139651399532616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728711) (lf 90163711868948) (lf 1728711) (lf 1728711)) (lf 115457101795695841518534718)) (node (node (lf 11476787339) (lf 927825091356753944) (lf 11476787339) (lf 11476787339)) (node (lf 9224218816401005428890) (lf 1144016568389730362) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12986944728738600517712) (lf 8781587017975575740452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178809)) (node (node (lf 31337759301641) (lf 917532) (lf 31337759301641) (lf 31337759301641)) (node (lf 99135754527527676485861384) (lf 950373879980359692) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15638257865) (lf 3506545)) (node (node (lf 1466531) (lf 100066161852446) (lf 1466531) (lf 1466531)) (node (lf 114912858267791) (lf 87970057191432) (lf 114912858267791) (lf 114912858267791)) (lf 16980549875) (lf 107214598815774))) (node (node (node (lf 1409359877) (lf 123151744991248) (lf 1409359877) (lf 1409359877)) (node (lf 134702859460787) (lf 16912449648) (lf 134702859460787) (lf 134702859460787)) (node (lf 761931) (lf 747687708834709540) (lf 761931) (lf 761931)) (lf 3252619)) (node (node (lf 9961593089371192508422) (lf 109961363914776) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 140200551833759) (lf 1144024264971190336) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876163) (lf 114361826410552) (lf 1876163) (lf 1876163)) (lf 3227973)) (node (node (lf 2080612379) (lf 123157516910620) (lf 2080612379) (lf 2080612379)) (node (lf 7181295691) (lf 122608298491966) (lf 7181295691) (lf 7181295691)) (lf 16040943819) (lf 3383707)) (node (node (lf 1324114368157466630) (lf 900806794409476126) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 62128917192783) (lf 1044938476770623496) (lf 62128917192783) (lf 62128917192783)) (lf 2023667) (lf 1335360))) (node (node (node (lf 2617319431) (lf 15033171984) (lf 2617319431) (lf 2617319431)) (node (lf 1107986125593821334) (lf 9371864822732938641460) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056403) (lf 97867272749106) (lf 2056403) (lf 2056403)) (lf 3375385)) (node (node (lf 1204243) (lf 900803493190172696) (lf 1204243) (lf 1204243)) (node (lf 55530505183301) (lf 139646433361984) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693605) (lf 1071971073140834384) (lf 7315693605) (lf 7315693605)) (lf 3457359)) (node (node (lf 1279072873654419468) (lf 1008916274136809500) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 100344827939109294114947084) (lf 950367284923760682) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826572574823) (lf 13087473688)) (node (node (lf 1400875) (lf 12080513076) (lf 1400875) (lf 1400875)) (node (lf 123709085556937) (lf 1062952875548573708) (lf 123709085556937) (lf 123709085556937)) (lf 8389615675) (lf 1008913530995081268))) (node (node (node (lf 10268778631) (lf 123151745286160) (lf 10268778631) (lf 10268778631)) (node (lf 105016045559963) (lf 116560447045696) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389369885) (lf 1062953976402378814) (lf 8389369885) (lf 8389369885)) (lf 3178789)) (node (node (lf 1237015) (lf 918821190502694940) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 1008919573745631310) (lf 1630279) (lf 1630279)) (lf 7449927719) (lf 3440993)) (node (node (lf 8191210140627843104910) (lf 98966650126366) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8117504253868195217548) (lf 129756533588076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1657386792662138960) (lf 112155286593564)) (node (node (lf 1941693) (lf 113262180548666) (lf 1941693) (lf 1941693)) (node (lf 134705007206597) (lf 936852086116188174) (lf 134705007206597) (lf 134705007206597)) (lf 1711436586065690716) (lf 109962102112320)))) (node (node (node (node (lf 1597573) (lf 83564762955792) (lf 1597573) (lf 1597573)) (node (lf 8929061901273685835922) (lf 138552156323916) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023647) (lf 97860293378068) (lf 2023647) (lf 2023647)) (lf 17114783983)) (node (node (lf 7453250302387237781643) (lf 1143997876691763224) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16980091067) (lf 9298113878533520130106) (lf 16980091067) (lf 16980091067)) (node (lf 15101305041) (lf 7674701309857208188966) (lf 15101305041) (lf 15101305041)) (lf 3391803)) (node (node (lf 10330428896601853558792) (lf 837768490630152220) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 128106595147913) (lf 950352989393338382) (lf 128106595147913) (lf 128106595147913)) (lf 1908937) (lf 3252619)) (node (node (lf 10773348927598900822020) (lf 1144014371514466334) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 131405532684431) (lf 103364831543304) (lf 131405532684431) (lf 131405532684431)) (lf 16980549861) (lf 954870333990141982))) (node (node (node (lf 4630618117) (lf 810734797835190288) (lf 4630618117) (lf 4630618117)) (node (lf 134153036538034) (lf 918834391621926964) (lf 134153036538034) (lf 134153036538034)) (node (lf 614427) (lf 103365100175396) (lf 614427) (lf 614427)) (lf 3350935)) (node (node (lf 927828394254614662) (lf 123155503644696) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 139650796011678) (lf 1135019264605519936) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892547) (lf 936853181466918968) (lf 1892547) (lf 1892547)) (lf 3375433)) (node (node (lf 2080595979) (lf 918836583665713180) (lf 2080595979) (lf 2080595979)) (node (lf 13758980235) (lf 950352990869733412) (lf 13758980235) (lf 13758980235)) (lf 9224444023324234301610) (lf 3506559)) (node (node (lf 127005875298439) (lf 9371864810638310735902) (lf 127005875298439) (lf 127005875298439)) (node (lf 62127843418185) (lf 8707800026287440527368) (lf 62127843418185) (lf 62127843418185)) (lf 17114783987) (lf 13826023502))) (node (node (node (lf 11208302727) (lf 100067638149136) (lf 11208302727) (lf 11208302727)) (node (lf 1405158271937314840) (lf 9371900851529957670964) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056347) (lf 114359947362360) (lf 2056347) (lf 2056347)) (lf 3375389)) (node (node (lf 12013756563) (lf 83570400428056) (lf 12013756563) (lf 12013756563)) (node (lf 117111747322053) (lf 9371864833728054919240) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 8560226103384309628990) (lf 15906709733) (lf 15906709733)) (lf 3473749)) (node (node (lf 10551960982613777399822) (lf 1135019264605519900) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130305886871749) (lf 1071972721200316458) (lf 130305886871749) (lf 130305886871749)) (lf 140203773485263) (lf 954870333587488792)) (node (node (lf 12550758539) (lf 1491008) (lf 12550758539) (lf 12550758539)) (node (lf 123159329734856) (lf 87970459844622) (lf 123159329734856) (lf 123159329734856)) (lf 16980599019) (lf 1144013269854871604))) (node (node (node (lf 110511187370117) (lf 918844280247222288) (lf 110511187370117) (lf 110511187370117)) (node (lf 138001394393267) (lf 1135017069474971720) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353237) (lf 1099008062188847212) (lf 16980353237) (lf 16980353237)) (lf 3309861)) (node (node (lf 10268893331) (lf 86868935032860) (lf 10268893331) (lf 10268893331)) (node (lf 13490512007) (lf 1144030862041284692) (lf 13490512007) (lf 13490512007)) (lf 16577798375) (lf 3539297)) (node (node (lf 10805821592) (lf 109961766567966) (lf 10805821592) (lf 10805821592)) (node (lf 8707854109071898083468) (lf 1071979319612260414) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443662515) (lf 123156241842204)) (node (node (lf 1062952877562298508) (lf 138550948364346) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 134154714497220) (lf 8707800029585975410702) (lf 134154714497220) (lf 134154714497220)) (lf 16980549869) (lf 13087146048)))) (node (node (node (node (lf 1597575) (lf 86863432089616) (lf 1597575) (lf 1597575)) (node (lf 64325255864371) (lf 138552290541646) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023575) (lf 114354578456596) (lf 2023575) (lf 2023575)) (lf 2089213)) (node (node (lf 9887797105876965343236) (lf 711652308303462424) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35738356244511) (lf 9371954898024021098554) (lf 35738356244511) (lf 35738356244511)) (node (lf 843877) (lf 7674701312056231444522) (lf 843877) (lf 843877)) (lf 3375425)) (node (node (lf 10330573028832560971784) (lf 927840484519739420) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 128107132035209) (lf 14161510420) (lf 128107132035209) (lf 128107132035209)) (lf 7449960523) (lf 3375485)) (node (node (lf 1876133) (lf 900806791725056030) (lf 1876133) (lf 1876133)) (node (lf 8781650092566125265038) (lf 1098966279136378888) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443547829) (lf 1135014319085289502))) (node (node (node (lf 9463472261) (lf 1134993975837704208) (lf 9463472261) (lf 9463472261)) (node (lf 105015642841239) (lf 9297996781644673400884) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810643) (lf 1098968479770247204) (lf 1810643) (lf 1810643)) (lf 3244301)) (node (node (lf 9346855575561) (lf 810731500105793560) (lf 9346855575561) (lf 9346855575561)) (node (lf 1597507) (lf 113257214492736) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 1062953978281427006) (lf 1925283) (lf 1925283)) (lf 3244363)) (node (node (lf 12550660251) (lf 109955995140124) (lf 12550660251) (lf 12550660251)) (node (lf 1679437) (lf 1004407181514620964) (lf 1679437) (lf 1679437)) (lf 13429734148749317144652) (lf 107212584452112)) (node (node (lf 1368201) (lf 9371954882630858309662) (lf 1368201) (lf 1368201)) (node (lf 62127843418129) (lf 8781289767206029213708) (lf 62127843418129) (lf 62127843418129)) (lf 16577781943) (lf 15033172035))) (node (node (node (lf 13355835527) (lf 112162400469008) (lf 13355835527) (lf 13355835527)) (node (lf 34638576115755) (lf 102266795720762) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 107764757299268) (lf 6510321741) (lf 6510321741)) (lf 3490077)) (node (node (lf 29139004497941) (lf 9298113859841822457880) (lf 29139004497941) (lf 29139004497941)) (node (lf 117111478853765) (lf 1144024264971518024) (lf 117111478853765) (lf 117111478853765)) (lf 15906676933) (lf 3490135)) (node (node (lf 105014166282395) (lf 1144027563506122780) (lf 105014166282395) (lf 105014166282395)) (node (lf 114912724033677) (lf 1062965522482430002) (lf 114912724033677) (lf 114912724033677)) (lf 131407344877774) (lf 1144021517937393688)) (node (node (lf 1400997) (lf 14228570196) (lf 1400997) (lf 1400997)) (node (lf 1728707) (lf 855771899660582926) (lf 1728707) (lf 1728707)) (lf 17114816699) (lf 109964250497096))) (node (node (node (lf 1138699) (lf 112157702848528) (lf 1138699) (lf 1138699)) (node (lf 105015911211163) (lf 1008922876978135124) (lf 105015911211163) (lf 105015911211163)) (node (lf 778319) (lf 103365099323428) (lf 778319) (lf 778319)) (lf 3227943)) (node (node (lf 10671546515) (lf 1490972) (lf 10671546515) (lf 10671546515)) (node (lf 1646665) (lf 950352988990685192) (lf 1646665) (lf 1646665)) (lf 16040911015) (lf 3342697)) (node (node (lf 15033704600) (lf 123155906297886) (lf 15033704600) (lf 15033704600)) (node (lf 100948774286038799349235726) (lf 1062965524495695952) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2007157) (lf 138549404860444)) (node (node (lf 102816619602099) (lf 13825065024) (lf 102816619602099) (lf 102816619602099)) (node (lf 729111) (lf 10737877012) (lf 729111) (lf 729111)) (lf 139104664527037) (lf 1144024267454660680))))))
set_option maxRecDepth 524288 in
private def p22628 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xffc08b4e29887210c40a54e278236389632986a287eb0f741fa43f187ba0fc2064c09d075203226adc3dd1ab51c2e386870a9c4707fc6bc4e2183fe166c11b43f58b320fd270fc3dd07e91bce37986f50d4e0af270ec0e1029535f62418d7c9c3736943504e1988de037c6fc8e179ba6046a70ac2a519db12046764dab890236aa709c48b020a04fc0b94e11826637e2707c41d08360932706c33308b1092e22a83748493092420f824a9c17197c37a872899db33b40aa4daf891636ba704c391017535ee6bd82ba8d2f1c8c34b4e0787b60b341f445bb8b6e16ec26146a98d561aa2702c7350d9f1c343674e0380ce0472700c3dd0b4a0fd26ffc48b055a339a6fec22b023137ee1f08458811302240144df981be052a6fbc4090231363603381189ae304bc2e582a5029635c46c643f588ee0fd26d6c4631b5937360fc824c8cc71a7c353872f0dea198c3798dcd02a935961ee8d649beb36b407986f702aa19b6355866c9be7118c2158dad1be3046c6f7c6ef0ca71c643294ded8b6616bc2614d7d9afa0552390c7230e4217ba6f5c69f0d4e1cbc37a86630de6055421984909af735ec3964de98722157a6f3c5dd0bb6130a6ddc3e10bb615f21fbc3dd07ed19ae3358dbb0575379624485df055a18726f1c3dd08ea0fd26f0c3dd07e90fc616b83f09bbf1a7c15d4ddd86560dd26edc3dd07e1376637a86f29baf04cc0a54dd58296374e32c86509aeb04bc0798d7502a937460798da29b9f152c2b74dcd87fe12426e5c067061137262c9859f0985371e0708d8b87b6362a6e2c1ff050d370e2e785ec9b8307fc1454dbf890236fa6c6c4811b1936fe24886eb0e5e3636331872d1b1936a62408da89b1f11bc6c74d93884e0f6c6c94dbd8de636ee37a86a69b731cbc3964db7817e05226dac5b5020a36ce0ff824c9b33039c6cc4db18dd633826d7c2a9020a339a6c7c2a31b1d36b621584909b571824396872f0d3e0ae26d4c4611aee365439083fd0e461bb42484da785e60c9a6d2c7230e41368e241829f027205526d0c7250daa0fb26cfc6ed19c1367636c86f50e5217b25e4c09d0a7a2f22369c30f0da61c8c35c4d9b8bda33ec67046d58e321b526ccc4691b2f0f6c21183ed1a0a33826cac4810b9635dc30487210e461cc26c9c3ed0236364636987230ca1363e24085cb1aee1c8439186650e6236360aa840b0c11362e1f686d50e32196c0a54cfb99f61c826c4c0fd0249361e1ee859d0a5e130a6c2c57f0bd9163e2c785970985360e37a866a9b0333f40a546598e4619626bfc3c700ca032a6bec2b90cc635ee397869e9af303f42de824c9aef172c2f64d75829635ce3318d718e5e195a6afc0f919cd346e2428d1a9abb04f40b64195807a06526adc47505ae0fca38ac5b30e292e8e25d84bf01ae08520ccc6550cdd00160c081fb000a06625d0c4ef1ab92e2607c81268d0716c42e3467b8a4235a2315cd5f0c562e8a0d6c051030219ec0d6849f0946064c6ad8d688cf7060433d867d0e361c743378683032612846b4462b975a348c5d0818103de07b45db862b171135be04883931adb02d46b5c05b084135a604281d29acf058c1584d6588e20fd26b1c5b51ac3145c2e34d5f83c22eb26aec1810355356e340866e8d671ba43594d4d9a7e19ba315c51d010618ac6a64d5989da14326abc36908b1355617b80289aa7020c05042d385820f9c1694d51831e12cc25d81b90036085a6a7c18f003200840dc84b5042d35363378d23174200d46a68d2317422ea41138b909a9b348c5d08191830206426a5c0351a93132466e47158a02108231bc6370e29351e0a181410051351625d855c8c5318a40064d4389ea34e21b5c53308b10bb6162836b05d91a2616084d107ce0b521b3c36706ae116232ac71b0d1118e608e86390ca9350622983729a3f129c380871b0df11c4e16282ec8d63018421046318d6218c4389858c8c5718ac68f4d3f8e3619ea69ec7010a7d19fe2fb85488c5f18bc33f4d3b858e017c1cb84fd05f934e630d855c9a6f1524293852908b134d6292855c9a67130c01481b7098600a42df8d31820e0942697c02103ae0852696c67d0e3a1a0a695c0d303f534a6340863c9a4f0b1402384e505d13496162804709ca0baa340c71b0d010dde2da85c686e30ddc22083709a47079c5d64d218c7e1abe38b86ae9a3f1a040e94d1d8aee0852339c7170ce51bee31786fb094d346e238849c9a33061402881ac817b1cbc33140bb8176006405e4d17812a1162295c08f0a56077235ec70d0d7934562428d1387ba1082688c48507960ccc1cd4b0b8a62157a584cb0916161082687c52f0ab534361478d0b8bc617842614d0999d605cc683c13d005114be297852d08b134163768d038e461b4a04bc13d012d340623483eb029233fe36a87190cb533f632c8cfb8e461bb267cc32d069933de0c4818b0399184624484210c22116267ac2a913c1101620584050c1133ce24382f306660f241cd4cf1890a0f34179839e99df177c2bd82148ac714c40ee45618ac612cc2b04ced8c121cde33586f50e6d0a260998264850f0a2422b828699d703fc09d817299d30efc04e80c899cf04fc0b64ce585820f041dd82d099c715a42b38cd099c311f4211845d0921337e22f83bd0699022e23e83c708561252044c0890116116266ec1810329) (ReplayFast.packedGroup 6 0x36046d64f159cbe3c4e67e8dac9e230b2422c4f0f8dee19240654f0d88ba123a08fc13f023d3c2e09c82a50ba236fa784c52509853c1e0ff8f058bbe0a2a760c0ad1d820e02781c437069d3c0605681528d6b1ad433c4eff8ab2155c2614ebf8aa2172c6dc8ebf0c1602a414e81709dfb0bf42104efb8b9e1a7277cc53905960dd2763c657017a1b2c763815297a70b345e94ef7866e0dd277acee719fa1242779cdd909213bc62ef861c9ddf0bcc1cc4eed80de03ec0914eeb8dda3a1e32c8da51d0d3ba621a834e9dcf04bc0a54ee58e5237642494ee380de03ec09345af8b5e15f2770c41f02493b7e22a83729dbb13841754edb815a055a747c45d08460ed41668e8e9d233a441f64ed985d6137c1b94ed780ba06e276aceaf0c013b4e2ec82950c0134f62538d3c8a37146c34e4ed1841615f231ac41d024d003631a800c9d9f14542614ecd89ca1c4a765c6cf0de13b2607c81289d8f10241bf4ec58b5e0842761c55107060e042048ec1886e054a75fcdb90d96172c2a88607080e0e0a75ec2af02d93aee22986008da70b3423286d307d53ae602282e89d6f0df470286068ccf03cc05681190ca6199a6c8cd9107d937de35d830c861f0c3c18683e71bed3ad623380e30b120fb2759c1050b7a0abc1264eb188120472757c45306e93ab6020807c85bb167416e8dda9d5716f4157861c9d5302a40b94ea7869e1b1c32e4ea58a2e37ca751c05300f93a8672784589d3f172c3034e9d808200fc1b842038b72080c2be4e9b886a181a74cc4390c111cbe14284588d9b04fc0b946678cce1b343974e978afe37821cac52f072a0cf274ac04105cd3a4e19a84589a13041c6844d059a0a0fa2748cd030dda1242747c3eb1a063a36376848e9d1703fc0144e898b961822743ce290bd93a1629e856c9d071c942f64e818a0a171a73fc4e105d139be19983989c8710dc1bf4df981fe0362370c6330dc137ce26d82e89bd711bc6e14d919b220462698c1b11a61371e05e86eb0929366e196837c9b2f19643744d8783fe09221a9c35308b135d628b83289ae30bcc1904d6980820fca697c1071a57016421042e185c2376a684c101005134062c88d868e5f11fc737472384aa390a38ec4611b351c6e2378d708e2f11f46f9470d88fa37aa382c4831ae91bfe2348dc68cc711f433146fd8916342237cc3db1a011bd622e8d968dd311bc6fc419589aa0652373c46f1aed060e0c18d688dcb008c69746df830e34aa0abc48302ad06a60c181a8892b11f424a41fd830e07f20fdc18703f506ae0c181aa83a706140e941d1830a07420eac18503a90b4616082d085ab0b0416a41938302064a1bfc47f06fd0fb61ed83ec87d30f6c1f4449388fa124a304c4810c11054e241815282b3120c0ac460b8902182a303c4810c0d183e240860e870b11fc1c2438388fe0e0a1bec47f06f90e0623f8380832f06040cb46dd8dea1b7a35fc6f50d7d197e37a865e8c5b1c5c316464b8e2e192a349c7170d2519c638e86708d8f1c3436346478e1a191a360c7230d811b1639186c48d3b1cbc36e46958e5e1a5231ac69d0c691b8e34e86fe8d6b1a7435a46418dd2190231dc6e90c751936382864c894f1c6c25346298e3618a2253c6f9094d1b8637e84a688771b9c21d46df8dca10ea36ec6e108751b06371843a881b1b7420646bf8dbe1032198c6bf066118d63608330801b18d4006462d8c5a003270ac5d10272385273ec4ed035f060c0d741558906055273dc42b091f11f424743f188ea0fc2306c4810c1935762458d5c8d1300ec344467b830a19ea295c18d0a5534760c78d1c9cf313fc5854cef831e33ba2b1c18d0ac50bae16282ea8afb0f842be40d987c603620dcc18b03711276242849c87e70f741f9433d85920cf2173c2c505cd0ba616282e88737121c1cd42fd858e0bf20eec18d03b90e76243839c8733121c1cc439f890e0e7a1d0c48707411876244861c842b063c10a4217831e085a109c18f0425083e0c7820e8423063c1084e7781fa04a20b8c48b02e105ae245816a99cf122c673416d891605b20b7c48b02dd384e1548e129b7716dc6dd4ceb891633aa73ac0f7024539ce16d836e82e7122c0b94e7185ea1082737c153086e0dfa736c33306e518e631c86f69cd7121c17984209cd314141874e67845608b463f4e658d2e1992731c099059614e41b84da18b123682730c48508e60f3c24e4e5f88de375a6c5c5891b15397639486c98dea1b226d0c3db08de368272dc6d90e51396607e81269b4317b40738da09b5b11f46d64d8b88de362a248c47d092137566ea81169caf0ccc23983cb06d939560ba8dae9abf12140ba8d5e9ca7120c07981549ca311a40708dd69c9f175c2ea84c28e33111422b86008d771c6435d4def9bde045a355c6f71bae198635586608e5b1cbc240872d0c111a2e38b868a9c9b196c32981169c97118c2e88133054a36fe6df8e4987fe0ff46764e4787c610821f5c3db07d5391604e814c9c87037c720ce27057938fe32c86a09c7b1c1c2b74e3b85e20c3271cc6cb0c8538de0ff82369c430a547104d8b81ce362a71ac0e7029518ce00686e90c65388e1558e229c67118c0978df5890637d2718c0f3023538be15182b89c5b0cdc22c4e2b8cb2191236cc6f50db1192635586488d971cbc365411f8bb20a546e04117823e)) (q (ReplayFast.packedGroup 6 0x14c05a426b84a209242dc8214830f011c7664185830a061c1355005833608ea801c087016940066b28e7f04c53ffe04a81dc9a67063c1048d329be70c646f94c0787161162294c4df0a5215225cdcc59180e04445cd41018492094408082149ffb173c2e58aa0847f090411f84209ff712b425d85489df7120c77d4ff983ae0a327fbca2d054a27ca7fac2fb074129de24382f31a25298653b806710c5216e530806710b53fce67d8dc29a0b0ed41668d05091d3e961ce83a105e60f5a091cd690245299e14f8a668ed73e943b5899c9e7f11ac79f8ff19c360aea7f7c00f002202d27f6c3cd1b4d32ee62e849b19753f867f08c529fd70a8c6be84391b553ba677485ee9fd33f8c6324ee988623ba27f3c5bf05f234527f2c53d0bd53f8e24d8ccc9fc3126c6574fdf858e0f7c2104997840a036607b80d88eeb063c0c5824e8ee710441f08215049d1dae14f89968a771dcc3ba8028876f1db43b58028859f0edc29d82cf06953bee09c8efa9fbb08ec1198577042d1e363c6878f00511e763ce879f00513f6e1e6849c9fa30a844984f3388ca3cca4cbc2a1132d364e2c48d929f9f11ac79f4e4588da3912369c4250da51c762c4871c991708ac6454f0785563c1a198c2c30661363e0978d8e9d7b12247e740978676025a75ac1051d79047e154811e8af7109c75a4195830206522bcc579097612d42af857b0c3936ee1038dba9ebb15447ae860a9f8f039c7e84d838b960a8c6df469984ca1a6434b8d830e623f1a7ecc66b02ad0e5622c809107293f5e6c584391b413f5609f848b0bb211e422c4fd3827e05aa7e8c45d08463bd27e7c3df058e16c42104d9d8b1236727e6c4711bb530862f28458982b3034610821b18293f2e2ae83a09f931f0c2a887ca9f8f04e47e2c2a51f8718247e0c40b02a909fe13f84589f7b16f47de4edb854a3b6a63ec45d18fa3c327dfc3df058e16d47dec0fd08413eee07c81249f7304141284ecf8526066c11a4e85877e3a12131c47107e50986131843904c11bfe2888ece8be3109c37f45eb8bd610c42f842ed808a137c1764fb78f8a1f1c2614fb5831e06341474fb38a6e130a325c64b0d092d9e7d18b669f6304e47294faf83fe0ada7d5c6770c7601a25bac63b0ced2d9e5968b6716ea0a545a64b759f562cba5b3c48909162d3414a82b4969b12242428626967f14740e94b09891612245b38293056a086420a841708323ebc7d581e103ce07b40f78b4d167e2c245ba80830a3a00d40e986850ce6133c0cb4faf891212142458903140628244ba8e4b13d106660fd8199032d3e262a88a1e9b8315444844b679f1237045b34fad92ea27fc05688469b833e24244848b1f2237047c989e69f5712242458fab13f20a8c4b94fab8912122c14f82a11309370622584491b813e267c4848b09120ad415b81ff03be08ca7d4c0bf009a01a26a6cd4d1f293e9e2148aa69f4b0a8c150898c9f471214245817c836f06dc1274fa193d225d41528a089f3f0ad41264f9d8cc60aea7cdc04f1f1d3e666a681929f2f166c3134f9580a23e3a7c4c48909163e2415b4f9392e20a8c4eb4f9189123e444fc8f931f220a8c4f44f939f22122c4b94f918912122c7c88f93054225d27c9c4891f22122c4c24f91854a0a7c5044f8f89de06ba7c4cf8905693e362a184c29f17023c2b14f89889611247c44f6f8b423dba786c4231e193e260ff828e9f0f014c05b4f85890e12242b04f83806a0642645c22719153e060188cdc9eff018402e839a9bd3149427f8de89efb00d466e4f7b8aee084a7bcc5250a913dde23b85991bb5025e05880969d4311e47504f75863a136c02082ea9edf378c7b783f69ee710a424a4f0785263c1a7b8c5150b8d3dbe2da80fd1edb171c0938ed78082136c18e82e89d1b11dc23c87129c2f214404e8a149c23057404680b4994b007400f85ba98fb33f40a64c798cb23a3260dcf131c21305e2158e16981b305c60d8c7d0456303260dc229044e306a60bcca5182e08b463c414f89fe3b5a0a3c1470866053a7b5c381085e123a7b2c41d01fe040c7b2839a9ed3117c2474f6781663d9605880289ec7011404380a69ec312dc25e855e9ebf12ac2af4f5d886a0df27adcceb1eb605cc37e845505f60e6a7adc41d02060e6c19d80289eb301141f94d079e9205c40b781031a0d3d5e04380b89e370efc78d4f55885612427a9c50b1ea31b8c33c4f4f827e05ba7a6c4c919ba35340d74f4b815205c2732ce6504c93d2609d80ff02d93d1e2c486f49d23117474846b58d6a0b426fcc13b1bf13d163768dac9c2f037c2318e171c213d0e1c883d29e830cb41c04d9381c6364a745c1031d153cfe29e8f3d8b9e17ba36ec6dd0e51364e2338d928ccf0bc43334d9d9b3a0fb279dc5dd0c393ce6339863e9e6f25c479ac2a513a9199e033866689f310c424844f789f213dc21046d3876e1b4a799c2cd07d5396e72d8d7683a302140e84f3183b2130a797c13308de0532796c3c709253b9e2318ee69e5701ec73b4f2981be1c5a793c72d0dd5367e32c8d9e9d973b2c1c14f259b4a1992791c7290cbe1ba2790c20b03fe169a6dbc01100f93646079812f084e03842348d9107da1b4436d80bd0cc236dc0a94f1f8d3a195a78ec08f00511bee37d83309e3714f41a74f1987220f5278bc5cb1b4136060708469025e) (q (ReplayFast.packedGroup 6 0xecc7b5468b88f2151c76945af8986342c2c982070b5d06660b180ba800b001434281d50006002c0cc40058ce61a2c0024f0381f205d47e946c988de027484287290cbe1b24781814c9b3715441d985cb1d0a1c1c203c6cb1b72366c20386069e2b16d41264ef381fa093267dc5a70b8d1a6667d8f688d1b174409c82a50d3118de06f8f148513173c144458d9de60aea11cc57f0dcd08966f581f90afe08e2068c5cf053e04e46c7871b08de1a647e280d1044a43342b9871f0d1a421431b84cb0b19438674984c2a1bf0f2c8374e9982ea04926d9c5b51b65394e72986ea89f31a7c27c86631b720ff474c4495892a3f1437550dd854618346ef50db8826049a86cc4711ad2400286bc0a3014a00a2698d0430bbe16f41468d311a8d435630d85609f670f7c1f0844d089e3eca634cc0118d208ac62950d389b60baa318c3e70c620b4a868cc5d04be3122867c51d03a935366a68196a19b15cc0fe50cb8992065a864c1af000e074a863c1051d36115c0b950c585461c12701c42d1c05430e09d816aa1830ce41d050bf8036008405c4d859b0a359285ec577042131e6235809d18f23cba85dc08f03b942e61d88ed0a16f014c03e90b5802202e2204c3ff08120c32859c42d0812043c18650b18dd61a546e682648e5b172c151812f0cd60aec205872c9ca71b2c6dc83808e6f0a8c2e5860b0e6e394a857c2551b2542b62378da5208e370a855c71f208e37aa854c399073a0bec05a4c0f981e08946414efd8e2a3bf26b8c3c91ae138e622f83bd0925032671c80c8a14f0f741f085a6a14b145c03d8fec9d3716f430e438187060e042038e9a9c0b36b437b86a90c1f0a8415d438582b2055c204840b086e10e41c28e050c1d054e056812f02a619a432380c8898b00b42628349060a0b42565d07115520f1456550a3825e19aa850c6f31e59419e1fe8d949fff0a8c12a82b89f63118c2484e4981c21c123eec7dd0eeb03f42da8774892b04e42e88e4909293dae36580bd20cd0fee3348f6b0d9e0fec1c14ed188c2124a6e3c01d004602d2170c59d05c1299e6e38fb08ed7299c3b540d9828203622dcc5b91da114a61ab85289e67109479945358a6a3ffa6a7c23d04f2353c6a881dc861f10b41874d8388c2360a84fcd0107e14276203860ea1370cd429b4ff388c23fcc81350998462425e2bb85a69f8b04e46dc80bd0ba23f12849c2a30aa21832830c48920c13b0605683b12126124c14e86eb0c3a02f4365854b1d8140e681c86f6a12b0ec47214f7387863dca849c3b10926390c375509185ea0c827e0c25514e51cb6396869e8c1b02f46dc860b0c1a10e47e0470d89c6169a27cc2a30d3e1a9c3868db91bb213e4202508f84da0942846c4dd0b4d422e2f085e30dfe342c844c5b30b8d421e16482c506e934ce1058d32a10b172c2f74dfd9bfa04722c5c3e307c2084a253c4a70b153d7630684071eb9420e17c839aa0bf14bc2ae4ff586663fd21d5d05f07562aaa82fc3c120bd420600f8025058e02d41cd4e438d9602f4056815902ae1024721507f81e6056283ec42b204d41ee0cd82329e230f7c7885079878e1252838d07110d20f1c555507786ea0dc419983d4a0eb03f47cf507380de3962838c3c3078221c206cc20901b141be199839ca0db151c300506b853e2752818c33320620e82834c065024d38362438e0ca0cb0b8c1f94ec3815a3b0a760d06507623b02833c0ad1d8241962048382a0c70ccc1e48eeea0c30ccc2ac8dfb8986342c6fd4e7b82a63b0421986cb0dd639ea7b5c669017a1b3c3758f6a87570f041d54dcf8e16373a77ac4631de9417e1d78aa48113104c07d8088a0bb0be4210505b81c20fb282cc0e11dcd0eae1d58abea0af137c3895049a0920ae282ac4cf0325018e0d88062a0a70f0424a4ef39de61a9a828c29f054624f2827c2a313cd41361518912a097063c0c58252a0931a8432c8e2894cf0a8c53350478afe3592822c92501c6259a821c18f031a0a1a820c6ed0cb23b9a81fc4df09ba376a81ece0b0bdd2bb62bf83f695b73c4c7974ad995b20f041d58aec95b32b6c1d78ad89b3b119c6ce4d6b80be35aa6fac4611be93b66029802891070aec71f814c8df3027416686f89103220c43d82cd1101265e0a089968e233b641b744a7894e1c4281dc1f904c9399609c869881a303440698e64a0731aa415d503783ae0a3a76dc1391db540d614f902e8e431c84350503380ba02d21a5c34b201a17a2335c66b02a93ba629e846f013a0efc0a6865d0cc21b1c3958ee89ccb39946d15031881e1162817c5cf1fe217b2814c473205140b60568fd8a0570a7c4e24dbd9b7a409a814c3cb0939409e23084908db71aa436d438d871a1082812c46b0bde10d41a54ec7815a0cb4763814ca04734ec2104ea7813a3a9c722502191fa03844535013865a404a80fc5bf1ce140766b48126a03716f41558ef0a03303f480bc07b024d40562058158867b14d419e4cf9875233e279fc29f1e7d40468088708a0270ea41bf432385e60f341914d55858e3552808cda50bd5403e0ec8d0c97cf2fe424d8be6970b126c5c2500d859615fc7e64d9d81c636727d7c5cb0b9e2a3a651c28f1f5e0a3263fcc7f1946088460e500b889a0e82804c1b905f213fc1d04c21898212f41648c209f9712dc16384bd05923f2a803c0871d9b) (ReplayFast.packedGroup 6 0x1c743cb480f9d7a03bc16383df1f7a005c0138025003e1e34406c29f1e19202e068874e8f9b03443e688098f221d3a3e6c0d10f6e1f343a785cf091603e47ef88090dd636e47e0480999c2122c7df8461091603e47ef85a9058a42e43a382a11b2a15fc1fb87e28f9b122c06887cd0eba3efc3f3480788c6117479447cf8f6e124c1d883af11091f36068874f091603e47ef85a91f7e0b147bb87e90fc617441508f2719c11e4607c8ebc880b0b144038f77101d03463e680d10f6d1006150840508021b0239dc3af100d0cbe2e885510c150346197829f1ba219b439c873b0e0a38cc068880b100a1744305914b0aa2201a068c7050f9e03448a588088e770cbc6e8866d0e720a7c3c385d10c1615443bd432f8ed21cec3c8832f101637c4702880490170b144048f77102920161628804865f0afc72886590dda36b43ce85d1065d1e7640687e9020a4522197c47f1ca2195c23483db02661a7419786590d42196c36a8db90d2a109c150860b030a182415c85550b56129a39dc791058a0afc00b8027004a007c39d87610f421e7409985d105423ddc3cb842708d217c47288f1f0cae196c32c832f0d2a36e436a86a104ca182c15c85730aaa129e12a84a68f231e44754876110161e5c376914b1b5a1e62754c48b1be23aa408291469d530b143f187e50fd20a845768da89be3452c89f87e28f231da42e78d9d08ce0f6c260825d097a179c2f2847f0266394407086570cb236e434e86a10dda0cb46d687911be2183c4064df18b9e3f0424585e704ba0f7c75487e10fd211cc150860b1842152c6f84fc18b5216d43f482a10c1137c68a08ea902b6278c3f487d18aa230223c8c78b0f221e645b38473223d1f363e687d10ec2187c3cf880b0dda36b4311879890170b1432c8da51ca237ac57687968fa30b1414f8df10c461f447948e33100b202c7bb88049e530b1400b8027004a007c29d8f770f051f466e880bd0dd61c143e84df18c461f3e09c829f1bea37443328da50cb20b143bc8e511bd62bb440247cd8f9a188c6f887cf1ca219643768ce10c3e202a6f8c6230f9a109c3b48e510cb21bb481387c08fa333843bc47cf8c3e1e0a3e6c7b90b6212241628f771fbe3aa4077862307e60fdc8a6845b0afe16843e88dc30f9a1ca406f8dd91b5a1f3a3e8c7d11f823ca440547cd8fca1f3421582551be2409a8a6c017004e009400f83b6a2970b1413151498b6a4502788c5d91e2136762138d9ca28f16d47ef51458b623d846f251438b420fda788c48b027e3c42641cf61203530566068c15043a08846415141890a3f7a89fc5b51d53122c0828fde8d37113c2248420818f0534063812d1d5118b6316869a95430a7c550513d88ee376a775cdad01be3baa84cc4e3213144ee7228a10a16b003c85a434d8d8e0d3289cc0df17fd44de23c8e0ca26b15442034e53875e15447294e3d8aa238f2899c0df0d593556193832905b635522eac0a919d116562ca85d4894f416c88484d1094d44c62e88d7aa24b449471c512f813a38e467e81469b63100c6d8512b876644aa896c5a11ac93d766dc86cb0aa20ecc7ae512b85460e12894c3a70a7a172c8428551080e1c7a36ec6dd1f9d0e162a88381015a0e12364c53d077e1b226bdcd7b0c15054e0798152a24f09540718e309b1b10b46c64efd88d23872358c6b11df935ce09785f082ab04bc7738d7302a9449667e8e44a247374c08c512184aa2ffa2dbc5b70421042600f802702123f7a88fc025004e05147884e4988d23922763c46d1d8d386609780f31c31433610f90cca23b059c04690a90175446e1af8df285a700ec1694eb985fe0d7c75c51198976169a88bc2ff00f9102635186bb0ca610247014ced84aa3ca2306c4631f39100e151860c8803100c2008cec870319b439c86690d9e02b42a88380880b1cc433285d1080a368a88ac05d0171444e75a84571d5544460bf817d01f21b32382c46901c20a7c382510f9d161082886c2a31bbf3f146ef4f0d827219aa729ce531e1936f66de82baa21704bc33582bb08161a7c3508db90cb238a430445d58baa080a884c0e107d5441e1518e32a20b095470c4e5d9cba17ba397c2830e5d416e234905a9d071b5421c8e829c4b037c12a8e25028e393632c86a10579389606286ad857a389408b46299c9a051a16ac09b0c521ab416a51038b42378a0a4c46901c20522880c5b11ac138ae71581469cc7398c2f74f1f890211a41ed81331ca2174478f4d83825e360a705ce0b0dcd43fe2cd868aa1fb11e481850fb80ea049a87cc5a11bc143de143828d02823dea87acf7b0b8d43ce83480caa1e302a40b9829d05753b1e097809d07523b1a864c29f1be93b5623c85471da93d8e1af8f629d330e442b04d1981f23a62251c18f03160922005c13f0bbe0ab414640078016001c0fe84a5035d0dfe27785212191060e69f86811a32128c0c140c9865a03241bf50ef80f604a2876c0f7024937be6f78490a1d7007401180b8a1d30cdc05c50e7831e063414850e587c20852871c09101713fe683589709a4334840504fbd89123ef27b5c5bd0841097e12f89d4811303dc0444c0782ce301a6dac12f1fb1338e1548db499a716d42104ccf999e338c66585651999333e6678cd30ad63352733c13d02d532d660e8e6719693da60148d471ff138d62348e349da7)))) (q (q (ReplayFast.packedGroup 6 0xce3cd86470d4a191432c86430d2a05e43e187cb016e0b1c16484bd096e15741cc83cd0f660f2c3da8741003e009419e80b5058a005c26084af021605d43b480a7013a11b43648bc717963edc24b82cd0a9a3c4401987ac8f3705e43e180b7058e0b2425e84b70aba0e641e587b50e820cf40548ce90ed1101605b82c50a2e35c20bcc1790f3a1ee20bcc4050f661d0400b801f0ed21e6c3a7807d02f1101605b8487080a1f043ce87b919c21da43768d030e9e13442bf8d630f511e763cd82c51eee1f1c3a087c3002e12f401284af0ed21de40bf87b50a92029c5e4479b816e121c2024799810e0e4488a44f9854613e23cbcff913ad1e361de8c788ccf00f4333478b805a3ea211cc42304711e262379084870b10b41c2477b884e442239cc45f0e711d7e1f1875e89a3109c82d42d389a20b4a3a8c2c90ea10cf67e580b6812b025419e42e188ea0b823b9c55720c11db61d98ec28ec3121c818475f88261dca3a8d081016d1d1e2149052886b11b43a38437086a40f4722474788da02741a78ea70d8e10e439385ee8e8b11ac32c8da51c8a10e46c24743827211847ce45b98bc216e239ec11100d9199e26a86b50329198e16f82db08f5192e23a90648c63134431845a989161164209816c8ab712ac88c4555831a0044012808f1a0d154e2678f80892b088424a426b820a09aa29fcc6f18e2159c63644019bfe107c6f24033826617441508dd7029a099413382b90066034c04d821d03a6192c07443fb884636821d2c4631dd50e161d686668473038474840d1a2223d3a05bc0d10f120e9411c84010c0608e41d280d10f6e12f401284b7003e1fdc2ad8551016e1d1405683b317cd08e61c283a5090a1ea47df80d10f6e12f401284af003e198c11c80b70e8e189405683b3102a0fec40185490a7a2fdc24d8be487f71d1c3af8017003e0fec1e7880100fa019c24d8b8a87f705dc5f143858f861edc895874087030ecc1c24157825e055a11cc623074904261d9838081a304243e080d1227e278a068c0d1229644fc08487b7097a12dc311855b0f3a1d0c2a8817507661d5c3a783fb0ed9034608480d10c461e72068d13f01a21f6c301853f0c4a44fc3db84bd096e08e44f1855b0fce005c00f8d9b0fc2398403e8551173a1d4403387de8a7f44fc3a1453b88d644a21d2c7c10213042489f87a8821304243da80d10f5a14ec2d887b71ec23bc414e83a508be124c37b86a905761ec229dc7c30f6e1e241d2845f09261bac3d890930f950ede09786e8857f1234313423981f2009400f82be82131d042468109047205f43db8239076e007c01280b7162a10167df87a8876f02b43c442398f1a08e43db42bf81723f4a11cc2c907be3f543e387910f960ec4246840509261bb46d2848b01f23f7c2d4913f067e0afc1628017004e009400f83b70fc611d411c8dda857f172c1d8848d080a124c3758db90c0e15542a985510dda369415f8017004e009400f83b70e7a421437384cb0a7e160468f410982121d3a0bcc06701c205fc5c74109891a05fc084913f0f1a005c0138025003e1de40bc83b707f703843f141798f6e45147b08fc9181104263c6848d0f6e009400f80b70ef205e41fd87610f2e03843c58b1b0b62320c08443fb88560ec42468405091e1bac05e82c5002e009c012801f015a0fec07990951e022f845eb854b053a04bc29d877b07ce15445f487870b823bc23c6c0d10f591e2e3d087b7097a12dc2ad87d10f351de6162875d88ea0fca3adcd970dd90fee07980ad07620fec73d475988c638723abc49b18551d567898e508e9b11bc72f86610e56370a36ec5d1054215446bd447f8b9e11fc19686dc8e7f0abc863473b820a05fc0b840d181a21ec239cc4231a090cbe05685d107660cba336cc15181a087c1118c0e892b089c6274405880a1de423784691009101623088068803188c3fe432f8cda1ce433486cf0aa20a9484e838281a303441978401080a18943ae440588020cbc2428fbf0c4a1f9a200c32f092a03443db84010bce121412e83df004e0094202875508e605143a6440588d61d6c89486230ebd10061978495080a1edc2428fbf04ba005c0138025003e05141db846f0c46173c2f384850272097423f83df18421fa42398401065a1f8204fc5cf08de3cbc72f85ef0066020c04f8d29167d198e3118810865f03441978759092a097426083df004e0b1c3f28fbd0cc5125619780d109161cfc39d84950eb51d2e32c8dd68e7f0a84404879c8e770cbc06887b70e761d6439f874b22961d5c23481330576220c34f86a1013202747ae8da50eaa1d7c239861f210e1d7429c8f3c8e9b188c610473b89160cbc24acfbf1a321f9222ec659087b1a8415d4405865e03443a6801f004a005c0138799090a3efc3c6432f8f6e1f34405843d058a10143cf8f770f2e33843758db90f360cbc30f87a0865f0a8419744058f6e1f34405843d058a10143c58ebd01de368c05e86eb19c211743e784931eee1cea22ec4631e51101614f87b70f9a202c21e84951e160ebc22e84048f17097426080270fd2198e7df85b516ce085483a443d8b9e1184407843d053e04e46df8663101a0ae41ff90270fd21bac3768fbf0d2a36945b382651b86087c3ec443d901e173c1628017004e009400f87a1054236a42bf878d1f7e10f45b38ddb0f16) (q (ReplayFast.packedGroup 6 0x1d2c35042c185820b9c246817f05a60d1e1578345820a16f419dc251061b06fc09342e7858206bc2ef85d30536174c51581751176095406f8c1c85a7174c4f242c18582174c2ef89f68583115c75a81af0ba60b04169861502d90b4e07780f9118e095460b42c188ae3ad42e98623150507f634a869e835f174c48841a787c643920cccebf1c79065e358825080d701ac3d48b7e8303058c0be410d84ba14aa076c31b1d2903ae5918b8307ce2dea069c44d07ba10fc0c38d2506320dca035c345068d00060008b3703ce2d2a034c4f500d100065a48001169501a61f083df09ae3c22003c5250abd00060f6800700d210442098b05006a01ac57f800116a6432c33b863b163a049c088878b162e2c9404880d3045e171a069c411082609344544001800207045a14007800e2bfc035c001037e2d0a003c0011686001c0e084110b8d001e00381ed1609001e003809900d613842fd90a680d72d3c26a8069160a00d40cb86770d6600045a18b55098a07045a94069844e2c72003c5ff097900060d38001000e086410d85e90ebe2d2c1368b46800f00041ee849f0cee18ec00384d5099e13245a78b5516a60bb47ba8b0515fe00d402782e700d2044458e4007800e2c1424f866f0caa34fc0358aff009e06a2035c1ab03521294004805103fa2c5c5a3818f0675001e24f806b169e00f433b86750c9a19bc32a8d3f000206040cc8b4b164a019416086b315f60f6458e800709a62d6434483e7095e02741a280ed01d604340898009035e39f427984f1081a1af418682d2800f069c2088413049e2d1c00380d30dbe18cc12e80511ace2c5a269c3e107c609b41178214895f0f741f3884c833300040cc8afe80d719dc31d84af160a134c33c86e300020f7403586d115fe3dd418d8e9516a60bac1ae84ed095212ac5aa85090aca34e45ab46d18002066602782e703322c72173c0bf05cd134e000804115fe2c74088878b05cf2c5c0488b2480d712bc582803516a201ac0208aff163a013c062819880d72d4458286790dc619dc31d844d07ba10fc0358b5309da143417f871105cd01ae1ee8f7521a62bfc17f804f00d512be33c86e30cee18ec1ee804509a62d442578b531eea434c57f82ff0062013c39e8b1c89a701141ee911b06be2d4c17384ed05fe1432257c3dd05da2d54276856b0a11127e257849e80030004257c4d309922d642e28b528003000433e86710822104c0d382510bd2127e0cb8039163900062088413034e09442f483dd095e195433780011cfa06bc5a9849f032e00f40188b4f1eea2bfa000c3dd0002013c0cb90cb15fe13545a98f75169d19a602881a88bd3086410d858b168d12be0d58b4b094a12bc5a381fd001206a2257c4110826069c12883e107c6085c1ccc29304250cee01f83df07c6021c76c41998062089c0888fab032d02460b18399056a0974048833b03320ccc0b18399056e05dc07e817d1fce0f7415a8499003e121c257877505c2342c3d8433b82c605dc0cc817d0676126c3b48fef200105662758031060e3d4c66e409182c60cec04884af0b8d02460b1817d0c4a058c0cc833b02ee05f424d876907320adc24c8487053a02447f78edd0afe02a43d98087011a19a436d890b122211940ac879b120905662e586d10daa02f46dc87251d1217a4205853d02b223da36dc33f1066254c4b3896d12d60efc166853d16f2336426e8d368cd311b43348a091b6a26cc4de82bb0db61e6a334c46d0cd227ec3d6879b14011eb636880bd02ae25d2334c7ad0cd23fc43734669945e19a40ab883f136202741df8bd28cd311b419f86650cd2340c3238ce910f6220421283e88f5b21345128d8f0d9226e2048c1631fde066419d817702fa126c3b4857f07320adc24c80a90f6a1ecc04380910e221edc14e87b91b6a26da1ccc16302fa126c24c81990c321eb41cc47b994d62a141558ab88f6f27f450b8d8f12f11ed60b1817d093605dc0cc87b5016a1ecc02f82b71256186c73747b582c6066419d817702fa126c3b484991fde021c0488711120d1ece7668e588f63108422c805f1c211eb6243844d1add1ea61a48b788733186c88e8398897b13748534399833218541c9861b02c6126c25e83988f4312a4255855c868f0d1c5bd479f810e40ca3cec3c3078e2b5200fc01f004a02d23cdc4251c0d1da603d8da68ea31d441df83bb10f11d4643b83c715a50e4e243840f072611623a0c08f016912de65a8c8b182208a4614433b8382058c25b874104da09c4137817d09320cea3a7caab077221c2260c01b004202d219dc16302ee0cec15b80fd095e093a19dc1630332121c260833b08b11d060b181cb0562191672c8176897b113419dc33b016a016c02f84870c32108225bc1c7039606640b18177024e104c02d8e11016a021c047809103ee135c25b84bc80db2dd403644c1889a103c0b1817d0332186c24d8398897b05f424384bd0a860f2c2398751073242a422c861505f2008c6fd82b4897b05f4243849908b234dc2ec85d3056912de2928d42867b148419e44af8b6a16c415b433d9f3634b40e9427f850209fa035c0c500d505e631385c50c0100ce09f8f04802f005c3118178802f1ec405b8179058e0b2425e84b70aba0e641e687b30e82007c00b80330e9e01f403380b707961ed43a08017004a1da4053809d1709) (ReplayFast.packedGroup 6 0x152c35080a90cb2437c89d47e9825e0a7c44147e78dda19644f887e5826605323f1c2ad01a11f861d98a508fbf15843ab47db8726108206ec3c501b91f46149907a8f9f11345b581ef03da0dca3e6c251037e18aa3e5ce1b05791f1e07990a28f8b0ce429b471d8e3a3cba3e1ca271436154451147c1893e278a21ac53d077e10d23dcc0df225d0cbe1978eda8f6f037c3a5408b9f8a1bac83c83ff07fa3852016c02d01161eb43dac9df0f6e1ed442682af01f216f42318a231e5a1bb45128da51bd615fc0e141fd83fa09923dbc61f0f6b280442687b50542289a3dac4630f69070e2e38127038609423dac79514451ece2318f2c8f6301ec34447ad92fa00b43068a008f2b40e479647938886114c1b7460d853e04cc30646999c962b2204fd03b046d022e01689df0d3216f445a8dad0dd602f45008a231ba225f408282af0c3e289412685cf1b5a1bb46d284630cb204cc6eb86f70d521bac34a848d03f209a404f82bd022205fc7a5808a8d3322d46d686f70d5228043078a26805b00b4485462d80ca01d434c402d805a27c21dbc2af1af216f407c80271d36152c2b785050b8e347467580a921e500b601683b713be03f4231897d1446384c42680a909a70f1c2698f2c8bd3176414b86d103660a340ec858e8b070a5c36844d38dee192487943d98afe18a21dbc3b70059046e6d2811a876f277c153c151091a091e0be8d8882630a8c15d411b9aee15fc1ec402d921627c445a89df005a338c5008dad0dee1aa44e580f584aa0af2016c9df116a00b42c18a2720360aac6c384ff094636b4378870b0b6a005c51182470b8e372429880f185263712016c48d02f6277c45a84d30856160c2f482ab1b5a1bb432c83b7139636b437786530dda1964215846301be09546018147023637bc718814b054e00b407880f50f2a1e4c098862c876f2b1c52283b7134917a656489bd14ae2be412a8e1889a71234269858782fe36ba269ce21091a05ec30f85831592134c52b45839402441c4be45198dda3ec2204c57f0da10b562d8861c848f152c28285c50a2a145c2b78dbb1dfe2b6206ec2bd0d4a191c351865300ce091c7018117019a17a428380f101ea037416a440781e60a8c2e58fff0b06161c12a869f0d421a8c6d58d7d017a100c6d2865307fa16b409a813720fe42146fe8e310a32013401786e0848f019c20482bc848b091412386b0869715442e5846b0a7a0cb420386c30e3e0d2a3d4c1751d911e6e2398e0c8727017c20784590726438a3c7c5d9051d1196232879a8f173fdc4bf475f845630fa3a5d02113951d0e049816a8e7b0a94724472581ae051238ecfc50cad087e10f8b388e23049407b8fdc81170f1c787808a8dbf11cc24e463b8c761e2a334c4b51a8907460e88d2d0cd11b6e6298c37044e3002368c5d90d7b11e4836457d840e15f2359c54708f241da265c4cb1a791aae2308fcf07763b922e6c29f0e85146e4f2861f13cd0d3e1df853d069d01de2e6851b0bdd01c607c812700ca01dc038869981960aec054829d0df91a26093812b01f205f232fc5df052118de23186338d563382314c46f1d0d17fe67f8f328bd310b435d86531d620c22019c2ad0065176e02983910b93023c05c4569941e0a8c4bb452b88f20dca280c4751c1913c623a8e6c89a7095489c43b5876a28541e08a0a876b0ed41de8848869f10dc21c8e5d069d127e0998ee8881b434462842e7878e0b9a1fdc3bb0d323f3a173c46f09260b0437640278c2a188c26984f10b62174c2ef829b081a0b9c24f813308de009c2ed844f09121f741fd80fd1f7e3ef408081270a020b146f3857f0b3a370c3948dd90cbe38d45628ac31e5a21321fdc5c914e20fec53789e308de0b043768493078e2172284cfcf013d13d62118d8a89e706cc12844f18c46127c269840d05ce009c50186371159135e1608f4489a7009c4e344bda07e1522252c0670c51127e01385df13d11036013890285cf174c0138a06835f118c60d4027835e009c4e141af835e009c2ef82e7205625ba173c29d0c460b9c22b817f1d690b9e2de85df0bb610320d7c5d30bbe0a6c30a8c5d0c4618542de85db0bbe10340bf40278ba6177c14d81af0bb612940c7821119de009c06a85b10bb617742ef844f091218541738101184608ac1138cc3190a138c24f44a58ba6177c14d81af0c2a0b9c653821d1845127e38a84c2835f115c0d784a51d6a127c2e985df0536300425e80df0bbe226414f88aa897b115c0d784a51d6a127c2e985df053612f412a8c52898b038c44944bd91160a7c44344af89fa0bf2252c62302fe127e2ef85db053a06bc2de840d81fa0c3408042c5858a171a1ecc5c7024e0b160e484b6835f0b144ef85c9035e188c38e89e0858b16c42ed85dd08860f646ed82c50f4a0f7e37f85c687b3174c2ef829b035e0f641ef840d0afe23fc45481331e4637aa206c7a5081a1e443c7440d8b3a188c2bf85b1089e12246f3840d01f21a6c27b84fd05ea0be44f183d5199e14e42f587291bb223fc4f0884308de3cb2206c5df1ff10f7e2ef89d487b3177c83542c188de17242218da51d2e17b20d7c2c1035e177c2e9829b0c26174c4c185df13ee0a7c09780170f8a176c2ee85c90c2a32b4660825513ca22ec2de86230dfe03f45178a2b197a42c42b4846309250b9e30a8cac85a7))) (q (ReplayFast.packedGroup 6 0x11cc24284270e8615fc2e38d630a0a27ac03383c5083e126c1e5819913dd107e3e787cd08420a7417786970575026e36485cb090211a41ed8133054244c48178883057615342a785510b02161404d869f0d2a1a740c282c30df50cc6082816c81cb03bc20f81191ac2216a055c00d07da0cc4422400d87da1e3403b86d3015627e40068984815734644f3846913f202ac07088bc815716d46eb874d117a196c32c857f0d76194c3508d630b8e0af4507850508090036099846907b6120c22e829f0fd2039406d82bb1b6a40b404d869f0d4202ac6d2800c861f141418743ed884a0fb43c68077146615cc3e8898313a21f6615180e722151f4672a89e48ae71e341f68425090a0a4c4f285b501fa1dd47df81ff21f6093c76781b30362167c6e48d47201d15a61e58e6e884b0fb43c68077084a28c42b4872d130115a672a89e2884b0fb43c680770fa21f643968811100e10942b4896e884b1cb42e589871e2e15cc1fe84250e62181c4c885511015201e6af8e55053a201c4e148118e5a172c3648d1912e225e407e8db3053a35ec2a5855112f640a404890de901742944c947d99086395439688348fa30fb43c6807708d21f4407e87d913a615a672a80fd0b6a0f942b98fd70d42109415d8569053a3cac03d8d61049a126c6ba84e11e411f666d9829d10151b4e03b885487db01dc3c6881107da22ec03b878d10220fb423480e11466214c3ec86d3102b36bc4e882551c4a126c60f47d98f1a204403b83ed146603842348ce30da743144c143ed8da60fb445c85cb1b3a273c23480e1218a338c4c043ed87da2064364872d0fb2229c4588fd70ae60ff42128731115e3a7c2a5855120c622ca3eccce311310fb62e585b508d2038421390c51b3a0fb42bf881512de0aa408283788da728c445e85b501c2109c7eb88550e8615fc2dc88150faa1f646b18f710b8e293484585050dfe019c1e286d303b2293c0e5854321362e441e58560902b07fc767474388d21d0a408c9e508d21f442e588a901c2109c6ce83ed138615fc1499004901f2e5c24d8bac9017066c14982bb0d42369411d82330afe09e42f585ed0a7210e40fb809911051d0e2f88e8309a115ce07387428a470a844fb44a78a4615cc21384690c120ae42d684a690130a842c6433185420cc23aaca2d117a1d544fc480788d216248338f169003041c6848d47206d1a4e09784270d250fb672d83ec8fa301dc4f3478d80ee189a3a5c09d1c5633a23a1c5890c510b4e16982ba83fb07f415d41578152055a37cc4250df11a5e6fb86a2844b1a5c11247238a8a3e3238bc3bd013a31f2349d1271ba638d2331c4730cbf0f2c73642618d2a0982316ce3f1ca1157e0e085138b7a0abc7dc43959bca0ab420f86cc85230ab409f829086c7158c7c58742868f0d541b1845886770f943a542a78c1a22aa03bc62300ed08e625a855e80ef08e41ca8077054e05f46c489e2854f108c23485b109221bdc35482bb053a0cec4f14077872a08e41a3817d054e187c6c48076854f11a428982a70f2a36247fc42a790860a9c41a45139c46210c1e38e230bbe108c23484910de21c2c2d88795053a3bc42a5856f0a0a171c2cf859312e23b0400b87a51dfe27721a2c2ad06890d1e11c8395084611a424886f70d52144c1e3879101f219241a387a5024e3b8c3164513868e210a284ceff017508966d28224872b08e41ca817d1b12278227ac3c501950e561a389e0867703e419d43799002094203bc077025e270c27a89e480ef25bc12c8982801b01dc34a812f08d20f6c2e78f3f1df60614161800c8663173c09982bb0d3e1a8434a86591b4a1424133425981ce3d1a11cc6230472096445488b70c3e108c44c88bb1fae183445388ab051307fc3e84259847205fc2d888b7115204141578eb51b5e05c46ae861f025a0e641bc842308d2124437b86a90dda369432c86eb08fa0f6c15e8e35029a096434988ab117620642e7878d00ee026c198869c84730e5411c8a291b02260211cc5130c3e0e5432f8dad0dda196472882892036152c6d686f10e161bb432c82390afe360407084270b6211a40a5812d0cc60f1c740856e8cc720fc7eb8f07106d197e32f897f0e0a27ca32fc97f025e406c2a580e10b6211a46b9814b0afe195c3de8017109e16e47698a1d1ee23bfa289c61f072a0384213817f13c236b46c086ed0cb226547eb89870a260a4c60045139ca22632202cd8d078a42ca1cac17f0b6212241ca8807020a0abc8898eb502e235742288399072e10821ccc0b900ba09421cac61f01c205fc2d8848907ca177c1568de51b5e339c7a7839501de0e641c8865f080a301428989e30e2e0f1c12a88568a27109c3918a38880b16c46f28391080a04fc2ef84131c1a0ccc2d88de50aae156415690e71eca3724331857d0a2635c232fc0e1084e197c5158dad0dde194c53081188cbf038423489e11b5a1bb432c8d031b4a051c7148e630ef50e661568ce702063d247a78daf027e1724005865f0af20e622afc4bb0abd0e5609f8ce702de104c1ca480793c236b437686591ca227521cac47b07291d2e073874a900b3f1c453445d853e04bc22e814a900716c41558d87100307042e347fd9ca225ca289c5131dfd0a26455905912e508961128288875b019c1d680ca8fef289c151912b143604bc86e82bb1fb2) (q (ReplayFast.packedGroup 6 0x1de2da807689a7017c1cb85c8819300340648344818f0aa406343eb89ee0ec2064c0c90c4d0ec61ee82e108ea342c87040c987ba122c2d887e31bca02a406483b107d604146d784210c1e05fa1f5c46313c60eec24986ed0dee1b146d2864907d633a443143b18192118c2d88de50a96177c09f82ad21ce1f8c05483dd0916165407c879108420bbc1cb8d3b09fa16a42ea84d3076117562ea887e8b2b16c43f18de502fe16546d78dff1e86217c4f188c301de0f1c6768c61052628da064c5b11bca1f8c05483dd091617fc3168105019118b623689e310c2161c54145ff8b6237943f183dd091617fc07c84210c1f1ec469d45ff8fc605fc2ca8daf14f50ea62d98ded1a163a4a064c42105de0e5c42785ff15de0ea406445ff88da0efc2c380c915e117a670685e31a1637b482e43b195ce2b8c85c83b11d9516561568ce7020604fc2ef90e70b6237943bc85948bab21f41d78ecb092516a623a909e8b2b0b8423a85a90ee643a21a2c3450c3e289a063d069018d0d16426858d1b5e05fc1a286268b1b278c5408a7f08de00b42c3c09d069e3ba22c2c4451bc115ce12a89c28a9f16d41ee8d63032d147e30186268a37412424144cb84aa272a253c2a113e1120e6d582b908160ff4713445d99c6277a212c3dd207e34da20fc623144d10261dd84930dda1b146d288bb07d73f942bf83ea87ef0e6c05b43ed87760fae29e902505960fda1bcc00d14410b4e88189d284cf00b457a41b785960cac1b640e583b2075c26180290b7e06da068c1a5046501c604e8070815710fc2268374813f11440b9409b802e00a2038c5ff028d0036006862500e101de3ed8e1280e301c42348a2919c21bb432c8077139e039c37a8dd71f8e278c2bf89f5130216d40828daf0552070c0bf407780ee28c467086f70d52003404d89811c9627d471089e28137003403b8a3113c6047c30789f480e3026c038809f00ee02ac068824701c906660be812481cb270c7e3897081a327343ec897e8157274c5168fc71309027e038800d00ee027c23480ab01a2108c67086ed0dee196468186a901ca066407386f51bae0fac0a3857f108a0b2c04c809d1ac61acc4f641998c1e2712072cce10dda196423489c301ce375c4ea40d188d227344f980e705420b4a055c46913a628b44fc80e70c65027e04d80f900e2003404f8ce10dee19240558e13015203442bf86f501ce049c6bf884081a316d407c82a906f102ae006809b00e2027c21184690b1a338437b864913860664073829708121bd204fc9cd01ce1ef400b813f01f233d44f080d10b6a094442780a90e9617a450940718136003403b80ab00e2027c15a8ce10dee1aa42cd85e701ca099479b82ba81cb0ad4132851a813f01c40068e210156179c28d826712e101c61f6809b01563384378870b0dee19243758695001a166c03b801700e20a6404f87ab108a0f1c4ea85b50b2a171c28280e50ade15c44f6854b0aa214e467489ef01523e942208eba813f04cc2e882a1013d01c667086f70c921aa437686590b3611a41f289f910aa1f2409987e5078e1c5c04c8a19053208ec0388d251da90fb6006811f0156338437b86490b3611a434581990f2a210a0ccc29d01a2210c2ea89da82db16d477940ab801a026c03b80ab145a05b415a878b033109962da80fd038506664bf89f30ba2099473285b501fa37320b6ce2113c102ae0068077015628b2072c59b0d7a175c37f40ab8b3602ac4f9818503f20a6411b40ab823e278204dc09b0156039445b880511310396055809b01ca338437b86a91b0204b607a896e81cb2734349897e815700340558077117a107c14a859b1c6e22a2055c09b015603946708d810dda19643fe40e580ee026c055816d01c902ae006809b00ee02ac14a859b025a360471b8970825b038423490c512fd02ae5168d811309026e09680ab013622dc67086ed0cb211a44558199114d026e03b80ab025a1d5400685e70136338437686591ca211a44e2825521422112096c12d0b0e22a2096c0ab025a161c23489c304aa4284421412d8b0e2782055c07707da1d5420f80ab02da11a467086ed0cb23944082817f01c204b4422416d82da107a055c3ed00ee00342cd80ab13c1107e45b8ce10dee1aa430788aa82db00342f3809b93e61efc3dd809a825b3cb437686590f2a052c14e812d02d90fb6006811f1152003414a859b01c22784421912f0da2276a161c6b71c7507f627e8d0e8333039c6eb41858266174415081fc81cb039467086ed0cb206647288d81133903960c288e08157338437786530dda1964211817f08d202ac2c680e11ca21d6414e812d01ca05b2133c42308d20a8c2c642659bbe298a0ccc42308d22334452829f0b1906164df8705153d02ae23488c50846230440488c8813704cc7288f1f054217442f886570cb6196434a8db90daa1a8413384a704c900360068a2f07da003403b846907b63ff44fa813314621204150809b001a214204dd1310576220c817869f0d4202742c086951b721a746d281851d120b0c28f87890b5a132a006c3ed0f1a01dc234800d013627dc0998a330542214c89882bb11063e2434f809d1f8a285c4c181752051026e03b89f714660a8415d862d117500361f6878d001a02ac396809b12e6066468c88aa8333026c4ea85b50e5a25cc08286c913da) (ReplayFast.packedGroup 6 0x260c0be88351b12118c153898b11463bac3dc857f1bc626d2153d0a112de095444c42459456017c0ea80c712fe05f46c4812f139a22dc0c2c2551c9a1ba2063c1d500be0034063817d0c4e061409783f106f20914153860d13ed0a9e2d083770a0a091409783ff0c1a0a9c4fa8df5053a0b9e2318f2d078e0b9c3788dcf1d350ffe122812f1032432442243f187e221320c2c1851ede05560aa89ba830b260c0aa824503090556231884d005a161c4dc40c78c4e075402f817d1b12055400681d5144209144f980c7116d075602f81d507fe05f44b889e10812118c21e89e3209e1e5221ec8651b06218a204c0270b62118c42189e30f2a3cb485083c7053a1bb4378861d0cb21c2c2a58ee70ade141409285c701ee3dec4e18227043a30cc0f38c5087ff0ffc4f0846313c61024850841f8ae622a2204c12f1036218c42b80f3085644121ffc97f08c620e44f1889b130e095485043f1a24a00b20eac05f02fa00340ea83f106f31684881914302563b841bc41d5801a27941f881d513c10fc62c6884c87db03cc12a8d7c87b3192c6a343d1917603cc7198ced053e28fa1a7c0f31c6633b481542d394b203244714271917203cc67689ce848b168440141d593c607542318409220622c20eac5a11b5a278c37686c51b4a0fb46f189da830b061444e88a30d56440c4504185930236b43768da50d8a16841f6910312f1055602f897e829b3b9c0aa865907fe1462091c245049d03260798cec818f0a7c3e3405f818e18940638d1900bd02de0ba8d8880bf0034063805f016e032406e88bb0a4644b40a689d081bb188c51940c9818e02dc006805f01ba048c06480dd115644b414d89c504aa38947f041238c46048c85686a1146222f424f82bd1432095416941238c4627e206ec62310aa2114064c2a1215a10f205bc00d144a003442680c700be02dc31180dd144e03242a58a230d9228444f8902921be15a40c2816303f2383a06ec7c3144e03262e584a71af502de00689de80bf122c311813f069e0f7423880c901f205d46af8f030246346c02f80b107160e3c8148fdb180e029c13f8d15084a09c42e08fcd1a4e07da02fcd1b1d3243bc87580b71a3611c41ee825d07a20b841d48d150d62017c17e83930b9202e42748271189201fc6338c430a420754342862f035503261a780c9229611c41ee848b01ba2792064c34f229611c41ee848b0192037445440c9869e452c23883dd0916032406ec5b5020a0aa482583d8819303241a7912d07e2452c09f848b13c61b244e189db0f461e9c3d2825504ce03744ec43f1908616d408282a92096452c23883dd09160f6603b8de10b3a342c38a8250869f0d3c72a89de869f2134064834f14220f6436483f113c6126c6d743d99502237c6718a5501be20521a7c84d0c460d3c1e783f107b2418c4ef86690f42338c2d38d6287e323744f18ce314a6037c12a8e25183d0f6622e88b50c460f643e185611396037c61543d99c4a1f821a7c84d08ba283445a80670f6e132c35640c98192395431189e68193188c45e841f225a03248a5813f0c46122c1a7881314ba037c12a82bd22661a84033865915c2051c133809d15d50d3e311848b069e0fc406f8255094a0f6457489e3013a16d40828e13028e344c53b80a90cae0bbc57986cb20250f662378587057a29f435083d91ac5129627b8ae915be027425244f788de161c356806715ad0d3e31184712296356c170833f07ba13dc1a783dd05c213dc17083dd027e122c15e86ad0d42019c3148a790ffe15fc08282a90bd2153a27bc13f0916095451d87d50b6a041423bc2a90bd2065a1f8c46f14b6161c527434f81be1f5c3e98a5b01ba2932133c3cf05ae0fc42c885c521220ec2064c62310a9031e00680c701920fd41338463109a00b404e87e71c71099e1fa8a20829b095406f851a818f003406485d9029a03e406383dd08ee16647bb82cb00ee2784421834f0b06276a03bc13f091601da063c14d018e21320a6c3f50299032628f80c8818f03e45108463005a02741de8e390dda1bdc32c8649018e277a0a6c17f1b5e277a064c00d019205341fa884d0c3e099c57a8a99026644921dbce39224a0d3c37684390596369457685ec869f027471c91250dda10dc3628cde829b03240a6834f0c4d0e6612a86f2869f0e641a7852f0b2a04cc2d880f9068a009c3c884630baa0abc6bc8e9b09ee0edc8928a148bab118c4f190a11e5a1bb44f289c30cb236946eb822b1b8516562d880f9068a118c4ea89f5076f0f1c79686f70de2192438583b68a5f16c407c8345004e1e444228843055e35e474d84f710a62144355884a869f0d3c23189e310863cb43768659115214bc09981af1c8a270c88189da8a5f278c2318f2d0dee1aa45328587057a276c12a910314690e6642783990b6203e41a280270f2214bc4f082af1af23a6c27b8a2b1452127c50944f787ba122c07c842109fa412c1a284f68a5f16c407c8345004e0f7424584210f22298c54d87ed153a0abc6bc8e9b08de13f42c38a9109ef0b8423a84f7098616440e144f7974614ba1ccc34f13c10d162d0834522850de676b85c6869f0f7424585b1020a1084157817f222605c46ae839707310d168818f6c829b0324006884d06f200b404e84631c721bb432c87e5029a2a5c1a78a94819300341a283f50191))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac842443b88ee10ec5508ace87d70fac56843b187622ae414f8a9288ef26a44e082a1133510ee15182a515150fae15282a315190ec615182a515090dae29a836a867314cc2f2432f801a29ac4c789e31f9e3f1438f4245848a093a0dbc3db05ce06dc21d432b87b611bc32b865b0cc21a7436a872b06560b9c77c85ee84df00344cc8a8b10ce2a34543812f0211082e82385ea8237154450e407180e2046c25384c1001a271c105826f0c4a0e4a137c00d09ee2802105c00d0c4a281c238812f0dd219843958e970dcd055e3128a7282371304312811a82ab2a241978aba824700344ff411b80e2132c25284a708ba0e4c08d812f001a0ec4500411b801a046c091815508de00341ec8a8b0b0e2a12091c00d108e16d407e8d1508e20f743ba84851f7e048c0ab8fe705f635942ce85911a16130c19c8459203a351a0abc46f001a2afc2c38ab0824704bc0068ec702122ad208dc11b024505561ec8866824700341ec89e8823712147df877502aa0a74091846f01fa16d4006820b0236152c0a3866502ae437a091c4730b6a03f424283dd02aa0b84137826d04ce17a409143d99f8a42aa1d8c5891c1638d20f6c47303de07b432f410982121544780876d08161b3c39a8e9e80e313cc0384147940a15444ff40c7801a27a2058cd0b07b101c61f584c1093e132c00680c708ee21cc063800d08ee2b1c06f8a7301622adc04e8071028e2ab432d86d509a215fc6b140b1801a031c23b84a714e616d408287f90ff6037c239851f07960ccc1d88e6b19e60f8c05880b30052029473943b18796003456684730b6a04143fc87fb090a042c5568067078a0ec45c88b21053634bc28d451f801a2b34560855107660ec414d87df1b5d11de23b84a68a3701f428d85451d3911de2e58d9d001a2802063c0c707250ec6612849b18010e4e0068a06818f129c1d880c705bb003442340c7820a16d468a85cb08de452c23883dd01be121400684770a3e161c06382dd203e29dc5588393150a42ac3a68f5d0afe0a742a74393801a1fc409f8e131a160e4a063c46f0b0e04142da8d1505de003486c8aa300ce0f140638ab10a420a6c40745219c260e3c315451f85de11bc0068ab50e8a027435c81470cba1984363872b0bda15fc7e682cb19f22afc1798aab0e9e10b46e544778a3e356c006847713f5146e242813f0bd111de08285b51a2a0bbc06f800d078a11dc14d8c25018e0f2c28d8a86818f0f1406f85510a42102c6c6864f0ca21b2c32c80c706f914862e58eb70c0e10dc6cb873088ef16d4082914b0552412c23b451f9ab600343fa914b01be11dc545851ba08e1d321d8c3b10a310d2e1d3834a8a33003442e43b188de00341d884e90b0e27f21d8c4a713c60ec482380df001a1d3452f43b185c2452c23883dd01be1214006813f1ab614643cd90290bc6178428d851f076215743f783c50ead147e8148333079604fc24284b905f217a40b0839a8a370f2c242854b1cde1ebc20e85e88a33003453480df001a29b41e285510a32126c2b08c088a33158461544f7884e3f5a23bc2e10b6a041423883dd090a04fc23b44f38c4a1302274c00d14090fae25284c107d61172265c00d138d0fae00680b712e9082e2da85cb08de03f424283dd02aa0a7430587311b4a35dc2bf85b90b0a0fac2e341558b6a03f468a83dd090a0934128820b0e2a01840aa44c1801a280a253c00d1411129600689d6893f00344ba445d801a22b221ec5bf09e508061008df88813089439843ff8c7619da1eccf310519036619980d91d4100ee01d863087a3167c7b842918bbe0a421a7c0311a910c4e2f0857c85cf11a43bd42d3808a446a153c2ab1a61022620c808884fb121c6034271890e43f2122c4851cc240a4358418582e2357405c412d82860cdc6fd40dd8f360bec6a340d9890e16fc82e40c9871e1082063c4370dd1017e8068fe4801b031c02f800d019204b406e82450afe166406c8d8f145e16642bf8d8f054604bc23890dd1fb2152c7c480a904c6396480c90df1ad239fa06cc5990c4628cc311857f025a11bc06c903513f103662ce847107ba396480c8d6901b10556242815481bb017c063800d019204b40978185048a16842cc80dd054622ec1f689d081bb166406e418580be031c00680c9025a09142bf85a10c46363c45e812f030a274a122c00d1aca031a0eac1070362093a06cc0d921b104b62da812d01fa34542428fbf0eea3dbc23883dd1aca16741318d89024e35a418990d901b2188c24d82b520ea094468e81b30d62035c2608d0120dd03662da848501fa049c6978fbf0eea03646a380290bd20cdc3588459049e09f4128415587b20ec2096c155225a35942bf812d1132037c4b7412d8c521a8409688988193031c02f897103aa188c06441d58c4a27920aac6251305032639689e6801b031c312800d144a0034063805f12fa188c064872d15ed032631187f71099031e063805f001a0fd43d68a20818f075402f800d018e0914313817d02aa04bc1f880c910a6362423185b5004e3b041e882d32036152c15585b51e5a0f1c378870b094615bc28285c70b22167400b8eff143d032606482711b1218341a788aa84e3362423185b5004e3b04097827120360aac2da82e70a0a128c2e385910b3a005c77f88b3030a2722064cd8910320324420415582aa) (q (ReplayFast.packedGroup 6 0x51c504453b8a7629d2152c2a512e914ee79a898e836f11940db8521891a13d631180708983172414844839c8a2ada0dbc1b705650b3e3128a068567189407a8a06836f188c23282cf01ea06dc24190290982109414982b314ea179c1378c55054a263a260ce771159120e31180f50936120c212885d05260acc53a898f14be3cd438e8cb7018a2e9a241c645084b1ea4456440780ce2abc0848aa4836f0b3c0db80f50aa639843598b94836f126c23281b7059e03d4203885d0c4603d453a80f50c460a4c7d7849b090610945344483852611cc6ad8a6f090207d452f44078aa6109420389fa83eb04cc23780e103e9101e2da8d5b14021d0c195c57f1ac107d672f840703ea0caa232c0f5120510961e28067175106de07a8949059e21c407a8623159e172c24089e3036e396446b41b788de11cc1498a8b0266440c56280e10296375432d86610656019c36a81f515560f3c0db44078d8e38721d8cab907622a1472483d914210eb61ec8e4915890b3e27480f504ee240a15cc85d0b0e29aa13bc9fd08de161c2a9413191de3f3c475411d801a239447e87630ece0ae207ac62301ea1ada08ac13f001a1e1c3c28473090a39540828e13112e02a412a82bd0d421a9468186470af6259c1ee82e104ce17a44a983ad12bd03d608e80f50da2045409882639f26172c00682cf1af60aec474854b0d3e437c05e8db9015240547444131822a1b4408e80f51cb2003447282a30261045608e811501ea1a742f3829b1caa003444485cb08e601de2f3829b0552041400688fd1b3a242c1ee8f1504ee01da08ac6230d6e0a4c08e862301ea045413183ed801a23a48868926859f172c0068d7b0aa224b2131c11d0c4603d408a86d1001a148c72c81318b9600340bb90291b8235ea08ac11519c61a7208ac7a90da200342918889001a172c41082bb1af61a942a585510c8e242483190df059e241202fcda500be1bca07ac623023a003436880f5022a04c444b8e59126104c600682630262100c4954131801a1cac354813111d1098e0068907001a39642a68886822b00343d4888881eb1b4407a8623023a003408a826311f6256426082931279098e00686b90b56443429e8293126d045631186b70da203d4311811d022a0a4c006852f001a0aec35083ed12550456671800d120e0034201872b0d52148415d40f58c4604742f3829b0da2098c07a810f801a23fc72a888881eb047431185e705361b44131800d0da614f407a86f30e521c9c39586d90e161aa42328daf0936045415e810f04aa14ec4924115880e208a087c00d077e0af42b884f504aa1414033891f1fda246a07ac11d0c46179c14d86d104c61b4c09f800d090a11c421284830d421c242328daf020a16d424d8d1305de043c07a8924821f003441084030e52120429e83bf057a0aec74284f516fa045408786050d7d119600680f51229098e00682630dc21ba429e86f30e521c9c39586d90e161aa436288fb11ce207c479853b077e1624478857108ca14147f688ec8de700342018fe5124a16244b346e9801a223472c892a8dc3003436988e509061a84362c2bb0cd700348264483801a369402f8403077e20ca02fc53d1b4a017c241454d801a225c20182a31fe1098e006810b02ee19ac29e86c501e6153412a85ab04c6364c4b342639a360e8c13146c5801a23ec473840304aa1f2a131c53d0a9a0954131454d801a16ac4924263857a1a842a682628cd700344ac87710ede23bc15c891c8b5b154439b45ab8b960a8c079866b057610cc390454d8596120a27ac1ef176d120e3628da5204911de2e281cc880f15ec42642b985460ae2201c53d08ed0fb629e8da508ed0b3e054806709e90ae6203843307d904de0068520826b0ecc721411d8c4a1ab2017c2a301e600343c0877d1fd635f415c83fd0b5616b42198437087204d409b869f0d421a8c24180bd2126100c362865320fe25742a5854d023a02a4026802f19e2437c3708951059e255a369c00d120d1b46006890e8d9303cc40646c78cb6198436a81b68d73003447246b7801a244a359c06713f51ab600689108d570a8c472469d801a23fa34bc00d11111a4e00689048d1719a45df80c517f119a606180bf17a90c0e18186688ccb19943bb4677844e32ba107c0d5041d19a66658bad060a3312332c00d0fe50fde07f90c285930b1c16483f68cbf00646db438b801a2af204ac38b012918ee31d8b968cbb0d7c664465189fa1652327c067172d192e17f83d68aa7211c00688208307060c33785528c772f0c05f8bdc89d313a4487463380aa34aa318c0590b1918b62218d408c53110c757460f888a3b7a306c0f902e5181e1ac8d568bff280c2f6c00d121914b6296855c8bd716346b645e3878a1d422f0c25d217917561998f7e8b7f01747ab43038606331c1838baa86070c041818bae8b7316e463d821d182116e610d82271831165609084208b1b122c88744f789ee2392021c043008e0dd22becb7316d20f9c58f437f8d020dfa174c2ff05d102be02680c3015d15ce2b48f391ef915a601a8d52877b0ef43ce42d1806e34841684407880e35dc70d8ffe8a9f0e44585452f92523f4449345239206148648082a11225147e6e089128237046c516451ba21a257a27bc821015a2422279cba308b11346828890289833f3c7928dd088ef) (ReplayFast.packedGroup 6 0x196411282c10e16397c2c2829d0f2e18740b78de30a963d0c315856f18ae044446b41199b5a409c21488ce822f00bc2f64115852627a2087c02f1405038e235847e81b71b5c21b834c815b0fd4822407d801a27f203bc5b501fa093a02fc9ab001a23e202cc76b0a75015602c8d108077015402c8d14805f13a401d86230c4a0a6c08e800d005e02b406d8065021e1a7402f877f0f0623e441889231c26095405482bd0d461a943298647022e032c07183bf12ca01f44ab405f805e047414d810f0d3a003435c80771066249412a8115057a017c4ac40779b5e126408e85cb00ed017e02f86a0821f0a6c08e800d005e02b4087888680771894311912d0526047435680ad005e0474098813501b61adc34e80f50272041424283eb084e119c15082ff0b6a172c10c8065057640bc6bd869f0d421a8c2bf85811b72369432983771d12421418e831f062e102c2b38421023200ec5bc41398d3a0034032852307d62404006882108ce003415d902f0d4624142bf86bb0ca60f1418783768263003447c88fb02ee23ac15081b7205204c209ac0ad0d2e047608e82ce80fb11c46b483dd027e121417082670752197c318807c823b240c24684f505260472089c0e10225047608e81350c4609dc4f48a09033611cc7d780ad01b6120409c810502aa126c0fa90f9140105567309029216e15c40b8829d0812182a09cc1771cc240a432f8f87056a3eb41528bde826b0474311846f057200bc4c78a751f5e04d424d89e9090211cc0fa912d14dd04d623985e7093a0e8c52f885d225a0e0208ec0ad115903d60068900805f188c07a8135027200bc09c80f5026a003408e8912805f1894006892312da0954017411d82a2047209cc0f5001a02b4444413581ea00340a880ad02ee18940aa8135027225b48868293127504e607a8293001a134415d86a10d92369449e8403126d04d607a80db00ca02b40a8862502ee05542398e61205212741d18293001a134409a813912da443449d4139801a055c0f68139126907b6216800d02ae10cc21c8139048a209a0abc00d205a16b44194155801a225444b88170a9a44ac4469029111d03d6312832f0526240c056829b01ea188c056840710e621d4137881c81eb05440bb80f504ae188c15940f582a205dc31180f502a22b440aa88da81eb04bc0a88603075a04240aa88d3205203d2056c625015904d6006851b127102b60ab829b07da02b431181350216043c35c41358aa6003448886c50d42003402f813512b1017e1df805e826b003415182bb0d4236942018906815b188c1f6800d026a05d4472855301b60fb403281ed0159098e00688fc815b02b40068908815b0ecc056413588e6055c1f6800d01b60194814849d074636247dd813511f220c4056895c826b04d4006826311f504d6239849d07463984814800d00ca04d41618823106620b417885cb0546154430587310e661cd46d286bb0d9e0df42178d770afe16244268fcd05960c2c28285c70b6a209209ac473093a0e8c814800d121202b605680cb0c8619ac09a43ed82ae0cbe2908902836f003447d88eb0dba23c20abc157001a06dc312891082af06dc68c815684af18944a5415784ae0cbc0ab43eb801a242a0dbc1b70763188c35b8a08865f188c07e83b0848b0bc415d869f0d421a8c35286cb1b4a1aec32385ef061238ec06685390596159404c8ddd06f906de14980db048a04840db832f02ea0faa098d10d0576386c09843eb8c060ad21d8c2b5065f16d40b6822f038506de0ba840507da24a4197817507da1014099898f10ba07b40db42459a3236241f5824507620fb453584351251091620290290489101e433800d104d10161f68a5e87d7263c00688e887b3267c00688ec848b09141d8c51910490b0e434800d1051091609c81b782120fb453640f59196236c46c80f5113d044e8968ac881eb3f14468871f0805036e2328553091a188c038829309d203d44f4862301ea282431280f5140e036c1d883d901ea09dc246862300e206dc07a8113093644b42e88473090207d4500411388e616d4082848d00e212747309029074609141bb8505225a044a122c57f045e1d34122811115f9044e1f580e1022604445538abb1d7e0b0a1f5ce5f0cae196c75f86bb0ca6101455243d98f5203d445643b181ea10944f1848d0c4601c489686230c4a03d41ec849b0932297c1d88a7514de174424081f514e50f661ec83a3077e127423983b115090f6652f8381076329cc3e08a6a870339848148a6f026611a4070814b0cae196c3298a7514e629a45368d8d01de3afa06dc0f51206036c29042b3929a24cc2688fc507021c7c4a184032052250206dc46501b60aca1d6c12f15a20fac54683811f8a2b0432b90290905036e07a80db108d09be1ec873d1099036e23780db021605dc07a826f1352161c31189a1135a3984814899f1346019c2a882958ac22e72137c29301b6042c0bb80f50c460554545843b075a2b3a0aac5e7086a0ec4730902902aa09bc5474155825e101c0798295225a05545644295884e03848918e5e84af0a5450340db856616ac0bb8499036e03d431180db1cb229d206dc29321f2086472c898f04ae297c537868f0e361a347e2865501b61c7c86686e68b570acc07a846f0c4604ac46b88db113e20742c3812f11a2042481488d28ae3))) (q (ReplayFast.packedGroup 6 0xb0600b84c2834b005c0d242bf8c3a0e242bc42b98b623bc2054c0a90572089c3af42b998b608b461a411f8572125408f42b997fa2ffc10d8bfa815302a4605424983660922111d071159621ba10fc21f16762d941118b5a843f0ae410f8b408573086c1148b60807b135401e83010d6a432a159c1a709e509a600b82690b1d094e2de818b031e0abc082825285631ebc0068764854b12a47af4299802e063478e41a3899623f205ec0bd1c5d01f60d1807c85173a746aa42658716256a12ccab3001a2552106c18d1e61081e2ff802d11f9072601685fe815302a45ff4155839205520fac19f033a34ca0e4c3bd0391007e6e3801f0a1107262f18add07722b92058c36b03b900a66858d4700520a2c10680b0836f0a646f541a58bbe351c1464197805a01c20aac3b5109d05264ac896b0a7a25b2012c02500320044010814882970ebc1e3882c8293410c7b44147885603cc31c8f54823f30cc10e8c3481c71d6c6d640c78d361872054c22917f500b60a4813f05ba031c07c80e309161234006811f005a3af430f85b10fc605546f28d130152152c1778d3b072e13f42d48147159a072455a4147801a0f1c3d986eb0d960e0c56084351561047e0a4802d018e12343f180e3001a055408f861f0295047e2d88de501f23af408789970066002c103811f1ece3bfc0d2807c823f17240298126805b00b4253407d8b3e08ea016c265001a280400682dd005a01f44e380e7225d01f60a4800d04b2047c4eb402d80fa051c0a4833f005a09640db8cf30846065a0dbc00d0292180c4eb800d1c2602a40fa41478c06051c1fa82be828f051c00689fb001a28044fe87391d1e15fc0738257138d051e00681470292096419f802d036e065c70989d6832f176409f84791c1a0f8c1998f1108c612443768d03018e03e42c18547052e15fc1f482cb1f6a0dd47b3803f024d051e24683d5001a0eac0a48603018e03e42458561028e2e0425285b50552065a132c3f504b3180c15f41c988c60eda0a5c00d1402271c12c8a068293003407189e88273003453540e38566187c09c81c904ca16c4099800d01c644940a483f11ab629aa0a4c1c90b6204e40068423029229241958ff281c704cc06380f9001a2164438887302920fc46ad8a7710d6038c4364139839209942d8861f001a41c40998519224a0974125846309261bbc35d86ed1b4a031c07c848b001a049c03281391a260bbc0a5857f1bd62ab455b842906120b2c3ae414b9bc60b14521413988c6124c37686590266052c37786bb001a06dc1f880e7149229047f9813907ce39a20e4c1c9018e03e480b41c9818e03e42d883450c3e07242bf800d08c641c40db848f0dda369415241c9824e08ec0e485c684cb031c80c80c708c6003483884930dda3694157861f001a0ac413242b385660afc1fa8133001a0ae41f880e7138d0ae6231814b1b3e0fc2159c2bf0b36095a158c57f054b37ac50342a38b3608ea14dc53508b109a62d98e70818f00344eb848d02fe36bc063423799d608520d7c3dd0a010526073863681c7038c1fc83fa818f11740068149018e132a0a4c1af13d1031e14d80c7001a38044f4861f08ba166c087800d1412003450085d11b5a1bb468186590266118c23e800d07b6052417386c101320b2c1a08ed513f9031e063845d072604cc6d686ed1b4a1bac34a810f08c6173c56d85ef013214e411b81f904d2073c0cd81f6846f36b43768da51bd615fc11b429b99c612920d0c1a104750a662bf81f9046d0a4e1d3913484ef043c7ee426f805e3fa2133c02f1fc5096e0178fe0820f0b247ad4063820e018a068c10f01a1095e0879004846f043c11b423b821e08ea11ac10f0469092e087829a81cb0634072412d804604b206ec2c701b909166c487108467043c651422f821e08ca112c02f1975080e18983de821f0a6408741f589d228245008e5313fd02f615180bc83db29c4006892e82af23ec00689ac8263269c00688f4822f111412540bd8d3e13e405e8db9086610c47e1411587262442087c10f005e189a087c115022e043a08ac10f001a04544888293001a1ae42e68900822b04c40ab81148263043c017817f0b62122434e82af020a3acc8898eb502e208bc8808d3b08a2108208ac69d021f043c08a8131038703f40178198836f108c7d34115822a097409882b104ba043c098810b005e08640be819b06f21e5c62a8c3904b61a443388f83032a41545e28c6b05da31ba0abceb3045e0abc07c85bd038504c6098811482ab063c0c682910fd504c60178a03140e043c2d880f9068a04c421181390396049a09cc5c70afe3fca098c02f15861ed44a24119802e1bfa087c02f140604c408c810f0272055414988ca82ab05541498a89126636044cc41558b420dda09cc8ad0856281c81386ed1b4a240c6f5857f06ed04c608781191d6608bc1bb410f8262043a09ac593040504c608c813103fe0aac0e082488263046445689e90856066c28b8505140e409c37686f10cb21c2c8388903026604c4797813507e2152c881856f1c2d04d621590270dda1964099822502620a741f884d71d3504660178119140504c60998758823b005c6f341199206281c14989e9023222b40998dad0dda196477e8a0082330a4c4f485b10b423584838802f02fe171c282819b0526046437686f10396) (q (ReplayFast.packedGroup 6 0x3414b85fb07ce039c14b800d00b1039e0738e1f02a901c600682970a5e01c4368414d8bf6007c017837703d901c60068795057610c434f86a71b72376483c83fd0c1224c202cc5fb003e0ddc0878071032e01640a6898e82ab043c017894515122b0c0cb82cc827b280c098c02d1205007e2e281e7027a007c14b820e803f088c09e85c503ce14541f3802f049607bc313825d04e608c40aa81c1039604c40be801f03a104c60f385c50b86145c111813d049600bc31381550462152c13682750a2a0c3c20c841307ce14140be813106a60afc22c845b09d215bc3878dd9092617fa0aac0f9057104f611185170b8617140f3810f005e04f41258b4d0c4e09b411882290d9a34ec210855f0b1504f611185c30b8a079c2fe85f504520a5c10f848b0842145c28882b105723b8c09382fd00ea055406b813d013505561f3802f08b244dc1c3815504550ae61f3802f02fe02a2114c02f033208a2111c5c503ce0ae210fc3e7021e087a107c3e70cda043c107822301fa08a21c9c61d1d3616da1a4c00d005e0eaa1a1c5171a490b361f38133059a26946708cfd1c690b361f38fc70d3108de7098236857319b41f3422987ce00bc0bd80a883a3074461a8c4717b631646208183172907460e88229189a2fa45cf8c77030631120e8cbd9185e074461842a987960a3e311856082a3052c0068150849f177c313423184da0ae2049c0931a2d036e04e846d0df23ccc16680da80db00c40368f8084430a3c0d3421d8be61792109c1a303e716e463f40eb96ba2cf41108b1e80d7014c04d400380de026a000c1e903d600041ee80d31a4a113421f83751422000c0358393038a436c21a849b173614f431282a880d7034c1ee8d2503d60004226843f06ea28441eb800380d62c345888343161d00060f5821d07ba034c69281e7000208c42be400183d203ac1ee80d31a4a079c226843f06ea11442be857f089e087484c84e307c218941278b69099a069c1f182130c3e13a42e285e704ba06240ef8001051a0a3c28e823d03e6152c1a4854104b21c0438186810d5e433c0018085010633945818f43161d0d260698349059a00341ec89531b62253a1a4c3dd01a634941a4893f1b322aa21a4c2cd16d1093e1318a4114861ce452340eb843a0f740698d2507c20f8c208841301d608c468e821316de06ec079421d849e2d8c1a4821d07cd0d265b7824f8376113421f83dd01a634940f4837503ce2da42088413049e2c1c1a48139827224aa1f6c88d001a23420f9c40f082210ea069c43907ba061c22683e107c6104c21f8437005e043c1f381f303de0dcc18d80d3052e0854093817f07d9034e21c83dd086e043c0f981ef01a613941f0841119f510de21c84370889046e08d86f50f8510de21c83dd030e0f3c18d8413024e10da222c3dd030e113421f81eb03d20dca21dc5031f650aa64b2800d158d0a3e228844f07c20f8c146828f0552084a21cc40f038a071c192443782fe2caa21ac8d5001a2242219c263117d0eee1dd83c7105510be36d81a2873b0e6c1ce82f90ab910b625b81a2884b3d241b582ec829710940a583b312b5109e6738555063910960a5882e8847098c48c441f8612391c04d440b855a3d3a204c96107ea25a2187c2b1061d0bc625582f087070ac41c1440787e2240a1d2c18b074910160c785770581036624380d881bb103c06e4245821e09121fdc51f09d10a2e008801500260a2a1fcc05305310fc600686ab12250f062a38370874b021c02e809a871b0bbc147421d96be0874591405580a6015202fc10f0782017c1f885fb049609b41c685b501fa39dc0df8250871b43b47bd405f871a17ec481802f0bfe15fc45683e7074a037c6d6904100bd0fc60f383e70782047a1f6cb29164e087458c43c1805e05f21cccf91165d0e36006838c8447041410741c3823a1872030c01900c20d02098c02f044602b40e18130871b02b4472421f834e087a0dcc5d50371074e01a81d286c3121c1c641d3810615a431f863d0ce61a0466e84a103a50d4e6398c57045230ea116c36106a508ae1168c13192208ac640422d845a30b41148c1e845b089c1168cb88387070c1e383c3135d070e41d83c1107905460a88abd076621ba0a8c3c7075e21b2079d08f049d02b634e80ad02a2070a056c02f0bda1a5c1f380ad073241f2056c6ad0c3e0f9c34b8255017a03cc215800d021e02b472043eb801a225a1f4c42b14cd0f9e08781a285370ab430a829a87bf00c40c843db922e003451e43bd883e24a21dbc78f051a0aa47bd42f189660cd417843b5863e344a1d6c50305810eae0168a02875303c40eb8308874f171c1bb8ec4836f3f14346871f036d0e4e4b1800d15890e2e733809a871304641c1c31f0b8d0e06262892086ff34fc1bf437d833608ba0fac5b50612094200bc01703e9083600b820c8053005c0144379802e435a1b5c0171ecd080e00b8202869b005c2f54341802e1632096c0170259036600b80d881cb005c072432f802e1c8a195c01710010c7e00b8dec863b005c7454089802e0222153c017054d0c5e00b85ae861f005c845430b802e34ca184c0171a110bc600b8ea085df005c6a342ed802e341a173c0171dfd0b8600b8e4e85bb005c6e442cf802e163a165c0171a010b2600b85ba858f005c68542c5802e1bf2161c0171a19) (ReplayFast.packedGroup 6 0x166c1094089803e02242a385f30116012c0fb84790b3615dc27481a7217a347411b80d702ee38341cc8561068e14fc09b8fa08113007c2a385f30116012c0fb80a508f205040c785770112166c85e82370c4a06620a0c22f0237007c109408b8546012c08d86250c3e05f427480e904c621641ed89891496022c523411b803e0ac4025854703ee0294051847909160c74312861f040e065c274811b02be05fc34481f3096e42f40d382410be60bc411f86331c1a0d1c1fd8269095e05440268c2a8237189410380e9803e1b6a025d0ff0095033e00f8c36815f007c62940858c421582035c01f1655012e00f842f003e151c0fb804b0282176414682b1014a006c1c6820900d6007c04284790a8e07dc02581410bb20f8c7d1845906b20fcc1a38e0d0b0615fc0058d19040e13a42b08151009a046c615408580da18940bf406d803e10ba025c01f0b0615fc02583f500da05dc36d84230866098c42c89891b222912036c01f0a8e07dc158837920e6007c2c1804b0a8e07dc15883790bb243dc776806b856e18840be40518ad60022026c01f190e007c33b404b803e176409f83b6807b13246ac4039839223fa01ac309049900c60ee82c91bc9000e4cb80028013154c00f80311762072c0048cd08063007c0188cd5009a2fc40258bcf00722dbc5b880c5199a31941c88e0901223a6411c90eb217e00d404784d30b92185c007834c806b007c65f8c9d03ee002c0cd826b042a097c6554009803e01345f8804b0062335400485db038a07da004c01f009a2fc40298039192a13b40188cd500962f3c66681c5191207dc01a8d491f1619bc33c825d1a7e19543718cb3032239f401e8009199207ec0208cab053208140d1404d803e012c5e78039192a014405f8bb1038a007c5e78c89006a072c66881590cde34fc73e404b803e012c5d8801f00723254659804f03d232240d4867d0ce207841ef404b803e00e464a81e91912072c66884ed0992007c6598c89035606447cc403d89920c0401e83bf0a1500e600f803119aa06fc5d88039037600fc5f880bf179e319400f803119aa06fc5d881bb007e2fc40268c8903823344264804b02fe042c03682ff060a19741eb404b8746099a01fc01f09fe1e642a781f68073007c0188cd5037e2ec427f8b6f16e2333406280c3179e2fc463285bf0f3e01740e0814f1c220414668830700723fb424c80e720bd00e600f8ccd02fe13a43b483c7159600344a740318062077c00f8031193a07145d881bb192a007c01881e9067a020c5e740318062007c27784eb007100c600f806b179e32240188cd103823254659803f0cfa19c40f08f82807f007c5d08c888063007c042806b03ee023c01f8bb1006232245b78b7109920d3c33786791a7e1b8c28682ff060a332405783d706b60d4402580cf08b202c47ea824e819f007c0ae8c648097007c04787412066012c7c78c94815f033c018406b803e00fc5d88031010a322405781e30cde19e464e86e306fe32540e08cd1099213ac035850c819f0e8c137406b803e0c147b18cc8807f007c0e58cd1003e32242648cb30322064c3378d3f037e2e8464a403982d23342018c01f00622ec40e5801f007e32246138039010a00c45d88cb30322014c666854b19a2333c26484eb2196068c33a867904761934371850b05fe0c04664804109c20bac756829907ca042c06780e8807f007c6448c2700720ac40428031176232cc0c88ccd0a9607dc01f806b019e072c6688ccf099213ac86581a30cea19e411d864d0dc6142c17f83011d46332408584e105d60f940744191803e07846444159803e32cc0c88c888063007c644803102b2070464a8cb303a206460f0819083a3007c64481d10cdd056600f8ccd0a96334466784c902b1074669f8ba0815f007c1a7819519a20b4c6644085803e079c5f880851762078c64e867b0d0a18bc7ca81d0810b007c0f38bf11912007c0f18c9d010a19ec34286870ce619041a78cd1032a33241698ccd06f602ba0f3c01f17e22f3c0f38bb1017e154a0f3c1cb003e322466884c9179e00d465981e71762309c01a822702220ffc86541e7803e32cc64481bf192a35340f0c227184d07460df8c9482d3070464a416589b21012056c4110159058600f8c6282ab007c5cb414d8aae1f12043c31d1fa501ae01f808700d5052e20a84fd0595043e0bd86da820712d425682e10d79040628a84e681ff15dc08090bc81e715c400683fa81df061c7308d24819308ec038c01f0859017e24380c880b307742b18f3a805f2ccc59885651669007e0388059003e00bc31385b100bd02b620783e1075901c6038802f00b2189c12582ad1c2633ac2d8801f021e078487a829080e30d2401780590c4e01c4087801f015a058408280ff020603bc12583bd0b6237942e38c571ef60e4426040ef815a0d2401780590c4e01c400f80f302d205940b080ef021e0ac4017802703de053451483a3105e052c1df83c5084a0964145894e829b13a41f383c7029a205c42690af10610536017814b035e0eea079c349005e25244a383c7108d02b601780590c4e01c4125817f1bfd01c603883490159039e30b902280e3007c03884a5015b240c05688e511fe016412585b501f20c34079405f80be171a038c05f06ed016602c89030c3e17ec00f8553029a0ddc03840598c3e)))) (q (q (ReplayFast.packedGroup 6 0x3600685210059027620e8121052d01de0f181e9009500ee01d9116801b03840068975005a044404e80db005a188c00688ad1412275c07e85b521f60f440db8033132e07fc072807703aa090206dc00d0fba092204ec5530216042419f809d0266036a04ec55302120274236833f01c2042c0bb802d0226048c3118625065a045427481531e36172c14986c28227055c27483bf026d0426070810b02ee00b40068229046e40a4274812312ea00b42a98625022a188c006812f070a0424089422981c2042c0bb802d001a03d44fe4155866639b42a2836f00820baa06dc00d115a280406d89fc826744b401640e181c21292088c625022903860708ce3006604cc088800d115a05540e5837681c313a40168ce3006604cc088800d0aa622b40aa831b078a019c0704155801a15fc2d085f11401044605b802c81c71104229822881bf03ec190402d801a04f401688ad048e275a016c5ff021600b40bd8dad0dda1964215802d001a25d477a905901be28040d180e3006638040578a0702223fcc0aa857f038a08ea18cc3a3078a0c64169c3b30245030606082d2869b05dc31a8296835b2fcc6468c9f035a325a1a4c2e1052d0d161ae82e8867b0f1c2ff433b8dbe189a195c2ed0c660a5a131c4e105d616840d1419184c6064401943298b6a35ac031425b84aa096a193c5bd0912107a192c309064105c608282af22260e440b8430f86660c3a191c4e105d50c8617684208637040c1bb431985020e7a18ac281052d0c46170811c861f0a041cd427584f209d2018c18d006107f620a81fc861b0ac41c4430b86760e02075c54701d500e601c8796843b15d410e4305831a109a0d2c24d0349038e01680e28003086400042c3808a0b0a0a6c5dd02990c0e2a3852a85ff0bfc1ea42eb85fe0baa145c32105150b7e16f828a86030f2414542fd86320a2a17bc31b05150b5e16b828a85b70b6c14542f586220a2a03cc07905150b6616c828a85e7143c14542f1862a0a2a176c2f705150b8617a828a85ab0ac4160429b94da0034496425387d6236a124c753001a1d220e8c4890535036612480d881e300240fb8565038e0742071c00d13ae127c1fa812f091a189c0068115091a03c40d180e3048e22b2120c2ef036609020c2c1051a3637cc0e6823d03620612098c40f2015005e08285bd04a6005c1798fed064604c434d84db07c20b9c75541038a2e0a2a003c0070205030e1e7828a8183030c5c380c11719030e06180c517750b4e5f98bd1017e2ed201ecf51007907be0c38599030e011c2728e8d1bc1013602681ee856f02a40d1415b82b60ada166c35d20ad0b0e1af8712856f05740af82c4813f104c04f424983120634025420384060ada078c2ab094603c2101c1ff056903c62de901b03fe03c429882490405055e1e6828a805309340144153801a055c46d8153157108ce1638232800701d400141238246242215dc62b0576089a15fc6830c4d0aee06180bf03510ae6192828a81d70b8423c8228800300040d380ea854f0b54313404f809e13b47a6429987ee0e2a077cd1b01dd0a5e193828a80e701cc145429183d60dc2146c3e306810a06179828a80b301640ed90ba84eb07640eb830a84070b7410142378da627f2100c1750939036e1dc80da81a70f740698d24834309d40b6c329051504c62de81051cd501ee03d828a81eb398414540e786663bbc1454017802e188c2ff403381ea27a200bc131001a208434e8017055e188c145803302fe1cec8898f190bfe0f0c09b4033855e094c08285b10912144c019820101ce05b416a844f0bba1ac438a82dd03420daa0b6c5b10a26039c08283450c460a2c1e890fb05d606fc78c855f04e9039e1578253020a1224306873f08a21ac487d82808067144c157816d020a16c42448027034e0e4c07386b10aae08dc25685770abe0e0a00bc69d055e04142d8862309120a2c2ef800b00661f8c80d80250a6213a469d83c50842144c00b8207007f37a401f42818912186c0738361020d099e29e8008826b0a7c1f440e5851a07fc140813504ce0392146c3a91b650a2e34989fa81c318ac24d815481b7038406d4287828234d48374103961607da00fc01f020509d600f8302821f007c0874221803e0882075c01f01d509ce00f8ed484df007c35e41a5803e0692136c01f0c9d00a600f8028804b007c012426b803e18ea134c01f0e31099e00f832a8067007c0194179803e05e2131c01f0819002e00f800a84bf007c634424f803e0a9a126c01f2085092e00f8fb483e7007c0f94241803e0b0a11fc01f168908e600f8b6c8463007c62f4229803e1802113c01f17dd088e00f8bb2843f007c6334213803e2cf20fbc01f03ed083e00f8ca8840f007c5b541fb803e31720f7c01f1849079e00f8b0083c3007c59641d1803e2eba0e4c01f196106ae00f8c928353007c5e64199803e2f0a0cbc01f190d064e00f8cae8323007c1434169803e326a0acc01f1891054600f8bdc829f007c5d241418666420a09bc01f18c1012e30f804a81ff3d240c583a505d901c628982768097012c15180708117007c6674089803e12da025c01f0116012c2a381f7011204dc05186250b36170477182b10d120de405a81bf01fe37e209bc59b011217cc0258479003e068c0f986db034e34740bb815d1c1a42fa044c01f0112) (q (ReplayFast.packedGroup 6 0x68a077c035039a03a480481b3034608ec1be84e1080903b626d82eb01d2440c0d140eb89be0d12069c4e106460ba42d2801e808f189402384e8815f1684191409d80a602e2023c0470aa50146004853d046d011e24d803b008e010407682e908e213846f04047822a00ec1368047001214f41f68e770271011e13684df05d2003c008804504d602d43d4813280770f2c311856101e6126c10f403589ca011c04e803500760144174835d06be154c0ef81c5015e03160338132815f13a407882a90445014601d83a3006a066c0f781a3013a030c0ab81870c4613a408a805103d6002429e825b07d9014650489fd069627fa01dc03500a235940288553006a027402386230b8a170427480af078a04cc033803b1a4502be028803501de02740bb849909ca011c242819b03de034c0c482d70656056c69b80af038a0a5a057c4e9050207f40454051806a03bc04e8177093213940238485033607bc0698189030e0bac08180510b824264386832b1bf215d40ad8e2d01350146023819b09ca0bac0818035030e03bc24c83830976150c0754035833607bc313804709ca02bc0e2809d033606242d8817b00a200d40d3814f0aa607a40bf8079018a2f020bdc0470b62171c7528de3068501460cd81ef09ca13a405781c5013a06242e281bb02f607fc02881608377009c24481bb217a425c68e851303663aac1f7813b059506ee75981a7029e064c0e4830703da0c541d7829a815f066c04e81bb015e02740bf40af834e02ba0ddc19b0376082201ac24f03ae09d41558034841302740bd84e90336071410485c5042b05840f4855303d609ac0048e090423159410f420982f6097c0d141bb83de06ec289862683ff05ec09b409d813a07fc0be80f903eb071409340f582fa122c0ad8458813b02740fa807b01ea030c08187a9069907d604e84e5008e0bac6f1809d08e61394023820905d6066c2c881eb01d707a407581f506e5082624d81ff838a04aa0fac33505a902760238ea503ea139402382e900f604ac093849b013907d6272804705d201ec02584e5008e0ba403d812a83df007c0f7405183d601420eace770295074e1e383b304c906f63258102801b00340e941b7801a15ca0d3c00d0779067600684f682f300342034149801a05220b2c00d05a1054e006852281430034050414b801a23fa099c00d111104be0068892822700344b3410b801a2392084c103039903ae25a84a9003e03ac2d384750b66144485384e90562154c0858f590146044c1a0812f02120b5c1454109878a0422097c4b30952121c0a083b50243016c05a411389fa022a085c01f09d2154c25a84a901d6169c23a8511214e0ac4307837106e613c417182d7066e0f14084814b0115042600685b305620d0405d84f7044d03ae25a84b30562046484440e5851a026a070c17d026d036e1e2804c805b2fe45fa856517ed007e016862509d2179c00f8553001a108c0bf8137078e251c20488930616448206bc3c500f305fc09b401f801a13a400f859707ea108c01686250c3e11e42a382b11dc601e4229833502f20b3c06b80db009a0f142a940db833a0bac0f483c081af01ec1a4407987ea11e42a3830306da02941bc82eb01ee010e03d8126803f003421182b1003e160c13785d702320e9c186819f0cd900b602181df005a046a035c00d084605fc08f404b971205f2021c4790a8e012c035807901ae038c021819f05d607a413940d9801a240a06bc04b09c601e4035819d05d611e42a3862505fe0ccc0f4837480f3012c2cc826f227a175c27281c7070501ae02582b100d6007c13785d7033e0e22035c5f30602151c158861f00d60b3c2b0909a80d70b842e285c10c3e0c0402581bb0ac2140a02bc2e10d3500b601685f300d6189406b804b01c201e406d80d9068e162c0d380a50aee1b94158820906f20bb413c81f504ea015c26c82b880f30384016857701ae012c372806b08f2151c1ba833501d603540728f7b048601e40e682f302c903ae2a3847901c20dd419a8447089a00b403582b101d60b8416740eb8b821082072c2b101aa0c247bd40e18c4a035c025802d0be601ac18082db09c20d4417a82f70b8203842c58275034d0386006861f0aee012c372847905620d0407080e504f23e1420380f316ed039600690bd1cb2043c21140e188b21cbc39240d780d600b423c8547056207a407080eb00860dd407282f505ee112c06b8d1d1ef60ca417740eb805a138c03583010aee0ac41a8833505820b8430f85c10b8a158415c81bd0a050396070802d09c617cc035857708f2151c158837508b20bd417e84170376077c7c2909b0759038623c8547089a034c1ba40db814a028c15884510896035c7bd83790b6a0c92035c02d08f2151c158806b08aa035c68e8f7b02860a0c13d804b00860bbc0d881f480d700b403585d90bae174c10e406b805a01ac2cc800d084600b427085770c4a0bac0098047008234747bd804b1cb2043c13c820d020a10f2035c02d0c4a11e42a3859701b611342c581a706ea029413a822102fa01aa06dc625226e0bfa06cc48b02fa0782016c2b1003e160c10a80d50a8e09bc2248211034e00b42da842105e20bd4170827301d607a4273402d8a8e0ac400f8583042a035410881a704d2189401680d905fd00b6010819f04de175c2c181dd0095) (ReplayFast.packedGroup 6 0x15e1c882a4806f12ac85d8021833e07da009c037093600dc0058545002607dc00081170c5212ac0bf817d0c1a004430d83951d5618640ee802102020f447bd811a80a7168c00f40378016151400980010a2a139c2cf806c8027067c005c00b033200dc040808302a205640ef800b0026016405a805300ba015a02cc07f006f004c0058001067e08c40cc8037014218fc3398001046213a40ca80cf038e071410a405788ee0352009c0570026189c02c800b02e2052a034c11500b71bc476885fe80b3002c0098199000208c419f82ff0206199c0b080cf098e077c0b2808302b1015e0098001002200042a380ab0c52045c89b801305fe11e41ba8ef7003e002c0cd81f70a6a00646ff840b00b602e200cc001067e02ec0ce8bd90cce2f82005c0130002002c008c627010a007a005c01300160bfc0bf807b0031002e0058553002605f424583010666004414e861b0c321854156815f055e3fd409882710ec208b40199009022a116c02b80590396171c2bf902f027901660e781df006611dc04481a3046a07e42ff8f7304c21baa02bc17f02fa03e404a401182fe05f407c8001013e183422b81170a8e0a9c30b83608017004c0bf817d01f206040ae800b06660e3c1c880110886113c30840118c3a0a9c20891368017004c0c0817f02fa03e4245800105fe00442ef8025001602e402b81d919490046009817f05fe43ac0c0817d01f2052c2da8059012a00446f4825080af43ac05c806905da031a008c5470a860a9c18f8057002102560fa81f680d302e404e82ed01be0ae421f844d00d20dd2009c49b00260254061855300ce0754099409580260f2c31180f30529004e0e583cb0026151c2a184e9022a14e41d18623070603cc2bf90110ad9004e0e584e909360aa400940878a0e06da042c59b04e501ae01a829080a3166c071404f83b200ca025c349000d011e21f844d06dd01160eb8032807f18cc88b402b84b2039c13240118592070a000c001007e13a40ab80c3002200ac2b0862100a20452015c001007e0bf4008849b09d2004e0b0821100110046000803f02ae030c00880850025004601f849b03ca07c429c8001007e154c274815705fa0bdc1d1803500221884079856d189631d461e8b9d17961c1c26480bf0d9606dc7a081228023137c0158001007e030c24285290a92149c008849708b100be20080328023000401f80c31ff607940f8855302ae0bdc01a801105be09ac05d801b02ce04fc0c88185042d0046000803f03e2154c0ab82f7059a003c00880b904d500ae000803f02ae104c1ee845100560b3400780110172126c0b5819d162500ae01f800107ba055c06182fd05ee00d401782a50e260b0c01581f7042608e473c823f009e079a017c4e9093600ba01fc00105ee00fc02582f7025500fe01f817f03f6052c00082f705fa00d40e6823d06fa01aa01fc001006a05fc02380d903c2021c01f8033053e042a01fc00105ee0bf401a81cd0aa6011c06c817f053a0784043869d03620fc467b82f52036177c01f8025064e01141354087853a0bd4043803919ce3d3c2098f6303ee0c1416f82db019203a404a81a3045e1cbc2fc847a810f0a746d78331020a054c2288f6a80e30c74090404780e20004023835d09be0bd405483dd010e0fbc33f85f70a4a149c860827d054d021e00082f7015201c401a80b1010e0ada054c07100020bdc05480b1971205fa054c35d09be00d405881a3015219fc2fb855a81630d740388001008e137c17e82f7006a02c433f85f70a4a189c0e6822f080205c46a840b1806a0352038c001008e0d7426f82f5006a05f405882cd001e004405a80710cfe0352058c17d00da021e2d080c880e31494860401b811a006c09d80b4808f0d741e9401389be3de2000c0130002011c00cc04b02fd004e000804702fa122c01a804101d60ac406484e106460fbc75c82e907ba07dc1a88013011e0fe4029815d016237e414280f48027010401a8047000205fc06484e105d20d440758eb903ee0c8c1f7817d05fe0f74158804101f2122c03781bf058a056c13f848b07ba378c0d780b101a615d419c802100e2009a000c019006a000400980eb03ee0d7c05340138002011c01a804503ee0d743254001800207640c68019008e00d4009800f0082021c059835105ca0b8c17f80b501aa03b418b851101dd03b60d1801f212e047a06ac257056d02ce023864a810f000409f848b008e00d432582ff06b60d4404383911fa605bc209827e810f100407481a31f2e08ea009c001031a006402380350026026c06a808701660bfa06ac035008e000400980d501da068a06ac1f3021e08646c48f7b0151004e00980f1040a03540d18125021d03c608f81a3015e08d2009c30504f237e2000c019008e00d4000801307c607742b184ab0a660ba4175835b22060fd40d181390c4e03c4153813b03a104e6009801b21da445a078ce75021d000600080410032011c01a864b05fe0d6c1a882e505c6121c0ee8563097614cc0788139054608bc1538d4f08ed04e600f85a681e3095c0d182b30cd9000600080470032063404d8145063a0d8c32582ff01663fd2000c019006a03b40d18001008e192c17f81dd06b614cc70640ed815e08ea00cc01101d6006402380350c960bfc1af835103ee076c0eb808f01da03bc88b80e9048a))) (q (ReplayFast.packedGroup 6 0x4c002800b0aa60cfc1e2911719b6323c5ea8e9d0a0e06dc0f28ca0802f004c005833301ce05541b782e3222d0036009800b00d601ec006800b08e6080400b86df037e006a00bc0070026198c00b401b8192002c2a983c5009a068c11785770562007c0038b4d0026001419f85450a860cbc0f280ad063e165417c80bb033a2fd45f58bed010e2ef2006c00b0aa601ec1e280e100ea007c0038013000a189c2d8868300ae006c755802506e2009c0cd81e50026002c19f81a9032e00340b440278026002c0d185e10326083c035821b032d00960058553006a036c131401b8026002c3c980af004d001e0098005003e002c2a98f8500360094313861700d600ac03d80750b8e0f140708fbb056201340d183d10b2602bc17380470ca2001a015c01b0016154c19e8078804b006c0058553004a0f1406b8b8901c100960148013000a002c01240298026002c0354025862a012a00ec01300160aec2a9401b851e11cc005849d003a024400d401d8016004c3318623050d006e01284730016004c199836f0cc6006c0208055006a150c7c28397021a00a42ae80ab097213ec00e802b00a2025c0084029872e11cc005801306660dbc33186130c2e00a4158802a80531514011808d05ce0f841b3402588e6004c331801b00aa002c199836f008200a41cb849d1f0a0244239800b00260ccc1b786630a8a010424e80550a86020c18f802b008a009404b844f0b2a0042015c0e5016900a62a185451f0a002c0a082870152186c014401b801611cc00d8141093a02440098663001611cc00d803f0aa60f140f28559093a00ac315817900ce05d4099403f800a002c18a402b8016004c239833306de00d40028553018200741cb8296803b004c002800b0aa60cfc1e28cd717a2327c0438c8c8037004c33185430c46157200cc00b0aa6035c03c80e703a5004e009802a802f001400585530176067418c802c8027002c00c8473002e1b7c10080a500364354048861b066634440a0839d0a5a004c25f80a08037006414780190016005c239820103d2028c0028333003602d48038f7f0399006e00c800b03c6028c0528d1102820bec00d80b30f4200a200dc01909d2154c005830f078a344420d841d002e11cc10081e303d2006c0df8251009a02540d6401b8032344420e8127002f00642748485014a002c2a9801700221b7c00d8d1121be0c3c0a0841b081e0f1401f801d020e18ac0338248803b057c30d852d0f35006e00584e903e2001400d808a802311cc005801080370a3c00c40178036005c0f480a3000a02740e6401b803211cc05180a50016006c25c82f900ba39bc24e83e309f60d040bb401b8032006c1f182b100b9006e0f880191cae13a424280a3000a002c00d805d003a02d436f815d0c0e013c045405d88e60294005836b0021006e00c81f11cae121400d86070056013e309852c8057002c27481f1000a022a00bc01909d212140f880a3014a0014005818b037e16fc02e83a500e2395c05a83e30276181c01581b9002e14b4045402b890a1c5200cc4e90016154c01583c501c2007c06b80f90132049c0328019019900ae2a9800b067e013c1d983c703a61994015828100a205fc005830f014a001400f833b0c360c54212900680a30014005807b052d013e0058137014a001400f800b02fe01ec0b68349052e0b641b48359081e0bb431382b1023a03d2008c1770939001602780050016004402884730402188c02dc0ab00260892028c01f001600440e0862701c2144c0a540118aa60044274404f839613a4081803b8aa60f1400580c50c55001627480050aa600461e28102800b00ec0f4804f03c607c40058169032e002428e84cf0022001410740118076063c0f4804f034600441bc81f10012002c103819703c605a458485c30c6635ac3158227030607040d5404f8016013a01dc00b00d600ec027c5c5045500ee01d81a30b861714158809f0a86046201dc00b0aa60dc401a81f7009e136c316860f0102040c28880c301b6068a00fc00b003e11e42a3807700a20dca00cc64700d1002e01d800b01a6045404c83a30aa600640bf817d01f2016c093401985620184005805f01a60d941aa801905fe07a40f1862701aa16c40a685c5021e068c03e859305ba0b9c17c8503074206d480140198016017c18081e90031018600580a50146049407b80fb0562026a02fc0dd1d92002c05280a305620c74005855301ba07a40698115014a032407481a3045e017c030830100c616fc084406387ee0a6403f808505da018a030c2ff00ce1094456812f053a10a46de405f801607a41aa80a500020cfc5cc8afd17261704333847700c20bfc02f80ff047a402206ec00b01a6045404c83a30aa6016e03280cd0c8e016a069c077001500ce2058032819f08cc01940c3862e00ca001c003006500e612e8038817f0a2401940b3834a00ca058c20d006500a60148032804b009401940ab84ba054a054c12d0065028606e8032813f0c4c019409584ba1e5a047c25d1f3d021612e8276810709340194081849600ca03fcfd300650166177803280af3794019405384ba2e8a01bc2c7006500860a180328027097415a4011840a00ca005c00b0a8a008400580010a8a004c04781df0202002c00085450026015c0298b4d006e02ac2e08d6b017202d41e58de50021) (q (ReplayFast.packedGroup 5 0x34641f8805b006e02c40678455004214dc00181f1002e003c0688049016a080c00080c0802f002c2f38009033600540028007001a007c68c801100b612cc25584bb0162033c2288485003203ec00b802502460bec669814a8033016406740118012004400c84dd04ad006602080068023001c2f38011008100562588023002a063425f8035002207da009c0070bce007c3d080190081002600f80070026179c002800b090a002400e802b0afe42342ce802907ba11c401f80270e4e1c2c00d85c108e20f74158848501e6052c07e80b7203a108417d805900a6023a015c1a303d6022200fc6230009002e099800b002f0ec4002400b8016045400f8007005e005c1508ff0803f002c08a80050346095415e86a11a0636942bd801f005a001a00fc1150c4600c4105811280171894002c00502fe05f407c81270bfe00140bf817d01f2010c00f86f70c921aa4005806500de01d406582b102b643c2002c5ff001604dc01e800500760a04000807b02060ae2002c0050056042c2ff800b0266095409a81a3005f02fc0a5402b8bfe002c09b803d0002040c01d828105720194002810b017a00ac003811508be187c0a38252805711840a38132800b17fc0058137005600143138033038a03242cd806c805717fc0058137007600bc0b880390c3e0454230802a806700f401d800105020ae2017c07902fe00ec0198391005d010613384e8800b00140de403f800a12f201ec0050c9500ee00283d2806b00140534031800a0522016c40309d100ae3ca84e880533f942744027800a34da012cd9b09d1007e3a384e8803b00147fd401b9d0a13a200cc0051ef1005e7e784e8802714f42744011800a1522006c3bf09d1002e1e384e8800f08dc002c4e9000e002c0068011000a18d47374005802200340058013017600142398200800b00440068013017603e487590b5003e001c002800b002e0afc2d8812902c6068415380c7004a13841884017803e189a009c553000e0c6400e4011801a001c00980050016154c0148019090a11cc008803b01ce05b414b82d9081e0bb400b81f70c5a0dcc0498335017200c418c802d01e619a45dc4017801a001c00c801100161b7c01d80e70036001414b840f083610740b6834908e61214009855306ae116400b861502c603cc18c868b1771006e00380130016154c0ae83190575005e008800508ae05cc875832f0aea171a006c007001a0064006800708e6006c02a8016803700a400d85c10191006e242800d005206fc00980050016188c2e3801b001e01cc3198025008d006e003855301e6006c1698013000a002c66d8c8f17aa326401e8d4a8037) (ReplayFast.packedGroup 1 0xd90aa600140888007001a002c00285e7003e00240cd8013002a004425584b30976))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22628 : (runProg 6 (evenMask 217) (s22628,get4 s22628 0) p22628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h64 h72 h74 h78 h87 h88 h92 h96 h108 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u86 := (R (R (R u88 (R (R Z1251 u72 72) u87 87) 88) u96 96) u120 120)
  have u84 := (R (R (R u88 (R (R Z1252 u72 72) u87 87) 88) u96 96) u120 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u20 := (R u84 Z989 84)
  have u22 := (R u86 Z1095 86)
  have good : Claims4 f s22628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1283,(R (R (R Z5545 u23 23) u87 87) u96 96),Z1283,Z1283⟩,⟨(R u43 Z2217 43),(R (R (R Z7179 u16 16) u30 30) u74 74),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3209⟩,⟨⟨(R u1 Z195 1),(R Z4881 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1507,(R Z5696 u27 27),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7447 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3517⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1849,(R Z5994 u30 30),Z1849,Z1849⟩,(R u113 Z2617 113),Z3810⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5231 u23 23) u87 87) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2020,Z6662,Z2020,Z2020⟩,Z2952,(R Z4183 u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z4754 u23 23) u72 72) u78 78) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1315,(R (R Z5572 u23 23) u87 87),Z1315,Z1315⟩,⟨(R (R u107 Z2241 107) u108 108),(R (R Z7255 u74 74) u92 92),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z272 u22 22),Z4929,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1576,(R Z5749 u120 120),Z1576,Z1576⟩,⟨(R u49 Z2491 49),Z7620,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3615⟩,⟨⟨Z596,(R Z5122 u78 78),Z596,Z596⟩,⟨(R Z1884 u108 108),(R Z6210 u74 74),(R Z1884 u108 108),(R Z1884 u108 108)⟩,(R u49 Z2694 49),Z3874⟩,⟨⟨(R u84 Z923 84),(R Z5269 u96 96),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z2048,Z6787,Z2048,Z2048⟩,(R u124 Z2988 124),Z4252⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4813 u23 23) u72 72) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1399,(R Z5608 u96 96),Z1399,Z1399⟩,⟨(R u109 Z2315 109),(R (R Z7310 u16 16) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3388⟩,⟨⟨Z357,(R Z4991 u27 27),Z357,Z357⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5772 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R Z7773 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3670⟩,⟨⟨(R u109 Z663 109),(R (R Z5149 u78 78) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1950,Z6342,Z1950,Z1950⟩,(R Z2759 u22 22),(R (R (R Z3996 u23 23) u72 72) u87 87)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R Z5309 u120 120),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z2066,(R (R Z6922 u16 16) u92 92),Z2066,Z2066⟩,(R u128 (R u124 Z3079 124) 128),(R (R Z4404 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4844 u27 27) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1487 u30 30),(R Z5654 u27 27),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2332 45),(R (R Z7364 u16 16) u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3458⟩,⟨⟨Z472,Z5050,Z472,Z472⟩,⟨Z1774,Z5816,Z1774,Z1774⟩,(R u113 Z2556 113),Z3733⟩,⟨⟨Z755,(R Z5178 u78 78),Z755,Z755⟩,⟨Z1983,Z6526,Z1983,Z1983⟩,(R (R Z2837 u87 87) u120 120),(R Z4124 u78 78)⟩,⟨⟨(R u88 (R u86 Z1123 86) 88),(R (R (R Z5527 u23 23) u27 27) u87 87),(R u88 (R u86 Z1123 86) 88),(R u88 (R u86 Z1123 86) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7061 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3150 109),(R Z4484 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4692,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1292,(R (R (R Z5550 u23 23) u87 87) u96 96),Z1292,Z1292⟩,⟨(R u43 Z2223 43),(R (R Z7185 u16 16) u74 74),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1514,(R Z5711 u96 96),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7457 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3553⟩,⟨⟨Z559,(R (R (R Z5108 u23 23) u78 78) u87 87),Z559,Z559⟩,⟨Z1859,Z6070,Z1859,Z1859⟩,(R (R Z2650 u20 20) u60 60),Z3827⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5237 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2025,Z6725,Z2025,Z2025⟩,Z2965,(R (R Z4200 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4759 u72 72) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1322,(R (R (R Z5577 u23 23) u87 87) u120 120),Z1322,Z1322⟩,⟨(R u43 Z2247 43),(R (R Z7263 u30 30) u74 74),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3317⟩,⟨⟨Z300,(R (R (R Z4967 u23 23) u27 27) u87 87),Z300,Z300⟩,⟨Z1610,(R Z5756 u96 96),Z1610,Z1610⟩,⟨(R u113 Z2506 113),(R Z7699 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R (R Z5128 u27 27) u78 78) u96 96),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R Z1889 u108 108),(R (R Z6254 u16 16) u92 92),(R Z1889 u108 108),(R Z1889 u108 108)⟩,(R u113 Z2713 113),Z3878⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R (R Z5273 u96 96) u120 120),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z2053,(R Z6842 u92 92),Z2053,Z2053⟩,Z2999,(R (R (R Z4376 u23 23) u27 27) u87 87)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R (R Z4817 u23 23) u72 72) u87 87),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1407 u92 92),(R Z5615 u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2320 109),(R (R Z7323 u16 16) u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3399⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5001 u27 27),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5778 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7778 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3677⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5153 u78 78) u96 96) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1962,(R Z6410 u92 92),Z1962,Z1962⟩,(R Z2781 u120 120),(R Z4050 u78 78)⟩,⟨⟨(R u84 Z1031 84),(R (R Z5514 u23 23) u87 87),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2076,(R Z6928 u16 16),Z2076,Z2076⟩,Z3105,(R (R Z4418 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4859 u72 72) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1491 u30 30),(R (R Z5663 u27 27) u96 96),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2336 45),(R (R Z7368 u16 16) u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3464⟩,⟨⟨Z483,(R (R Z5061 u27 27) u78 78),Z483,Z483⟩,⟨Z1780,(R Z5834 u120 120),Z1780,Z1780⟩,Z2575,Z3756⟩,⟨⟨Z767,(R Z5185 u78 78),Z767,Z767⟩,⟨Z1987,(R Z6574 u30 30),Z1987,Z1987⟩,Z2846,(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨(R u88 (R u86 Z1133 86) 88),(R (R (R Z5532 u23 23) u87 87) u96 96),(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨Z2176,(R Z7066 u16 16),Z2176,Z2176⟩,(R Z3179 u64 64),(R Z4512 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4720 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1302,(R (R Z5560 u23 23) u87 87),Z1302,Z1302⟩,⟨(R u107 Z2233 107),(R (R Z7193 u30 30) u74 74),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 Z3238 128)⟩,⟨⟨(R u65 Z233 65),(R Z4915 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1518,Z5727,Z1518,Z1518⟩,⟨(R (R Z2458 u16 16) u64 64),Z7477,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3582⟩,⟨⟨Z579,(R (R (R Z5113 u23 23) u78 78) u87 87),Z579,Z579⟩,⟨Z1864,Z6086,Z1864,Z1864⟩,(R u124 (R u84 Z2663 84) 124),Z3842⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R Z5249 u27 27),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z2032,(R Z6758 u74 74),Z2032,Z2032⟩,(R u124 Z2975 124),Z4224⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4766 u72 72) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1342,(R (R (R Z5583 u23 23) u87 87) u120 120),Z1342,Z1342⟩,⟨(R u45 Z2300 45),(R Z7294 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3324⟩,⟨⟨Z341,(R (R Z4971 u23 23) u87 87),Z341,Z341⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5761 u96 96),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2510 113),(R (R Z7736 u30 30) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3637⟩,⟨⟨(R u45 Z627 45),(R (R Z5137 u27 27) u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1913,(R Z6274 u16 16),Z1913,Z1913⟩,(R u113 Z2720 113),Z3882⟩,⟨⟨(R u84 Z970 84),Z5283,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2058,(R Z6852 u30 30),Z2058,Z2058⟩,(R u124 (R u107 Z3031 107) 124),(R (R (R Z4384 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z4822 u23 23) u72 72) u87 87) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1411 u92 92),Z5632,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2324 109),(R (R Z7344 u16 16) u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3433⟩,⟨⟨(R u1 Z408 1),(R Z5013 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1754,(R Z5788 u96 96),Z1754,Z1754⟩,⟨(R u49 Z2530 49),(R Z7787 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3707⟩,⟨⟨Z724,(R Z5163 u78 78),Z724,Z724⟩,⟨Z1970,Z6426,Z1970,Z1970⟩,Z2795,(R Z4076 u27 27)⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R (R Z5519 u23 23) u87 87),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R (R Z2098 u72 72) u120 120),Z7010,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,(R u45 Z3121 45),Z4464⟩⟩,⟨⟨⟨Z176,(R (R (R Z4864 u72 72) u96 96) u120 120),Z176,Z176⟩,⟨Z1496,(R (R Z5667 u27 27) u96 96),Z1496,Z1496⟩,⟨(R u109 Z2356 109),(R Z7374 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3489⟩,⟨⟨(R u43 Z516 43),(R Z5066 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u43 Z1789 43),Z5845,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2590 49),Z3761⟩,⟨⟨Z775,(R (R (R Z5223 u23 23) u27 27) u87 87),Z775,Z775⟩,⟨Z1992,(R Z6588 u30 30),Z1992,Z1992⟩,(R (R Z2866 u24 24) u64 64),(R Z4159 u78 78)⟩,⟨⟨(R u88 (R u86 Z1137 86) 88),(R (R Z5536 u23 23) u87 87),(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,⟨(R Z2202 u108 108),(R Z7141 u30 30),(R Z2202 u108 108),(R Z2202 u108 108)⟩,(R (R Z3184 u30 30) u64 64),(R Z4558 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4737 u23 23) u72 72) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1307,(R (R Z5565 u23 23) u87 87),Z1307,Z1307⟩,⟨(R u107 Z2237 107),(R (R Z7239 u30 30) u74 74),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u128 Z3244 128)⟩,⟨⟨Z247,(R (R Z4923 u23 23) u87 87),Z247,Z247⟩,⟨(R u86 Z1563 86),Z5742,(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u128 Z2477 128),Z7554,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3595⟩,⟨⟨(R Z587 u16 16),(R (R Z5117 u78 78) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1875,(R (R Z6170 u16 16) u74 74),Z1875,Z1875⟩,(R u49 Z2682 49),Z3861⟩,⟨⟨(R Z908 u22 22),(R Z5258 u96 96),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z2043,(R Z6772 u16 16),Z2043,Z2043⟩,(R u124 Z2984 124),Z4236⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4772 u27 27) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z5593 u27 27),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2311 45),(R Z7299 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3339⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z4975 u23 23) u87 87) u120 120),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5767 u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R Z7757 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3653⟩,⟨⟨(R u45 Z634 45),(R Z5141 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u109 Z1930 109),Z6306,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2734,Z3886⟩,⟨⟨(R Z988 u87 87),(R Z5299 u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2062,Z6871,Z2062,Z2062⟩,(R u107 Z3041 107),(R (R Z4400 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4828 u72 72) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1437 u20 20) u27 27) u60 60),(R Z5648 u120 120),(R (R (R Z1437 u20 20) u27 27) u60 60),(R (R (R Z1437 u20 20) u27 27) u60 60)⟩,⟨(R u109 Z2328 109),(R (R Z7358 u16 16) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3452⟩,⟨⟨(R Z455 u74 74),(R Z5019 u96 96),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1769,Z5796,Z1769,Z1769⟩,⟨(R u113 Z2550 113),Z7819,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3713⟩,⟨⟨(R Z749 u16 16),(R Z5171 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1976,Z6442,Z1976,Z1976⟩,Z2830,Z4104⟩,⟨⟨(R u86 Z1077 86),(R (R (R Z5523 u23 23) u27 27) u87 87),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z2102,(R Z7053 u16 16),Z2102,Z2102⟩,(R u109 Z3141 109),Z4468⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4871 u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1503,(R Z5679 u27 27),Z1503,Z1503⟩,⟨(R u109 Z2363 109),(R Z7434 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3496⟩,⟨⟨(R u107 Z545 107),(R Z5071 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u107 Z1827 107),Z5862,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2604 113),Z3765⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z5227 u23 23) u87 87),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1996,Z6630,Z1996,Z1996⟩,(R u113 Z2934 113),(R Z4172 u78 78)⟩,⟨⟨Z1254,(R (R Z5541 u23 23) u87 87),Z1254,Z1254⟩,⟨(R u43 Z2210 43),Z7160,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u128 Z3196 128),(R Z4582 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4648,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1284,(R (R (R Z5546 u23 23) u87 87) u96 96),Z1284,Z1284⟩,⟨(R u43 Z2218 43),(R (R Z7180 u16 16) u74 74),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3211⟩,⟨⟨(R u1 Z200 1),(R Z4892 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1509,(R Z5700 u27 27),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7451 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3519⟩,⟨⟨(R u107 Z556 107),(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1850,Z6030,Z1850,Z1850⟩,Z2626,Z3813⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5233 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2021,Z6694,Z2021,Z2021⟩,Z2953,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4755 u72 72) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1316,(R (R (R Z5573 u23 23) u87 87) u120 120),Z1316,Z1316⟩,⟨(R u43 Z2243 43),(R (R Z7257 u30 30) u74 74),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u86 Z283 86),(R Z4933 u120 120),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1582,(R Z5753 u96 96),Z1582,Z1582⟩,⟨(R u49 Z2495 49),(R (R Z7688 u30 30) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3616⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z5125 u78 78),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1885 u108 108),(R Z6218 u74 74),(R Z1885 u108 108),(R Z1885 u108 108)⟩,(R u49 Z2700 49),Z3875⟩,⟨⟨(R u84 Z924 84),(R Z5270 u96 96),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z2049,Z6812,Z2049,Z2049⟩,Z2990,(R (R (R Z4373 u23 23) u27 27) u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z4814 u23 23) u27 27) u72 72) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1400,(R Z5609 u96 96),Z1400,Z1400⟩,⟨(R u109 Z2316 109),(R (R Z7311 u16 16) u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3392⟩,⟨⟨Z360,(R Z4994 u27 27),Z360,Z360⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5774 u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7774 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3671⟩,⟨⟨(R u109 Z664 109),(R (R Z5150 u78 78) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1955,Z6350,Z1955,Z1955⟩,(R u86 Z2770 86),(R (R Z4004 u27 27) u72 72)⟩,⟨⟨(R u84 Z1025 84),(R (R (R Z5509 u23 23) u27 27) u87 87),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2067,(R (R Z6923 u16 16) u30 30),Z2067,Z2067⟩,(R u128 (R u124 Z3083 124) 128),(R (R (R Z4408 u23 23) u87 87) u120 120)⟩⟩,⟨⟨⟨Z139,(R (R Z4847 u27 27) u72 72),Z139,Z139⟩,⟨(R Z1488 u30 30),(R Z5658 u27 27),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2333 45),(R (R Z7365 u16 16) u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3460⟩,⟨⟨Z475,(R Z5052 u120 120),Z475,Z475⟩,⟨Z1775,(R Z5819 u120 120),Z1775,Z1775⟩,(R u113 Z2557 113),Z3735⟩,⟨⟨Z758,(R (R Z5179 u78 78) u120 120),Z758,Z758⟩,⟨Z1984,(R Z6554 u92 92),Z1984,Z1984⟩,(R (R Z2838 u87 87) u120 120),(R (R (R Z4133 u23 23) u78 78) u87 87)⟩,⟨⟨(R u88 (R u86 Z1124 86) 88),(R (R (R (R Z5528 u23 23) u27 27) u87 87) u120 120),(R u88 (R u86 Z1124 86) 88),(R u88 (R u86 Z1124 86) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7062 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3151 109),(R Z4492 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4704,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1293,(R (R Z5551 u23 23) u87 87),Z1293,Z1293⟩,⟨(R u43 Z2224 43),(R (R Z7186 u16 16) u74 74),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z227 65),(R Z4910 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1515,(R (R Z5713 u96 96) u120 120),Z1515,Z1515⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7459 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3557⟩,⟨⟨Z565,(R (R (R Z5109 u23 23) u78 78) u87 87),Z565,Z565⟩,⟨Z1860,Z6072,Z1860,Z1860⟩,(R Z2651 u20 20),Z3829⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5243 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2026,(R Z6732 u16 16),Z2026,Z2026⟩,(R Z2968 u60 60),Z4204⟩⟩,⟨⟨⟨Z35,(R (R Z4760 u72 72) u78 78),Z35,Z35⟩,⟨Z1323,(R (R Z5579 u23 23) u87 87),Z1323,Z1323⟩,⟨(R u43 Z2249 43),(R Z7280 u74 74),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3318⟩,⟨⟨Z305,(R (R Z4968 u23 23) u87 87),Z305,Z305⟩,⟨Z1611,(R (R Z5757 u96 96) u120 120),Z1611,Z1611⟩,⟨(R u113 Z2507 113),(R Z7701 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R (R Z5130 u27 27) u78 78),(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,⟨Z1890,(R (R Z6258 u16 16) u30 30),Z1890,Z1890⟩,(R u113 Z2714 113),Z3879⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R Z5275 u96 96),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z2054,(R Z6849 u30 30),Z2054,Z2054⟩,(R u43 Z3011 43),(R (R Z4378 u23 23) u87 87)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4818 u23 23) u72 72) u87 87),Z88,Z88⟩,⟨(R Z1408 u92 92),(R Z5616 u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2321 109),(R Z7329 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3415⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5002 u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1731,(R (R Z5779 u96 96) u120 120),Z1731,Z1731⟩,⟨(R u49 Z2527 49),(R Z7782 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3680⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5155 u78 78) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1964,(R Z6414 u30 30),Z1964,Z1964⟩,Z2787,(R Z4052 u78 78)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5515 u23 23) u87 87),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z2077,(R Z6929 u16 16),Z2077,Z2077⟩,(R u45 Z3108 45),(R (R Z4420 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4860 u72 72) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1492,(R (R Z5664 u27 27) u96 96),Z1492,Z1492⟩,⟨(R u45 Z2337 45),(R Z7370 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3465⟩,⟨⟨Z484,(R Z5062 u78 78),Z484,Z484⟩,⟨Z1781,Z5837,Z1781,Z1781⟩,(R u49 Z2576 49),Z3758⟩,⟨⟨Z772,(R (R Z5189 u78 78) u120 120),Z772,Z772⟩,⟨Z1988,(R Z6578 u30 30),Z1988,Z1988⟩,Z2852,(R (R Z4142 u27 27) u78 78)⟩,⟨⟨(R u88 (R u86 Z1134 86) 88),(R (R Z5533 u23 23) u87 87),(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨Z2177,Z7076,Z2177,Z2177⟩,(R (R Z3180 u30 30) u64 64),(R Z4514 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4730,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1304,(R (R Z5561 u23 23) u87 87),Z1304,Z1304⟩,⟨(R u107 Z2234 107),(R Z7196 u74 74),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u65 Z237 65),(R Z4916 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1550 86),Z5731,(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7533 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3583⟩,⟨⟨Z581,(R (R (R Z5114 u23 23) u78 78) u87 87),Z581,Z581⟩,⟨Z1867,(R Z6106 u16 16),Z1867,Z1867⟩,(R u124 Z2668 124),Z3847⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R Z5251 u27 27),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z2035,(R Z6764 u16 16),Z2035,Z2035⟩,(R u124 Z2976 124),Z4229⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4767 u72 72) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R Z5586 u23 23) u87 87),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u45 Z2301 45),(R Z7296 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3325⟩,⟨⟨Z344,(R (R Z4972 u23 23) u87 87),Z344,Z344⟩,⟨(R Z1621 u96 96),(R Z5763 u96 96),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2511 113),(R (R Z7737 u30 30) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩,⟨⟨(R u45 Z628 45),(R (R Z5138 u78 78) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u109 Z1918 109),(R Z6278 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2725 113),Z3883⟩,⟨⟨(R u84 Z971 84),Z5284,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z2059,(R Z6853 u30 30),Z2059,Z2059⟩,(R u124 (R u107 Z3033 107) 124),(R (R Z4388 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4824 u23 23) u72 72) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1412,(R Z5639 u120 120),Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3434⟩,⟨⟨(R u1 Z414 1),(R Z5014 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1755,Z5791,Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R Z7788 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3708⟩,⟨⟨(R Z746 u16 16),(R Z5164 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1972,Z6430,Z1972,Z1972⟩,Z2801,(R Z4082 u96 96)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z5520 u23 23) u87 87),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R (R Z2099 u72 72) u120 120),Z7016,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,(R u109 Z3134 109),Z4465⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4866 u72 72) u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1497,(R (R Z5670 u27 27) u96 96),Z1497,Z1497⟩,⟨(R u109 Z2357 109),(R Z7386 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3491⟩,⟨⟨(R u43 Z519 43),(R Z5067 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u107 Z1815 107),(R Z5849 u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2591 49),Z3762⟩,⟨⟨Z776,(R (R Z5224 u23 23) u87 87),Z776,Z776⟩,⟨Z1993,(R Z6594 u30 30),Z1993,Z1993⟩,(R u49 Z2902 49),(R Z4166 u78 78)⟩,⟨⟨(R u86 Z1138 86),(R (R Z5537 u23 23) u87 87),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R (R Z2203 u74 74) u108 108),Z7146,(R (R Z2203 u74 74) u108 108),(R (R Z2203 u74 74) u108 108)⟩,(R u128 Z3185 128),(R Z4570 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4739 u27 27) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1309,(R (R Z5566 u23 23) u87 87),Z1309,Z1309⟩,⟨(R u107 Z2238 107),(R Z7246 u74 74),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3246 128)⟩,⟨⟨Z249,(R Z4925 u27 27),Z249,Z249⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z5743 u120 120),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u128 Z2481 128),(R Z7599 u30 30),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3609⟩,⟨⟨(R Z588 u16 16),(R Z5118 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1876,(R (R Z6172 u16 16) u74 74),Z1876,Z1876⟩,(R u49 Z2687 49),Z3866⟩,⟨⟨(R u86 (R u84 Z920 84) 86),(R Z5264 u120 120),(R u86 (R u84 Z920 84) 86),(R u86 (R u84 Z920 84) 86)⟩,⟨Z2044,(R Z6775 u16 16),Z2044,Z2044⟩,(R u124 Z2985 124),(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4775 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z5597 u27 27),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 Z2312 45),(R Z7301 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3357⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4977 u23 23) u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z5768 u96 96),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R Z7770 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3654⟩,⟨⟨(R u109 Z657 109),(R Z5146 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u109 Z1931 109),(R Z6310 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2746,Z3906⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z5301,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z2063,Z6893,Z2063,Z2063⟩,(R u107 Z3042 107),(R (R Z4401 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4838 u27 27) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5649 u120 120),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2329,(R (R Z7360 u16 16) u92 92),Z2329,Z2329⟩,Z3454⟩,⟨⟨Z466,(R Z5020 u96 96),Z466,Z466⟩,⟨Z1770,(R Z5803 u120 120),Z1770,Z1770⟩,⟨(R u113 Z2551 113),Z7834,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3715⟩,⟨⟨Z751,(R Z5173 u78 78),Z751,Z751⟩,⟨Z1980,(R Z6494 u92 92),Z1980,Z1980⟩,(R Z2834 u120 120),(R Z4108 u120 120)⟩,⟨⟨(R u86 Z1078 86),(R (R (R Z5524 u23 23) u27 27) u87 87),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7058 u16 16) u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3143 109),(R Z4472 u27 27)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4874 u72 72),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1504,(R Z5682 u27 27),Z1504,Z1504⟩,⟨(R Z2381 u78 78),(R Z7435 u30 30),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3498⟩,⟨⟨(R u107 Z547 107),(R Z5072 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u107 Z1828 107),Z5903,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2612 113),Z3769⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R Z5228 u23 23) u87 87),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z2006,Z6638,Z2006,Z2006⟩,(R u113 Z2937 113),(R (R Z4176 u78 78) u120 120)⟩,⟨⟨(R Z1275 u27 27),(R (R (R Z5542 u23 23) u87 87) u96 96),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u43 Z2212 43),(R (R Z7173 u16 16) u74 74),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 Z3197 128),(R Z4584 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4676,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1286,(R (R (R (R Z5547 u23 23) u87 87) u96 96) u120 120),Z1286,Z1286⟩,⟨(R u43 Z2221 43),(R (R Z7182 u16 16) u74 74),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3229⟩,⟨⟨(R u1 Z206 1),(R (R Z4899 u72 72) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1510,(R Z5709 u96 96),Z1510,Z1510⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7453 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3521⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1853,Z6050,Z1853,Z1853⟩,Z2628,Z3823⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5234 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2022,(R Z6715 u16 16),Z2022,Z2022⟩,Z2963,(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4756 u27 27) u72 72) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1317,(R (R Z5575 u23 23) u87 87),Z1317,Z1317⟩,⟨(R u43 Z2244 43),(R (R Z7259 u30 30) u74 74),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u86 Z292 86),Z4936,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1588,(R Z5754 u96 96),Z1588,Z1588⟩,⟨(R u49 Z2496 49),(R Z7695 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3617⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),(R Z5126 u78 78),(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,⟨(R Z1887 u108 108),(R Z6242 u16 16),(R Z1887 u108 108),(R Z1887 u108 108)⟩,(R u113 Z2708 113),Z3876⟩,⟨⟨(R u86 Z926 86),(R Z5271 u96 96),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z2051,(R (R Z6839 u30 30) u92 92),Z2051,Z2051⟩,Z2991,(R (R (R Z4374 u23 23) u27 27) u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4815 u23 23) u72 72) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1403,(R Z5611 u96 96),Z1403,Z1403⟩,⟨(R u109 Z2317 109),(R Z7318 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3393⟩,⟨⟨Z366,(R Z4997 u27 27),Z366,Z366⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5775 u96 96) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7776 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3672⟩,⟨⟨(R Z665 u78 78),(R (R Z5151 u78 78) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1956,(R Z6366 u30 30),Z1956,Z1956⟩,(R u86 Z2779 86),(R (R Z4012 u72 72) u96 96)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z5510 u23 23) u87 87),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2068,(R Z6924 u16 16),Z2068,Z2068⟩,(R u128 (R u124 Z3089 124) 128),(R (R Z4414 u23 23) u87 87)⟩⟩,⟨⟨⟨Z141,(R (R Z4848 u27 27) u72 72),Z141,Z141⟩,⟨(R Z1489 u30 30),(R Z5661 u27 27),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2334 45),(R (R Z7366 u16 16) u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3462⟩,⟨⟨Z477,(R (R (R Z5059 u23 23) u78 78) u87 87),Z477,Z477⟩,⟨Z1776,(R Z5828 u120 120),Z1776,Z1776⟩,(R u113 Z2558 113),Z3739⟩,⟨⟨Z761,(R Z5181 u78 78),Z761,Z761⟩,⟨Z1985,(R Z6562 u92 92),Z1985,Z1985⟩,Z2841,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨(R u88 (R u86 Z1125 86) 88),(R (R (R Z5530 u23 23) u27 27) u87 87),(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,⟨Z2155,(R Z7064 u16 16),Z2155,Z2155⟩,Z3153,(R Z4496 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1299,(R (R Z5553 u23 23) u87 87),Z1299,Z1299⟩,⟨(R u43 Z2225 43),(R Z7191 u74 74),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u65 Z231 65),(R Z4913 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1516,(R Z5715 u96 96),Z1516,Z1516⟩,⟨Z2435,Z7462,Z2435,Z2435⟩,Z3561⟩,⟨⟨Z568,(R (R (R Z5110 u23 23) u78 78) u87 87),Z568,Z568⟩,⟨Z1862,Z6074,Z1862,Z1862⟩,(R (R Z2652 u20 20) u60 60),Z3830⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5247 u27 27),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2028,Z6740,Z2028,Z2028⟩,(R Z2970 u60 60),(R Z4206 u27 27)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4761 u72 72) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1327,(R (R Z5580 u23 23) u87 87),Z1327,Z1327⟩,⟨(R u43 Z2251 43),(R Z7281 u74 74),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3321⟩,⟨⟨Z309,(R (R (R Z4969 u23 23) u87 87) u96 96),Z309,Z309⟩,⟨Z1614,(R Z5759 u96 96),Z1614,Z1614⟩,⟨(R u113 Z2508 113),(R (R Z7733 u30 30) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3632⟩,⟨⟨Z618,(R (R Z5131 u27 27) u78 78),Z618,Z618⟩,⟨(R u45 Z1892 45),(R (R Z6260 u16 16) u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2718 113),Z3880⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5276 u96 96),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z2056,(R Z6850 u30 30),Z2056,Z2056⟩,(R u43 Z3016 43),(R (R Z4380 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4820 u23 23) u72 72) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1409 u92 92),Z5624,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2322 109),(R Z7330 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3417⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5011,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1742,(R (R Z5784 u96 96) u120 120),Z1742,Z1742⟩,⟨(R u49 Z2528 49),(R Z7783 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3683⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5156 u78 78) u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1965,Z6420,Z1965,Z1965⟩,Z2789,Z4056⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R (R Z5516 u23 23) u87 87),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z2080,(R Z7003 u30 30),Z2080,Z2080⟩,(R u45 Z3113 45),(R Z4424 u27 27)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4861 u72 72) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1493,(R (R Z5665 u27 27) u96 96),Z1493,Z1493⟩,⟨(R u45 Z2338 45),(R Z7371 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3467⟩,⟨⟨Z485,(R Z5064 u78 78),Z485,Z485⟩,⟨Z1782,(R Z5839 u120 120),Z1782,Z1782⟩,(R u49 Z2579 49),Z3759⟩,⟨⟨Z773,(R Z5192 u78 78),Z773,Z773⟩,⟨Z1990,(R Z6582 u30 30),Z1990,Z1990⟩,(R (R Z2864 u24 24) u64 64),(R (R Z4144 u27 27) u78 78)⟩,⟨⟨(R u88 (R u86 Z1135 86) 88),(R (R Z5534 u23 23) u87 87),(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨Z2178,Z7101,Z2178,Z2178⟩,(R (R Z3181 u30 30) u64 64),Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4732,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1305,(R (R (R Z5562 u23 23) u87 87) u120 120),Z1305,Z1305⟩,⟨(R u107 Z2235 107),(R Z7200 u74 74),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u65 Z239 65),(R Z4919 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1552,(R Z5739 u120 120),Z1552,Z1552⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7535 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3589⟩,⟨⟨Z585,(R (R Z5115 u27 27) u78 78),Z585,Z585⟩,⟨Z1869,(R Z6108 u16 16),Z1869,Z1869⟩,(R u124 (R u84 Z2669 84) 124),Z3849⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5256 u27 27),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z2038,(R (R Z6769 u16 16) u92 92),Z2038,Z2038⟩,Z2979,Z4231⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4770 u23 23) u72 72) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1355 u92 92),(R Z5587 u27 27),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2309 45),(R (R Z7297 u16 16) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3327⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4973 u23 23) u87 87),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R Z1622 u87 87) u96 96),(R (R Z5764 u96 96) u120 120),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u113 Z2512 113),(R (R Z7739 u30 30) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩,⟨⟨(R u45 Z631 45),(R Z5139 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u109 Z1924 109),(R Z6282 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2726 113),Z3884⟩,⟨⟨(R u84 Z972 84),(R Z5288 u120 120),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z2060,Z6857,Z2060,Z2060⟩,(R u124 (R u107 Z3035 107) 124),(R (R Z4392 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4825 u23 23) u72 72) u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1425,Z5641,Z1425,Z1425⟩,⟨(R u109 Z2326 109),(R (R Z7354 u16 16) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3439⟩,⟨⟨(R u65 Z446 65),(R Z5015 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1756,(R Z5792 u120 120),Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R Z7791 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3710⟩,⟨⟨(R Z747 u16 16),(R Z5167 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1973,Z6434,Z1973,Z1973⟩,Z2804,Z4092⟩,⟨⟨(R Z1068 u23 23),(R (R (R Z5521 u23 23) u27 27) u87 87),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R (R Z2100 u72 72) u120 120),Z7024,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,(R u109 Z3137 109),Z4466⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4867 u72 72) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1498,(R (R Z5671 u27 27) u96 96),Z1498,Z1498⟩,⟨(R u109 Z2360 109),(R Z7389 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3493⟩,⟨⟨(R u43 Z521 43),(R Z5068 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u107 Z1818 107),Z5856,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2602 113),Z3763⟩,⟨⟨Z810,(R (R (R Z5225 u23 23) u87 87) u96 96),Z810,Z810⟩,⟨Z1994,Z6616,Z1994,Z1994⟩,(R u113 Z2924 113),(R Z4168 u78 78)⟩,⟨⟨(R u86 Z1141 86),(R (R (R Z5538 u23 23) u87 87) u120 120),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R (R Z2204 u74 74) u108 108),Z7158,(R (R Z2204 u74 74) u108 108),(R (R Z2204 u74 74) u108 108)⟩,(R u128 Z3188 128),(R (R Z4574 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4741 u72 72) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1310,(R (R Z5567 u23 23) u87 87),Z1310,Z1310⟩,⟨(R u107 Z2239 107),(R (R (R Z7248 u30 30) u74 74) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3263⟩,⟨⟨Z262,Z4926,Z262,Z262⟩,⟨Z1572,Z5745,Z1572,Z1572⟩,⟨(R Z2483 u108 108),(R Z7601 u30 30),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3613⟩,⟨⟨(R Z590 u16 16),(R Z5119 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1879,(R Z6182 u74 74),Z1879,Z1879⟩,(R u49 Z2688 49),Z3868⟩,⟨⟨(R u86 (R u84 Z921 84) 86),Z5267,(R u86 (R u84 Z921 84) 86),(R u86 (R u84 Z921 84) 86)⟩,⟨Z2046,(R Z6776 u16 16),Z2046,Z2046⟩,(R u124 Z2986 124),Z4246⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4780 u72 72) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1397,(R Z5598 u96 96),Z1397,Z1397⟩,⟨(R u109 Z2313 109),(R Z7304 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3372⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4978 u23 23) u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z5769 u96 96),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7771 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3656⟩,⟨⟨(R u109 Z659 109),(R Z5147 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1939,(R Z6314 u30 30),Z1939,Z1939⟩,Z2748,(R Z3926 u27 27)⟩,⟨⟨(R u84 Z1018 84),Z5302,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2064,Z6895,Z2064,Z2064⟩,(R u107 Z3044 107),(R (R Z4402 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4839 u27 27) u72 72) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1466,Z5652,Z1466,Z1466⟩,⟨(R u45 Z2330 45),(R (R Z7362 u16 16) u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3455⟩,⟨⟨Z470,(R Z5043 u120 120),Z470,Z470⟩,⟨Z1771,(R Z5807 u120 120),Z1771,Z1771⟩,(R u113 Z2553 113),Z3721⟩,⟨⟨Z752,(R Z5176 u78 78),Z752,Z752⟩,⟨Z1981,(R Z6498 u30 30),Z1981,Z1981⟩,(R (R Z2835 u87 87) u120 120),Z4116⟩,⟨⟨(R Z1094 u87 87),(R (R (R Z5525 u23 23) u27 27) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7059 u16 16) u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3145 109),(R (R Z4474 u27 27) u96 96)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4876 u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1505,(R Z5686 u27 27),Z1505,Z1505⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7442,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3500⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1833,(R Z5966 u16 16),Z1833,Z1833⟩,(R u113 Z2613 113),Z3773⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R (R Z5229 u23 23) u87 87),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z2017,Z6657,Z2017,Z2017⟩,Z2942,(R Z4181 u78 78)⟩,⟨⟨(R Z1278 u27 27),(R (R (R Z5543 u23 23) u87 87) u96 96),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2213 43),(R (R Z7177 u16 16) u74 74),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 Z3200 128),(R Z4588 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4680 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1287,(R (R (R Z5549 u23 23) u87 87) u96 96),Z1287,Z1287⟩,⟨(R u43 Z2222 43),(R (R Z7184 u16 16) u74 74),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z221 65),(R Z4904 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1513,(R Z5710 u96 96),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7455 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3524⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1856,(R Z6066 u30 30),Z1856,Z1856⟩,Z2640,Z3826⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5235 u27 27),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2023,Z6723,Z2023,Z2023⟩,Z2964,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4757 u72 72) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1321,(R (R Z5576 u23 23) u87 87),Z1321,Z1321⟩,⟨(R u43 Z2246 43),(R (R Z7261 u30 30) u74 74),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4966 u23 23) u87 87),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5755 u96 96),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u49 Z2505 49),(R Z7697 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3618⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),(R (R Z5127 u27 27) u78 78),(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,⟨(R Z1888 u108 108),(R Z6250 u16 16),(R Z1888 u108 108),(R Z1888 u108 108)⟩,(R u113 Z2712 113),Z3877⟩,⟨⟨Z936,(R Z5272 u96 96),Z936,Z936⟩,⟨Z2052,(R Z6840 u92 92),Z2052,Z2052⟩,Z2997,(R (R (R Z4375 u23 23) u27 27) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4816 u23 23) u72 72) u87 87) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1404,(R Z5612 u96 96),Z1404,Z1404⟩,⟨(R u109 Z2319 109),(R (R Z7322 u16 16) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3395⟩,⟨⟨(R Z375 u16 16),(R Z5000 u27 27),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5777 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7777 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3675⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5152 u78 78) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1959,Z6406,Z1959,Z1959⟩,(R u86 Z2780 86),(R Z4048 u72 72)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R (R Z5511 u23 23) u87 87) u96 96),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2069,(R Z6925 u16 16),Z2069,Z2069⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z4416 u23 23) u87 87)⟩⟩,⟨⟨⟨Z159,(R (R Z4849 u72 72) u96 96),Z159,Z159⟩,⟨(R Z1490 u30 30),(R Z5662 u27 27),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2335 45),(R (R Z7367 u16 16) u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3463⟩,⟨⟨Z478,(R Z5060 u78 78),Z478,Z478⟩,⟨Z1779,(R Z5833 u120 120),Z1779,Z1779⟩,Z2574,Z3741⟩,⟨⟨Z764,(R Z5182 u78 78),Z764,Z764⟩,⟨Z1986,(R Z6572 u30 30),Z1986,Z1986⟩,Z2843,(R (R (R Z4135 u23 23) u78 78) u87 87)⟩,⟨⟨(R u88 (R u86 Z1132 86) 88),(R (R (R Z5531 u23 23) u27 27) u87 87),(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨Z2175,(R Z7065 u16 16),Z2175,Z2175⟩,Z3158,(R Z4508 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4716 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1301,(R (R Z5558 u23 23) u87 87),Z1301,Z1301⟩,⟨(R u107 Z2232 107),(R (R Z7192 u74 74) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3237⟩,⟨⟨(R u65 Z232 65),(R Z4914 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1517,(R Z5716 u96 96),Z1517,Z1517⟩,⟨(R Z2457 u16 16),Z7476,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3581⟩,⟨⟨Z573,(R (R (R (R Z5111 u23 23) u78 78) u87 87) u120 120),Z573,Z573⟩,⟨Z1863,Z6078,Z1863,Z1863⟩,(R u124 Z2662 124),Z3831⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5248 u27 27) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2029,(R (R Z6748 u16 16) u74 74),Z2029,Z2029⟩,(R u124 Z2973 124),(R Z4208 u27 27)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4763 u72 72) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1340,(R (R (R Z5582 u23 23) u87 87) u120 120),Z1340,Z1340⟩,⟨(R u45 Z2299 45),(R Z7293 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3322⟩,⟨⟨(R Z323 u23 23),(R (R Z4970 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1617,(R Z5760 u96 96),Z1617,Z1617⟩,⟨(R u113 Z2509 113),(R (R Z7735 u30 30) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3635⟩,⟨⟨(R u45 Z622 45),(R (R Z5133 u27 27) u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u45 Z1904 45),(R Z6264 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2719 113),Z3881⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5281 u120 120),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z2057,(R Z6851 u30 30),Z2057,Z2057⟩,(R u124 (R u107 Z3028 107) 124),(R (R (R Z4382 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4821 u23 23) u72 72) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1410 u92 92),Z5631,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2323 109),(R (R Z7343 u16 16) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3432⟩,⟨⟨Z406,(R Z5012 u96 96),Z406,Z406⟩,⟨Z1743,(R (R Z5785 u96 96) u120 120),Z1743,Z1743⟩,⟨(R u49 Z2529 49),(R Z7784 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3684⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5160 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1967,Z6422,Z1967,Z1967⟩,Z2792,(R (R Z4068 u23 23) u87 87)⟩,⟨⟨Z1042,(R (R (R Z5517 u23 23) u87 87) u120 120),Z1042,Z1042⟩,⟨Z2086,(R Z7005 u30 30),Z2086,Z2086⟩,(R u45 Z3115 45),Z4452⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4863 u72 72) u96 96),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1495,(R (R Z5666 u27 27) u96 96),Z1495,Z1495⟩,⟨(R u45 Z2339 45),(R Z7373 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3488⟩,⟨⟨Z512,(R Z5065 u78 78),Z512,Z512⟩,⟨Z1784,(R Z5843 u120 120),Z1784,Z1784⟩,(R u49 Z2588 49),Z3760⟩,⟨⟨Z774,(R (R Z5222 u23 23) u87 87),Z774,Z774⟩,⟨Z1991,(R Z6586 u30 30),Z1991,Z1991⟩,(R (R Z2865 u24 24) u64 64),(R Z4157 u78 78)⟩,⟨⟨(R u88 (R u86 Z1136 86) 88),(R (R Z5535 u23 23) u87 87),(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,⟨Z2198,(R Z7139 u30 30),Z2198,Z2198⟩,(R (R Z3182 u30 30) u64 64),(R Z4554 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4733 u72 72) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1306,(R (R Z5564 u23 23) u87 87),Z1306,Z1306⟩,⟨(R u107 Z2236 107),(R (R Z7238 u74 74) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u128 Z3242 128)⟩,⟨⟨Z244,(R Z4920 u78 78),Z244,Z244⟩,⟨(R u86 Z1554 86),Z5741,(R u86 Z1554 86),(R u86 Z1554 86)⟩,⟨(R u128 Z2475 128),Z7540,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3591⟩,⟨⟨(R Z586 u16 16),(R Z5116 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1873,Z6118,Z1873,Z1873⟩,(R u124 (R u84 Z2674 84) 124),Z3854⟩,⟨⟨(R Z907 u20 20),(R Z5257 u27 27),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2041,(R (R Z6770 u16 16) u30 30),Z2041,Z2041⟩,(R u124 Z2983 124),Z4232⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4771 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z5590 u27 27),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 Z2310 45),(R (R Z7298 u16 16) u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3328⟩,⟨⟨(R Z348 u72 72),(R (R Z4974 u23 23) u87 87),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5766 u96 96),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2513 113),(R Z7742 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3652⟩,⟨⟨(R u45 Z633 45),(R Z5140 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u109 Z1925 109),Z6298,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2731,Z3885⟩,⟨⟨Z982,Z5291,Z982,Z982⟩,⟨Z2061,Z6870,Z2061,Z2061⟩,(R u107 Z3037 107),(R (R Z4396 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4826 u27 27) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1436 u27 27) u60 60),Z5642,(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,⟨(R u109 Z2327 109),(R (R Z7356 u16 16) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3451⟩,⟨⟨(R u65 Z449 65),(R (R Z5017 u96 96) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1768,Z5795,Z1768,Z1768⟩,⟨(R u113 Z2549 113),Z7803,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3712⟩,⟨⟨(R Z748 u16 16),(R Z5170 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1975,Z6438,Z1975,Z1975⟩,Z2827,Z4100⟩,⟨⟨(R u86 Z1076 86),(R (R (R (R Z5522 u23 23) u27 27) u87 87) u96 96),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨(R (R Z2101 u72 72) u120 120),(R (R Z7037 u16 16) u74 74),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,(R u109 Z3139 109),Z4467⟩⟩,⟨⟨⟨Z182,(R Z4868 u72 72),Z182,Z182⟩,⟨Z1499,(R Z5678 u27 27),Z1499,Z1499⟩,⟨(R u109 Z2361 109),(R Z7393 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3495⟩,⟨⟨(R u107 Z542 107),(R (R Z5069 u78 78) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u107 Z1819 107),(R Z5859 u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2603 113),Z3764⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R (R Z5226 u23 23) u87 87),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1995,Z6620,Z1995,Z1995⟩,(R u113 Z2928 113),(R Z4170 u78 78)⟩,⟨⟨(R u86 Z1146 86),(R (R Z5540 u23 23) u87 87),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R (R Z2205 u74 74) u108 108),Z7159,(R (R Z2205 u74 74) u108 108),(R (R Z2205 u74 74) u108 108)⟩,(R u128 Z3195 128),(R (R Z4576 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4751 u72 72) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1311,(R (R Z5570 u23 23) u87 87),Z1311,Z1311⟩,⟨(R u107 Z2240 107),(R (R Z7251 u74 74) u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R Z270 u22 22),(R Z4927 u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1575,Z5746,Z1575,Z1575⟩,⟨(R u49 Z2490 49),Z7606,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3614⟩,⟨⟨(R Z591 u16 16),(R Z5120 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1882,(R (R Z6198 u30 30) u74 74),Z1882,Z1882⟩,(R u49 Z2693 49),Z3873⟩,⟨⟨(R u86 (R u84 Z922 84) 86),(R Z5268 u96 96),(R u86 (R u84 Z922 84) 86),(R u86 (R u84 Z922 84) 86)⟩,⟨Z2047,(R Z6777 u16 16),Z2047,Z2047⟩,(R u124 Z2987 124),Z4248⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4782 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1398,Z5606,Z1398,Z1398⟩,⟨(R u109 Z2314 109),(R Z7305 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3375⟩,⟨⟨Z354,(R Z4981 u96 96),Z354,Z354⟩,⟨Z1678,(R (R Z5770 u96 96) u120 120),Z1678,Z1678⟩,⟨(R u113 Z2517 113),(R Z7772 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3665⟩,⟨⟨(R u109 Z660 109),(R (R Z5148 u78 78) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1943,Z6320,Z1943,Z1943⟩,(R Z2757 u22 22),(R Z3976 u72 72)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z5306,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z2065,Z6898,Z2065,Z2065⟩,(R u107 Z3045 107),(R (R Z4403 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4841 u27 27) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1477,(R (R Z5653 u27 27) u96 96),Z1477,Z1477⟩,⟨(R u45 Z2331 45),(R (R Z7363 u16 16) u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3456⟩,⟨⟨Z471,Z5045,Z471,Z471⟩,⟨Z1772,(R Z5813 u120 120),Z1772,Z1772⟩,(R u113 Z2554 113),Z3722⟩,⟨⟨Z753,(R Z5177 u78 78),Z753,Z753⟩,⟨Z1982,Z6518,Z1982,Z1982⟩,(R (R Z2836 u87 87) u120 120),Z4120⟩,⟨⟨(R u88 (R u86 Z1122 86) 88),(R (R (R Z5526 u23 23) u27 27) u87 87),(R u88 (R u86 Z1122 86) 88),(R u88 (R u86 Z1122 86) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7060 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3147 109),(R Z4480 u27 27)⟩⟩,⟨⟨⟨Z194,(R (R Z4879 u72 72) u120 120),Z194,Z194⟩,⟨Z1506,(R Z5693 u27 27),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7444 u30 30) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3501⟩,⟨⟨(R u107 Z551 107),(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1837,Z5978,Z1837,Z1837⟩,(R u113 Z2614 113),Z3800⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R (R Z5230 u23 23) u87 87),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z2018,Z6658,Z2018,Z2018⟩,Z2946,(R Z4182 u78 78)⟩,⟨⟨Z1281,(R (R (R Z5544 u23 23) u87 87) u96 96),Z1281,Z1281⟩,⟨(R u43 Z2214 43),(R (R (R Z7178 u16 16) u74 74) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3202,Z4618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22628 ok22628)
