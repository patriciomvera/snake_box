import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s36050 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 8707691956389057855526) (lf 57349)) (node (lf 12819243179) (lf 1080956277062172696) (lf 12819243179) (lf 12819243179)) (node (lf 1679437) (lf 954857687056285740) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 140751649718314) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 109962438189188) (lf 3408241) (lf 1062950678941237304) (lf 109962438189188)) (node (lf 101717107957911) (lf 112158508154904) (lf 101717107957911) (lf 101717107957911)) (node (lf 974937) (lf 14228095060) (lf 974937) (lf 974937)) (node (lf 141303419314385) (lf 74770817384456) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10330573028832560988168) (lf 878301994170105896) (lf 8781713129760258621496) (lf 10330573028832560988168)) (node (lf 11658900736126696767532) (lf 8264979101420431556638) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1843423) (lf 8855364999165921312826) (lf 1843423) (lf 1843423)) (node (lf 68727732019261) (lf 738668408241160206) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31338833158153) (lf 927848738104918074) (lf 1153055660864077932) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 8855301938875533361192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 1144037459111116896) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 936839992964333604) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3342667) (lf 140751448358950) (lf 1597579)) (node (lf 16040386703) (lf 13690830872) (lf 16040386703) (lf 16040386703)) (node (lf 1062963875027697860) (lf 123157516910646) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856929871) (lf 17181597872) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1171471) (lf 3449251) (lf 114362364067908) (lf 1171471)) (node (lf 9076653868811560468630) (lf 8322482200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 8264979114614571089974) (lf 1728663) (lf 1728663)) (node (lf 9224480056519836713138) (lf 1153012773199069192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 999903581552427150) (lf 1144008871808172067) (lf 140750642249788) (lf 999903581552427150)) (node (lf 11732696719620923932726) (lf 9371846796239801221150) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 942181) (lf 1144016568390221882) (lf 942181) (lf 942181)) (node (lf 141304358985919) (lf 114358739238926) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 128104984289445) (lf 105564056027200) (lf 128104984289445) (lf 128104984289445)) (node (lf 98531217785703672605851654) (lf 9371873823335123632168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820840) (lf 950352989393338382) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195173) (lf 882802294994272292) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3490135) (lf 7010591503803715354666) (lf 1105927)) (node (lf 132504104607917) (lf 100063611633688) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092016033906830) (lf 112163071557696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114734831) (lf 17180549180) (lf 17114734831) (lf 17114734831))) (node (node (lf 2228232) (lf 3506559) (lf 7010591508201761865778) (lf 2228232)) (node (lf 105565532897448) (lf 6715389548831227346974) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120901705) (lf 8855364996966898057270) (lf 8120901705) (lf 8120901705)) (node (lf 8121147507) (lf 7010591485112017682440) (lf 8121147507) (lf 8121147507))) (node (node (lf 88255274378863047984037892) (lf 13691805772) (lf 8707746012778725933118) (lf 88255274378863047984037892)) (node (lf 140200551833759) (lf 9372026940224896368670) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925283) (lf 105561438748736) (lf 1925283) (lf 1925283)) (node (lf 141304291655872) (lf 1153055654555844622) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 10994736881380184383522) (lf 1080980471888609364) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 12101532535098123517960) (lf 123156845821996) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1925227) (lf 950363985986175012) (lf 1925227) (lf 1925227)) (node (lf 3391789) (lf 1044925280483246116) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3228003) (lf 8707746001783609655338) (lf 1122313)) (node (lf 1499191) (lf 1008911876090232856) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 113263388508236) (lf 696403) (lf 696403)) (node (lf 202317723697256) (lf 17181573215) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 2080579607) (lf 10939760664) (lf 140749836877880) (lf 2080579607)) (node (lf 34638576050203) (lf 123155906297886) (lf 34638576050203) (lf 34638576050203)) (node (lf 1827019) (lf 864793391358541882) (lf 1827019) (lf 1827019)) (node (lf 113643491687329514818043960) (lf 936853185225015304) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12282306727) (lf 1597564) (lf 1153049061109858372) (lf 12282306727)) (node (lf 17248559289) (lf 139649252048936) (lf 17248559289) (lf 17248559289)) (node (lf 16443580645) (lf 112158508515404) (lf 16443580645) (lf 16443580645)) (node (lf 3449251) (lf 127550328635412) (lf 3449251) (lf 3449251))) (node (node (lf 59927477723173) (lf 864777994168942616) (lf 59927477723173) (lf 59927477723173)) (node (lf 7969930299079227113608) (lf 8855274919476792344620) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9224444023324234301610) (lf 1062940778772979750) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391803) (lf 8781713118765142343716) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 114360349851686) (lf 548883)) (node (lf 11879637135) (lf 11543085080) (lf 11879637135) (lf 11879637135)) (node (lf 1495245658989871172) (lf 1008900882853265452) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 130307900154029) (lf 14966718524) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171595) (lf 3506545) (lf 107763951239228) (lf 1171595)) (node (lf 135802505339063) (lf 113257751363608) (lf 135802505339063) (lf 135802505339063)) (node (lf 679959) (lf 15033401440) (lf 679959) (lf 679959)) (node (lf 9445818464107210014896) (lf 792723703497785352) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3959676955) (lf 927833893154439208) (lf 1153055657374416952) (lf 3959676955)) (node (lf 1564735) (lf 9371783745845017919518) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 8855392020763685584954) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347516) (lf 8707610878401625505806) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 97318121824421) (lf 107214866939962) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377215173) (lf 7822320299542938452008) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 139646433460344) (lf 16577847527) (lf 16577847527)) (node (lf 3408153) (lf 792727003911766052) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3539277) (lf 96768432242730) (lf 1409359877)) (node (lf 1071953479747289230) (lf 16107044888) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12322920488879339945998) (lf 139650191573046) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 69826438324303) (lf 855785089840693304) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9961593097067773902854) (lf 3187075) (lf 129756332163180) (lf 9961593097067773902854)) (node (lf 66524816023607) (lf 6715371534432717832222) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 9371783759039157452854) (lf 2023623) (lf 2023623)) (node (lf 68727597867109) (lf 936842190108573704) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 15033958558) (lf 12215148598) (lf 134154378182716) (lf 15033958558)) (node (lf 12953575607) (lf 918821193724297246) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 7600977398250670227520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204578889967) (lf 140747018305550) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 101716705222793) (lf 954873085252239432) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503843527) (lf 1008898683830009896) (lf 15503843527) (lf 15503843527)) (node (lf 132506789404841) (lf 116009885581332) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326245) (lf 1098975077108449316) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 855777391849996330) (lf 2617368583)) (node (lf 11289668611578869858322) (lf 900822184887795736) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123709085573321) (lf 131954281152576) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040943823) (lf 1044951124778221630) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422724115) (lf 107213926793240) (lf 1062947375842558002) (lf 3422724115)) (node (lf 105565532897448) (lf 7822194193255813709854) (lf 105565532897448) (lf 105565532897448)) (node (lf 14564368585) (lf 954863184882860086) (lf 14564368585) (lf 14564368585)) (node (lf 8523800631) (lf 8707691939896383438856) (lf 8523800631) (lf 8523800631))) (node (node (lf 125905692598437) (lf 14228414548) (lf 1071971073275052094) (lf 125905692598437)) (node (lf 35738356260921) (lf 7084324435803647606824) (lf 35738356260921) (lf 35738356260921)) (node (lf 8929278100447367282850) (lf 927851482454802504) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 91263491948564) (lf 3162371) (lf 3162371))) (node (node (lf 12550774955) (lf 1080987068958376032) (lf 12550774955) (lf 12550774955)) (node (lf 128107132035271) (lf 139649520484396) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960523) (lf 1044957720103157796) (lf 7449960523) (lf 7449960523)) (node (lf 3162419) (lf 936853187104063524) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4899020805) (lf 3211625) (lf 140751448391722) (lf 4899020805)) (node (lf 34638441930775) (lf 918844280247222296) (lf 34638441930775) (lf 34638441930775)) (node (lf 1728707) (lf 13691191372) (lf 1728707) (lf 1728707)) (node (lf 132507192107185) (lf 1099005866588143720) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3691241495) (lf 774706000279396382) (lf 8781505964177399201848) (lf 3691241495)) (node (lf 138001528610987) (lf 139648580960286) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056395) (lf 8265042167208377647162) (lf 2056395) (lf 2056395)) (node (lf 8523849851) (lf 1153029265873731592) (lf 8523849851) (lf 8523849851))) (node (node (lf 127005875314855) (lf 17047249022) (lf 1062977069367787624) (lf 127005875314855)) (node (lf 581699) (lf 819747499480105000) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1008919574550937678) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 140750239547412) (lf 3293449) (lf 3293449))) (node (node (lf 97318390292645) (lf 86869471903768) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443753096) (lf 7822320301741961707564) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792478797) (lf 116010289283114) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244349) (lf 765703200144965670) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1098969576328626214) (lf 1204357)) (node (lf 16040468623) (lf 954857684640038936) (lf 16040468623) (lf 16040468623)) (node (lf 1495254456089550916) (lf 94566322470956) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 1080994218402152652) (lf 14161674416) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13624270987) (lf 3178869) (lf 130853695766588) (lf 13624270987)) (node (lf 135802505322675) (lf 1080980466318344216) (lf 135802505322675) (lf 135802505322675)) (node (lf 103367511432038938879508502) (lf 139654083887216) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8255348851) (lf 8560027915313891016712) (lf 8255348851) (lf 8255348851))) (node (node (lf 34636696838159) (lf 11543085091) (lf 1062953972912341052) (lf 34636696838159)) (node (lf 35738356211743) (lf 7822284265248361283614) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556818524) (lf 1008908579166224442) (lf 193520556818524) (lf 193520556818524)) (node (lf 2089087) (lf 96766553194510) (lf 2089087) (lf 2089087))) (node (node (lf 101716705222823) (lf 107214866972730) (lf 101716705222823) (lf 101716705222823)) (node (lf 7822338331541218279556) (lf 9371846801737359360040) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266164902) (lf 828737103797354504) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522841) (lf 936842191987621924) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 1044931881982558250) (lf 4630683653)) (node (lf 11879686313) (lf 837769590141796376) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300559) (lf 113262180548666) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503584176538450182222) (lf 140749837066296) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 13892706439) (lf 3416479) (lf 1062977067220303976) (lf 13892706439)) (node (lf 35737953443865) (lf 7527028273677414498334) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777753) (lf 9371810780636921724982) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781798484) (lf 96766150541320) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 417827) (lf 12483584058) (lf 1099005860212703292) (lf 417827)) (node (lf 12819325111) (lf 9371873817837565493278) (lf 12819325111) (lf 12819325111)) (node (lf 1876163) (lf 9371864829330008408128) (lf 1876163) (lf 1876163)) (node (lf 9445881521099197104318) (lf 8707745986390446866446) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6789194545579406164104) (lf 109964250021960) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 1144006672785571880) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474212521) (lf 1004393987374891044) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260711) (lf 936849888569131044) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 1062942977796046890) (lf 11208302727)) (node (lf 102816619585683) (lf 1008908577555300376) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178579145) (lf 112163608428616) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718415) (lf 140751649882174) (lf 17114718415) (lf 17114718415))) (node (node (lf 46730922074131) (lf 1597464) (lf 140751448457266) (lf 46730922074131)) (node (lf 34638710399019) (lf 9371720695450234617886) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007709) (lf 100063880609846) (lf 1007709) (lf 1007709)) (node (lf 17114783927) (lf 855758700152324104) (lf 17114783927) (lf 17114783927))) (node (node (lf 1026913085091496068) (lf 15033720928) (lf 8781713133058793504830) (lf 1026913085091496068)) (node (lf 175926223011896) (lf 109962437656616) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047258181) (lf 1144024264971583560) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 114360618139668) (lf 3227907) (lf 3227907))) (node (node (lf 129205167038635) (lf 131954482577520) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455598217) (lf 819749698234925100) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 140752454975524) (lf 16846266603) (lf 16846266603)) (node (lf 3309875) (lf 8707745998485074772004) (lf 3309875) (lf 3309875)))) (node (node (node (lf 40134926082057) (lf 3178861) (lf 1153051258388316202) (lf 40134926082057)) (node (lf 34638307680295) (lf 1080973869248479256) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 123159127523406) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363505) (lf 140753327874156) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12282224791) (lf 10603749406) (lf 8707746009480191049784) (lf 12282224791)) (node (lf 137451705688234) (lf 819742001653530654) (lf 137451705688234) (lf 137451705688234)) (node (lf 8389402717) (lf 9371846811632964010042) (lf 8389402717) (lf 8389402717)) (node (lf 8523833459) (lf 1098992667415445512) (lf 8523833459) (lf 8523833459))) (node (node (lf 8486322021408760414342) (lf 954870335600754742) (lf 140753327751276) (lf 8486322021408760414342)) (node (lf 1663171) (lf 8264979106917989695528) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1144027563506499662) (lf 15369543845) (lf 15369543845)) (node (lf 3440913) (lf 129756331606036) (lf 3440913) (lf 3440913))) (node (node (lf 130303739125925) (lf 819747494782369816) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181295691) (lf 9371846803936382615596) (lf 7181295691) (lf 7181295691)) (node (lf 68727060930637) (lf 116009885728810) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244351) (lf 96768163807270) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 1153025969352065062) (lf 1204359)) (node (lf 12819193999) (lf 12214255640) (lf 12819193999) (lf 12819193999)) (node (lf 130306155323589) (lf 109963377180726) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 129756533489772) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1417349) (lf 3252619) (lf 1044939578966605886) (lf 1417349)) (node (lf 9076653869361651925158) (lf 123153624596504) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023641) (lf 7084387493895012302902) (lf 2023641) (lf 2023641)) (node (lf 16846332147) (lf 747672308961034248) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960982613777367054) (lf 1008900880973791267) (lf 1044942872669356092) (lf 10551960982613777367054)) (node (lf 69823216705591) (lf 9371810767442782191646) (lf 69823216705591) (lf 69823216705591)) (node (lf 17248821457) (lf 1080966173472718906) (lf 17248821457) (lf 17248821457)) (node (lf 14093884494345342271550) (lf 140749300678670) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 128105521160359) (lf 954870336271843392) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 918826691282436136) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 116012436488200) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473695) (lf 1153014974101405732) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 936846590436851754) (lf 13221568645)) (node (lf 16174686377) (lf 927841584031383576) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297862) (lf 12483231802) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735783) (lf 127558314950716) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 18253725704) (lf 3383707) (lf 140753327489132) (lf 18253725704)) (node (lf 11511056563710617518104) (lf 756691606870229022) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 5973385241) (lf 8265060179407863906358) (lf 5973385241) (lf 5973385241)) (node (lf 16443654356) (lf 140749300629512) (lf 16443654356) (lf 16443654356))) (node (node (lf 1466531) (lf 12885450816) (lf 140753326932028) (lf 1466531)) (node (lf 17114325179) (lf 1008893186271871006) (lf 17114325179) (lf 17114325179)) (node (lf 1892547) (lf 1008911877701107776) (lf 1892547) (lf 1892547)) (node (lf 141304358904001) (lf 140751448162318) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8560118009301034123400) (lf 112163273244748) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259970569) (lf 109962706092076) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 1004403882979688484) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195179) (lf 1153022670682914852) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 8560145027595900534826) (lf 13355835527)) (node (lf 1089973376620322978) (lf 1144016568389681176) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1080978823360118984) (lf 131954818023496) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1657386792662171752) (lf 130856045379694) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182981044251920580612) (lf 112163272884248) (lf 1044936275599523896) (lf 10182981044251920580612)) (node (lf 67624059232307) (lf 109961766567966) (lf 67624059232307) (lf 67624059232307)) (node (lf 1007691) (lf 7527136375461634375738) (lf 1007691) (lf 1007691)) (node (lf 66528306077753) (lf 1062924286098374664) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10847144912192706764834) (lf 1335416) (lf 1044949475913433156) (lf 10847144912192706764834)) (node (lf 141300197744817) (lf 123156577386536) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564549) (lf 1008918475039309900) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 17181310996) (lf 3293443) (lf 3293443))) (node (node (lf 1417261) (lf 756691601501437976) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 7527109346167288709164) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943819) (lf 116009617293350) (lf 16040943819) (lf 16040943819)) (node (lf 3178809) (lf 1071971071530221604) (lf 3178809) (lf 3178809)))) (node (node (node (lf 92368171745412) (lf 3162479) (lf 101166881407032) (lf 92368171745412)) (node (lf 93696104703966975552176150) (lf 927853678659469336) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118761551708356) (lf 139651802185806) (lf 118761551708356) (lf 118761551708356)) (node (lf 132507057856689) (lf 639585917903945736) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 31337759285257) (lf 1008913529518686238) (lf 1098992670636671032) (lf 31337759285257)) (node (lf 68723839311931) (lf 7379535385880762466334) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 918836586618650682) (lf 794719) (lf 794719)) (node (lf 17114816699) (lf 8781713103371979554824) (lf 17114816699) (lf 17114816699))) (node (node (lf 57727112241189) (lf 864793393975787578) (lf 9003074085033454960744) (lf 57727112241189)) (node (lf 46734412128261) (lf 9371783751342576058408) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274567) (lf 1144030862041350228) (lf 7047274567) (lf 7047274567)) (node (lf 3358995) (lf 140753461166100) (lf 3358995) (lf 3358995))) (node (node (lf 15906250925) (lf 918826688060915736) (lf 15906250925) (lf 15906250925)) (node (lf 15772262603) (lf 927836089292013612) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429613) (lf 1044951123436044330) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375425) (lf 801731997163995174) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 1153022670817132582) (lf 155653)) (node (lf 11879669903) (lf 92367030124568) (lf 11879669903) (lf 11879669903)) (node (lf 59928551710789) (lf 954857687324721196) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824868412175078228012) (lf 140752455024682) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2885804043) (lf 3441009) (lf 1098979475960266808) (lf 2885804043)) (node (lf 135802102669491) (lf 1144026463994478616) (lf 135802102669491) (lf 135802102669491)) (node (lf 729111) (lf 139652204838996) (lf 729111) (lf 729111)) (node (lf 141303419314353) (lf 114358336258056) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10330573028832560971784) (lf 837761900606865448) (lf 9003074058645175894072) (lf 10330573028832560971784)) (node (lf 1423205656265465914) (lf 8855274911780210950174) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1827023) (lf 927843785873408058) (lf 1827023) (lf 1827023)) (node (lf 68727329366077) (lf 936838891976294414) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57728185999397) (lf 954870335869190202) (lf 1153055660998295662) (lf 57728185999397)) (node (lf 117111747322053) (lf 864783495485456424) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 1144037459111149664) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 8560036937906308562980) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3391821) (lf 1153049059096592422) (lf 1597587)) (node (lf 16040583311) (lf 13825064984) (lf 16040583311) (lf 16040583311)) (node (lf 1695823) (lf 131953610063926) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 17181696176) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080497675) (lf 3473785) (lf 1062957276011003972) (lf 2080497675)) (node (lf 1515577) (lf 139646433427480) (lf 1515577) (lf 1515577)) (node (lf 1827015) (lf 8855274924974350483510) (lf 1827015) (lf 1827015)) (node (lf 2007157) (lf 792727002032717832) (lf 2007157) (lf 2007157))) (node (node (lf 1581215) (lf 1144008874291871788) (lf 127557308317756) (lf 1581215)) (node (lf 106115691405495) (lf 7600977379558972555294) (lf 106115691405495) (lf 106115691405495)) (node (lf 876647) (lf 7527172407557188288576) (lf 876647) (lf 876647)) (node (lf 141304358953199) (lf 1044913185855340558) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 101716168319113) (lf 107215269625920) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893181639) (lf 954855488301465640) (lf 13893181639) (lf 13893181639)) (node (lf 108807456308923179341512744) (lf 116008006680590) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227941) (lf 114361021792292) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 936849888971784234) (lf 1006706695)) (node (lf 132504104607913) (lf 100063880069144) (lf 132504104607913) (lf 132504104607913)) (node (lf 114912858317001) (lf 113262583201856) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194319) (lf 17181597756) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 3539327) (lf 9002839868166017318962) (lf 1204243)) (node (lf 105565532897448) (lf 6862963501421172195358) (lf 105565532897448) (lf 105565532897448)) (node (lf 5973286937) (lf 927841586850152502) (lf 5973286937) (lf 5973286937)) (node (lf 8523817079) (lf 7231952413996934955016) (lf 8523817079) (lf 8523817079))) (node (node (lf 10773348921001831055364) (lf 13825064995) (lf 1153029269497610302) (lf 10773348921001831055364)) (node (lf 17114325151) (lf 86869741076510) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 1144019866925105216) (lf 1990851) (lf 1990851)) (node (lf 1157564758318907584) (lf 90163980304404) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 10994736873683535806474) (lf 116561319755860) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912455614661) (lf 131952938975276) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 114360215822372) (lf 7449976939) (lf 7449976939)) (node (lf 3440941) (lf 1062939679261163556) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1677795335) (lf 3309923) (lf 1044949474168602666) (lf 1677795335)) (node (lf 34638441930803) (lf 105561169854488) (lf 34638441930803) (lf 34638441930803)) (node (lf 942163) (lf 116561923440716) (lf 942163) (lf 942163)) (node (lf 132507192107241) (lf 17181696208) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691192343) (lf 13087244312) (lf 936853188446240824) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 131951999451166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056415) (lf 9371810782835944980538) (lf 2056415) (lf 2056415)) (node (lf 13872496543862660726840) (lf 1153025967338799112) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11342766215) (lf 17046683683) (lf 8781713136357328388164) (lf 11342766215)) (node (lf 17248559281) (lf 7084369471799921393704) (lf 17248559281) (lf 17248559281)) (node (lf 15638241477) (lf 9371900865823608832078) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 129749620326420) (lf 3547567) (lf 3547567))) (node (node (lf 1351112876580225060) (lf 900806791724777496) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 8560226109437932765320) (lf 837764096744439852) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 1062965521677123622) (lf 1941613) (lf 1941613)) (node (lf 3506491) (lf 1153051257985663012) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 1044926379994873894) (lf 77978150488493595035746308)) (node (lf 16040468647) (lf 819749693805658136) (lf 16040468647) (lf 16040468647)) (node (lf 1495254455082893380) (lf 1080958476622889004) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 132507057823949) (lf 116011228856382) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1400971) (lf 3539313) (lf 13960085564) (lf 1400971)) (node (lf 101717107859607) (lf 113258019799064) (lf 101717107859607) (lf 101717107859607)) (node (lf 974919) (lf 139653010145376) (lf 974919) (lf 974919)) (node (lf 8892402629997261095088) (lf 6789140484234552836104) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1302559) (lf 1080971124227833896) (lf 882809985133166652) (lf 1302559)) (node (lf 35738356244535) (lf 7379562407478526738462) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348696) (lf 954865383906115642) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675216444) (lf 765690006005432334) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 101716168335525) (lf 102262903357475) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111478853765) (lf 8265042157312772997160) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 950352988990685192) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 6789167521225479897124) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 855780697632653354) (lf 2483101701)) (node (lf 1071961176731369614) (lf 983064) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12322920488879339913230) (lf 105565599039546) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 69826438291535) (lf 950363987328352312) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671480971) (lf 3219847) (lf 130855843790958) (lf 10671480971)) (node (lf 31339772715033) (lf 6862945487022662680606) (lf 31339772715033) (lf 31339772715033)) (node (lf 1630359) (lf 7527136373262611120182) (lf 1630359) (lf 1630359)) (node (lf 68727597867093) (lf 8707628889501600137224) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 303139) (lf 12214362166) (lf 17181573180) (lf 303139)) (node (lf 140200686117047) (lf 9371864810638310735902) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892581) (lf 8265060184905422045248) (lf 1892581) (lf 1892581)) (node (lf 140204578824383) (lf 936853185627668494) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 128105521225897) (lf 1008916280780783688) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893165191) (lf 9372026945722454507560) (lf 13893165191) (lf 13893165191)) (node (lf 128108608430249) (lf 14161412116) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162407) (lf 140749300858916) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3539291) (lf 882798990016872490) (lf 4764852231)) (node (lf 11289920815357227327522) (lf 918836583665713176) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132505178595529) (lf 12885884992) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773452495) (lf 1044957721847988286) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 82814444134824463330082835) (lf 286744) (lf 140749434224690) (lf 82814444134824463330082835)) (node (lf 12886417576) (lf 8264916051025648255006) (lf 12886417576) (lf 12886417576)) (node (lf 15101272265) (lf 1008906380142968886) (lf 15101272265) (lf 15101272265)) (node (lf 17114783987) (lf 8781478916191355863048) (lf 17114783987) (lf 17114783987))) (node (node (lf 774711505958748292) (lf 14227767363) (lf 140751448555582) (lf 774711505958748292)) (node (lf 1441187619047702584) (lf 100066832859176) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 8265096218100487585864) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 1062940778772611092) (lf 3187075) (lf 3187075))) (node (node (lf 11611234443) (lf 123158389522528) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 7822239236948668891180) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960491) (lf 1062965521542905892) (lf 7449960491) (lf 7449960491)) (node (lf 3195187) (lf 8707718976887310499876) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2751668233) (lf 3228009) (lf 8707908131370195288106) (lf 2751668233)) (node (lf 65425170178103) (lf 927851479636181016) (lf 65425170178103) (lf 65425170178103)) (node (lf 1990867) (lf 13691224140) (lf 1990867) (lf 1990867)) (node (lf 141303419363561) (lf 1099008065611399276) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671546515) (lf 774706001822973982) (lf 9002866893062316474424) (lf 10671546515)) (node (lf 138001260109995) (lf 6863008537417445982238) (lf 138001260109995) (lf 138001260109995)) (node (lf 137453853360330) (lf 8855337977568157040698) (lf 137453853360330) (lf 137453853360330)) (node (lf 8389615731) (lf 1044949471886901256) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282290311) (lf 837769597188259894) (lf 1071984268622545000) (lf 12282290311)) (node (lf 614467) (lf 7084387486198430908456) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 1080977168320561230) (lf 15906676901) (lf 15906676901)) (node (lf 3293455) (lf 114362363183124) (lf 3293455) (lf 3293455))) (node (node (lf 11879686315) (lf 86869740339224) (lf 11879686315) (lf 11879686315)) (node (lf 1663051) (lf 8265042159511796252716) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 122607359049770) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277117) (lf 8707628905994274553894) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 140748628918310) (lf 1335429)) (node (lf 12819194023) (lf 1008900880973791256) (lf 12819194023) (lf 12819194023)) (node (lf 14027432139) (lf 1144008871808794668) (lf 14027432139) (lf 14027432139)) (node (lf 1080994218402152620) (lf 14966980784) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13624500363) (lf 3195253) (lf 134152230699068) (lf 13624500363)) (node (lf 100617327796375) (lf 116556286296088) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777875) (lf 1015928) (lf 1777875) (lf 1777875)) (node (lf 7852679219) (lf 8707601867903835865096) (lf 7852679219) (lf 7852679219))) (node (node (lf 10551960965571011592206) (lf 11543273516) (lf 1071961172301299772) (lf 10551960965571011592206)) (node (lf 69823350956087) (lf 8855301933377975222302) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520556818520) (lf 1008908579434659898) (lf 193520556818520) (lf 193520556818520)) (node (lf 14093884496544902529118) (lf 114361021612046) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 97318121824393) (lf 1144016570873266234) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412634141899923931268) (lf 8265060171711282511912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 828737104602660872) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 8560054952304818077732) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3539279) (lf 1062946280492073002) (lf 4630814725)) (node (lf 12953460909) (lf 864791188308672536) (lf 12953460909) (lf 12953460909)) (node (lf 131405666967695) (lf 116560715481146) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735787) (lf 140751649833016) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13892837519) (lf 3473789) (lf 1099005864239333480) (lf 13892837519)) (node (lf 66524816023593) (lf 7600815249972386922526) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288981) (lf 7822320307239519846454) (lf 6510288981) (lf 6510288981)) (node (lf 13724936103172250566740) (lf 114361021562888) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1351843) (lf 13087752250) (lf 140753058463804) (lf 1351843)) (node (lf 105015911309471) (lf 954849990474891294) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876131) (lf 927847084408291392) (lf 1876131) (lf 1876131)) (node (lf 9445881518900173848766) (lf 1044949472289554446) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8560118009301034123428) (lf 1144024269602144328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259986953) (lf 100067101294636) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789159081) (lf 950352990869733412) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309863) (lf 8560118002699601379364) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 1071950177185005610) (lf 13355786375)) (node (lf 133603213631667) (lf 1080966172666970136) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353741) (lf 113263120072776) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 116012436979780) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46730922074117) (lf 102258473984024) (lf 855785088431390776) (lf 46730922074117)) (node (lf 34638710399003) (lf 100066161770526) (lf 34638710399003) (lf 34638710399003)) (node (lf 761883) (lf 1144014369366933558) (lf 761883) (lf 761883)) (node (lf 16577781943) (lf 882780298319200264) (lf 16577781943) (lf 16577781943))) (node (node (lf 1026915284114751620) (lf 15033983072) (lf 1153051259730493502) (lf 1026915284114751620)) (node (lf 106115691389105) (lf 112161460944936) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258149) (lf 1144024264971616328) (lf 7047258149) (lf 7047258149)) (node (lf 3252619) (lf 11811651604) (lf 3252619) (lf 3252619))) (node (node (lf 12550758539) (lf 1144046259834699888) (lf 12550758539) (lf 12550758539)) (node (lf 128107668906181) (lf 819749698503360556) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 950352991003951142) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 1153029267752779812) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869319544422404) (lf 3195245) (lf 1153055656434892842) (lf 79791760605869319544422404)) (node (lf 93694038668630720082395158) (lf 109959216431128) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632900) (lf 131955220676686) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507191877809) (lf 140753863868499) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282159239) (lf 13087522846) (lf 1153029269094957112) (lf 12282159239)) (node (lf 137451504287914) (lf 819742001921966110) (lf 137451504287914) (lf 137451504287914)) (node (lf 6241820749) (lf 7600977394952135344186) (lf 6241820749) (lf 6241820749)) (node (lf 8523833403) (lf 140751448113160) (lf 8523833403) (lf 8523833403))) (node (node (lf 1384489) (lf 107214598504502) (lf 140753461969006) (lf 1384489)) (node (lf 1613893) (lf 8855274917277769089064) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 1008922872817385556) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457297) (lf 17181573140) (lf 3457297) (lf 3457297))) (node (node (lf 15906218155) (lf 837761893560287256) (lf 15906218155) (lf 15906218155)) (node (lf 5302214667) (lf 8265060173910305767468) (lf 5302214667) (lf 5302214667)) (node (lf 68727060930605) (lf 950363986388828202) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277119) (lf 114361021808678) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 8707745999584586399782) (lf 1597575)) (node (lf 16040583339) (lf 12482723864) (lf 16040583339) (lf 16040583339)) (node (lf 14027432133) (lf 112162400469046) (lf 14027432133) (lf 14027432133)) (node (lf 1080994217999302828) (lf 129757338796140) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1679493) (lf 3375481) (lf 1062953977476120638) (lf 1679493)) (node (lf 9076653869361651925142) (lf 1144037459110920216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777815) (lf 7379535399074901999670) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 936839991085285384) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546511) (lf 1008900880973979692) (lf 1062957271447273532) (lf 10671546511)) (node (lf 69823216705567) (lf 7527172388865490616350) (lf 69823216705567) (lf 69823216705567)) (node (lf 1153045214564909264) (lf 9372026955618059157562) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 115457101795695841518534718) (lf 936849887092736014) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128104447402121) (lf 1008913531800387648) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302198343) (lf 9371864816135868874792) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642281) (lf 114358336872456) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 828759099465728036) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1351813) (lf 3359063) (lf 8707664936990316838954) (lf 1351813)) (node (lf 16174817457) (lf 954863182198259736) (lf 16174817457) (lf 16174817457)) (node (lf 8191291231262545068174) (lf 12483264570) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192058063) (lf 129756532932668) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 18253725704) (lf 3408255) (lf 140753461706862) (lf 18253725704)) (node (lf 11511308769138242404376) (lf 756691607138664478) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 6510288969) (lf 8855355989767643299894) (lf 6510288969) (lf 6510288969)) (node (lf 134706416615636) (lf 801715504489578504) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1351717) (lf 13087801408) (lf 140753461166140) (lf 1351717)) (node (lf 140200551866527) (lf 9371954882630858309662) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892515) (lf 1080969471739166784) (lf 1892515) (lf 1892515)) (node (lf 141303419248833) (lf 8707908115977032499214) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8560118009301034107016) (lf 112163273277516) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12101532535098123534404) (lf 112161729380396) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1049465172316979368) (lf 90165524004900) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3244331) (lf 855774093315112996) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 8707718980185845383210) (lf 11208417415)) (node (lf 1089971177395601554) (lf 900825483422728216) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080987069898670284) (lf 13422755912) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1657386792662171752) (lf 134154580263028) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1243039678052057092) (lf 116561319460888) (lf 1062950674377441336) (lf 1243039678052057092)) (node (lf 33539064422427) (lf 112160789856286) (lf 33539064422427) (lf 33539064422427)) (node (lf 614427) (lf 7600923351756606799930) (lf 614427) (lf 614427)) (node (lf 13872496543863466164312) (lf 1071931485487333384) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10847144904496058220550) (lf 983107) (lf 1062963874422947908) (lf 10847144904496058220550)) (node (lf 17248559295) (lf 131952670539816) (lf 17248559295) (lf 17248559295)) (node (lf 7852564517) (lf 9371954907919625748556) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 101159096746004) (lf 3318163) (lf 3318163))) (node (node (lf 33538124898341) (lf 774706000279355416) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035209) (lf 7600896322462261133356) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 950363986120392742) (lf 16040943787) (lf 16040943787)) (node (lf 3211577) (lf 140751448342564) (lf 3211577) (lf 3211577)))) (node (node (node (lf 109960357789828) (lf 3285391) (lf 855785096081817656) (lf 109960357789828)) (node (lf 93696104730989123407757334) (lf 1008918473160097816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134154915848402) (lf 123159530176596) (lf 134154915848402) (lf 134154915848402)) (node (lf 141303419347153) (lf 936826796945555464) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10330428896601853558792) (lf 1080971123556745246) (lf 140751448506424) (lf 10330428896601853558792)) (node (lf 68723570860077) (lf 7527109338470707314718) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 918836586887086138) (lf 778319) (lf 778319)) (node (lf 16846315707) (lf 1153051256106614792) (lf 16846315707) (lf 16846315707))) (node (node (lf 31338833174537) (lf 900827140340645946) (lf 1153051262549065832) (lf 31338833174537)) (node (lf 97926090784102505085681668) (lf 7379562412976084877352) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 1144030862041382996) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 792724804888477732) (lf 3178773) (lf 3178773))) (node (node (lf 15906218149) (lf 927833887449874456) (lf 15906218149) (lf 15906218149)) (node (lf 15772278987) (lf 9371873825534146887724) (lf 15772278987) (lf 15772278987)) (node (lf 68726792233005) (lf 1062965521945559082) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408193) (lf 828753594928267302) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 855775192826740774) (lf 90119)) (node (lf 16040468651) (lf 92367298560024) (lf 16040468651) (lf 16040468651)) (node (lf 59929625468997) (lf 8855446056262632734764) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873101) (lf 116010826203192) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2885902347) (lf 3457393) (lf 140749837828152) (lf 2885902347)) (node (lf 105015777091751) (lf 954876376337989656) (lf 105015777091751) (lf 105015777091751)) (node (lf 680007) (lf 131956428636256) (lf 680007) (lf 680007)) (node (lf 132506789224625) (lf 6125057697579801018376) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080595987) (lf 900827139132686376) (lf 1153051259327840312) (lf 2080595987)) (node (lf 1423205656064114732) (lf 837756400163045406) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2089183) (lf 927843786141843514) (lf 2089183) (lf 2089183)) (node (lf 68726792364093) (lf 8707601871202370748430) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 57727112224777) (lf 1080966176089964602) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907840344261) (lf 9371810772940340330536) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 1144046255204139120) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 8707610890496253411364) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 1153051258119880742) (lf 7158066364012550996100)) (node (lf 855780697633505422) (lf 14227767320) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 12322920488879339946054) (lf 12214796342) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129856897103) (lf 140751649783858) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2080497671) (lf 3506553) (lf 140750643134532) (lf 2080497671)) (node (lf 35737953558569) (lf 139646433460248) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023647) (lf 837769594302578742) (lf 2023647) (lf 2023647)) (node (lf 68727597867123) (lf 6789167505832317108232) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1843359) (lf 1144021519279570988) (lf 129756331606076) (lf 1843359)) (node (lf 12953575611) (lf 8855355976573503766558) (lf 12953575611) (lf 12953575611)) (node (lf 942183) (lf 900825486644019264) (lf 942183) (lf 942183)) (node (lf 141304358953151) (lf 1062927584633257998) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 128105521160357) (lf 1144021520621748288) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503794375) (lf 9371900844932887904296) (lf 15503794375) (lf 15503794375)) (node (lf 108807751456828358694338600) (lf 950363984509779982) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260709) (lf 1044931881579905060) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 8707691958588081111082) (lf 2617319431)) (node (lf 1080969475564863656) (lf 1144014369366392856) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709085573325) (lf 116561118134336) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485263) (lf 17180647484) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1543675923) (lf 107212987154456) (lf 882803388063383602) (lf 1543675923)) (node (lf 12886417590) (lf 7379472335485979164702) (lf 12886417590) (lf 12886417590)) (node (lf 8120901657) (lf 927841587118587958) (lf 8120901657) (lf 8120901657)) (node (lf 8121147495) (lf 936849886690082824) (lf 8121147495) (lf 8121147495))) (node (node (lf 10773348923200854310916) (lf 13826023502) (lf 1044949475510779966) (lf 10773348923200854310916)) (node (lf 9371810785588751548574) (lf 1144001175227432990) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1990819) (lf 918844283200045128) (lf 1990819) (lf 1990819)) (node (lf 1157564758318907584) (lf 114360215437332) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 90068884532266470469812234) (lf 116561319788628) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595147973) (lf 11543707692) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742795) (lf 116012436717604) (lf 7315742795) (lf 7315742795)) (node (lf 3457325) (lf 1071946878650122276) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899020807) (lf 3342691) (lf 1062963872678117418) (lf 4899020807)) (node (lf 31339772796967) (lf 105561438289944) (lf 31339772796967) (lf 31339772796967)) (node (lf 679955) (lf 123158993305676) (lf 679955) (lf 679955)) (node (lf 141303419363565) (lf 1062977069569114216) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080563219) (lf 139651063988248) (lf 8560145035292481929272) (lf 2080563219)) (node (lf 94905178115550791936065562) (lf 10604183582) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1728715) (lf 7527172404258653405242) (lf 1728715) (lf 1728715)) (node (lf 13872496542763149099064) (lf 936856483759947784) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15503532199) (lf 17046986878) (lf 1153051260133146692) (lf 15503532199)) (node (lf 1153027620231119024) (lf 8264961092519480180776) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241445) (lf 8855446074954330406990) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 17180360724) (lf 3178761) (lf 3178761))) (node (node (lf 1351139264859291684) (lf 918821190502694936) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 8560262138234951729288) (lf 837764097012875308) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930667) (lf 1062940778773078054) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178813) (lf 1153052357497307172) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1062940778772791334) (lf 1106053)) (node (lf 12819243151) (lf 837764092583575576) (lf 12819243151) (lf 12819243151)) (node (lf 1495254456089550922) (lf 1080958476891324460) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 132507057823917) (lf 116011631509572) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1663115) (lf 3391859) (lf 127555160834108) (lf 1663115)) (node (lf 135802102669479) (lf 1144027563506122776) (lf 135802102669479) (lf 135802102669479)) (node (lf 581655) (lf 16107110512) (lf 581655) (lf 581655)) (node (lf 9445818464107209818288) (lf 738665109706276872) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 34636696870935) (lf 107213658980392) (lf 114361960480828) (lf 34636696870935)) (node (lf 35738356244511) (lf 7527136360068471586846) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457348696) (lf 9371900854828492554298) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050138345532) (lf 8707628892800135020558) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 92919941079177) (lf 102265521143866) (lf 92919941079177) (lf 92919941079177)) (node (lf 125907571875973) (lf 900812292504485928) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781927) (lf 116010289004552) (lf 16577781927) (lf 16577781927)) (node (lf 3473689) (lf 765702100633337892) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630585349) (lf 3408207) (lf 882802295396925482) (lf 4630585349)) (node (lf 1071961176731336846) (lf 1015832) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644899552838074382) (lf 109963645616186) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503584177088541573222) (lf 1044957721445335096) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13892706443) (lf 3375485) (lf 134154378674292) (lf 13892706443)) (node (lf 66524279136297) (lf 7084306415907579953182) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023575) (lf 7600923349557583544374) (lf 2023575) (lf 2023575)) (node (lf 66528306045013) (lf 1153014972222357512) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 319523) (lf 13087719478) (lf 1062977062656868412) (lf 319523)) (node (lf 12953575583) (lf 8265069173412979130398) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 8855355995265201438784) (lf 1925349) (lf 1925349)) (node (lf 9445881521099734106334) (lf 1153025967741452302) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128104984289417) (lf 1080973874818842696) (lf 128104984289417) (lf 128104984289417)) (node (lf 1646665) (lf 92367299215400) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 14160461844) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211559) (lf 801730897652367396) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 114360618287146) (lf 9597689991)) (node (lf 11289920813158002606098) (lf 927843783054671896) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132506252353743) (lf 12885917760) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718439) (lf 1062965523287736382) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 1335320) (lf 8707718984583891894322) (lf 12013723795)) (node (lf 1531963) (lf 774706005379743774) (lf 1531963) (lf 1531963)) (node (lf 123159866671304) (lf 1008906380411404342) (lf 123159866671304) (lf 123159866671304)) (node (lf 16577880247) (lf 9002839845076273135624) (lf 16577880247) (lf 16577880247))) (node (node (lf 1026915284316102818) (lf 14228676692) (lf 8707908142365311565886) (lf 1026915284316102818)) (node (lf 175926223028284) (lf 102265856147496) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315726437) (lf 1008916276016054344) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 96768432095252) (lf 3195139) (lf 3195139))) (node (node (lf 15772000427) (lf 123158389555296) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013061) (lf 8264961094718503436332) (lf 119311039013061) (lf 119311039013061)) (node (lf 8255266859) (lf 1098994318561935396) (lf 8255266859) (lf 8255266859)) (node (lf 3227955) (lf 1153025969217847332) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4899151881) (lf 3309929) (lf 1153049059365027882) (lf 4899151881)) (node (lf 31339772698647) (lf 954873077803057176) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728659) (lf 139651667968076) (lf 1728659) (lf 1728659)) (node (lf 132507192074417) (lf 140753326932051) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282159251) (lf 10603487262) (lf 1153025970560024632) (lf 12282159251)) (node (lf 104466155454634) (lf 7084369466302363254814) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510321749) (lf 900822188109135930) (lf 6510321749) (lf 6510321749)) (node (lf 8389615723) (lf 1062963870396416008) (lf 8389615723) (lf 8389615723))) (node (node (lf 15503646887) (lf 900819985864507427) (lf 140753059315816) (lf 15503646887)) (node (lf 1614019) (lf 7527109343968265453608) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 113258020143182) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 1062957271447273492) (lf 3375377) (lf 3375377))) (node (node (lf 130304007577771) (lf 1144001175226662936) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302231115) (lf 900814491527741484) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930661) (lf 950357389318963242) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162431) (lf 1153014974235623462) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 936853187238281254) (lf 1597573)) (node (lf 11476983951) (lf 1080958476085461016) (lf 11476983951) (lf 11476983951)) (node (lf 13758980293) (lf 102266795671606) (lf 13758980293) (lf 13758980293)) (node (lf 8855504637150434525356) (lf 127557510234216) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1417355) (lf 3277173) (lf 17181311036) (lf 1417355)) (node (lf 135801968418983) (lf 1144030862041055256) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827033) (lf 17046683768) (lf 1827033) (lf 1827033)) (node (lf 111830139851395719213236274) (lf 1153011673687425032) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10551960982613777399830) (lf 878301994438541356) (lf 140750239547452) (lf 10551960982613777399830)) (node (lf 69823350956063) (lf 864777997927317534) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272273) (lf 9371954898024021098554) (lf 15101272273) (lf 15101272273)) (node (lf 14093884496544902398014) (lf 1044931880103510030) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 128104984289447) (lf 900827140743299136) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670170696942895236) (lf 8855355982071061905448) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642343) (lf 116007604027400) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408159) (lf 8707628904894762926116) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122437) (lf 3375445) (lf 1098975077511102506) (lf 1122437)) (node (lf 16174686381) (lf 900819985864507416) (lf 16174686381) (lf 16174686381)) (node (lf 113813078204559) (lf 123157785346106) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192090831) (lf 116011630624828) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 927828394254614662) (lf 3506557) (lf 140753059053672) (lf 927828394254614662)) (node (lf 66524816023577) (lf 8264898036627138740254) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385289) (lf 900819989085880374) (lf 5973385289) (lf 5973385289)) (node (lf 134706416615636) (lf 1044931879700856840) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1368227) (lf 12885426211) (lf 1071986461069115452) (lf 1368227)) (node (lf 140200551866551) (lf 954849990743326750) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925351) (lf 927847084676726848) (lf 1925351) (lf 1925351)) (node (lf 9408965512754617893054) (lf 1062963870799069198) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8560081976655523119240) (lf 1008918479804039244) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57730333745221) (lf 102266124582956) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461640) (lf 116010289233956) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326247) (lf 8707691955289546227748) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 140748897353770) (lf 10134610055)) (node (lf 133602945163411) (lf 102262634922008) (lf 133602945163411) (lf 133602945163411)) (node (lf 132506252353737) (lf 116561655005256) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 1062965523690389572) (lf 1974385) (lf 1974385))) (node (node (lf 1243006692703223812) (lf 102259078152216) (lf 882806686598266936) (lf 1243006692703223812)) (node (lf 33539064487979) (lf 102265185058846) (lf 33539064487979) (lf 33539064487979)) (node (lf 680011) (lf 1144014369366966326) (lf 680011) (lf 680011)) (node (lf 1144050111280365750) (lf 114358336585736) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1368103) (lf 16107724912) (lf 1153052359242137662) (lf 1368103)) (node (lf 12953575609) (lf 113260972589096) (lf 12953575609) (lf 12953575609)) (node (lf 7315693637) (lf 8855365009061525962828) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 13960085524) (lf 3260675) (lf 3260675))) (node (node (lf 15772115115) (lf 13087244408) (lf 15772115115) (lf 15772115115)) (node (lf 128106595131529) (lf 7084387488397454164012) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 116010289250342) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 1044949473765949476) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110512261111943) (lf 3244397) (lf 97868346523698) (lf 110512261111943)) (node (lf 93696104730989123407855654) (lf 109959484866584) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 13825409102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347177) (lf 6272532570977943535624) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 819742003734659206) (lf 918841536971112478) (lf 1044949475108126776) (lf 819742003734659206)) (node (lf 1126004372998078634) (lf 9371765731446508404766) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389369941) (lf 8265060181606887161914) (lf 8389369941) (lf 8389369941)) (node (lf 17114816755) (lf 9003056017858387312648) (lf 17114816755) (lf 17114816755))) (node (node (lf 31338833174565) (lf 100066497888310) (lf 140753864622196) (lf 31338833174565)) (node (lf 46734412161093) (lf 837761897721184296) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1080980467123880020) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 140753058463764) (lf 3490065) (lf 3490065))) (node (node (lf 11879686309) (lf 864783491727163416) (lf 11879686309) (lf 11879686309)) (node (lf 99740291179273090748661770) (lf 918828890037256236) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722466349) (lf 950367284923760682) (lf 62129722466349) (lf 62129722466349)) (node (lf 3326271) (lf 1044931881714122790) (lf 3326271) (lf 3326271))))) (node (node (node (node (lf 1204363) (lf 3490121) (lf 1044949473900167206) (lf 1204363)) (node (lf 16040419471) (lf 12885426200) (lf 16040419471) (lf 16040419471)) (node (lf 15906513101) (lf 113261912113206) (lf 15906513101) (lf 15906513101)) (node (lf 1957999) (lf 130856045117550) (lf 1957999) (lf 1957999))) (node (node (lf 1679533) (lf 3408249) (lf 1071961176730878014) (lf 1679533)) (node (lf 9076626847213796245654) (lf 131949449314328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728711) (lf 7527109351664846848054) (lf 1728711) (lf 1728711)) (node (lf 16577880243) (lf 8560036922513145774088) (lf 16577880243) (lf 16577880243))) (node (node (lf 12819095703) (lf 1080971124496269356) (lf 1071964470836232252) (lf 12819095703)) (node (lf 69823216672799) (lf 900806794946347038) (lf 69823216672799) (lf 69823216672799)) (node (lf 843877) (lf 102262903865402) (lf 843877) (lf 843877)) (node (lf 141304358985975) (lf 9002839848374808018958) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 101716705222821) (lf 1080971125838446656) (lf 101716705222821) (lf 101716705222821)) (node (lf 6912860231) (lf 927833890268758056) (lf 6912860231) (lf 6912860231)) (node (lf 62129453998121) (lf 122609506254856) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522847) (lf 96768029589540) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1613957) (lf 3408215) (lf 1153019372550635562) (lf 1613957)) (node (lf 106114751766697) (lf 1008906378532012056) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092566125297806) (lf 139650460008506) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 129757338239036) (lf 16175194343) (lf 16175194343))) (node (node (lf 2228238) (lf 3441023) (lf 140753864360052) (lf 2228238)) (node (lf 11511308765289750265880) (lf 9371702681051725103134) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120967257) (lf 918834387595395126) (lf 8120967257) (lf 8120967257)) (node (lf 16443539668) (lf 936846588155150344) (lf 16443539668) (lf 16443539668))) (node (node (lf 10773096719422698307588) (lf 13422362659) (lf 140753863868476) (lf 10773096719422698307588)) (node (lf 12819292319) (lf 1080950780041494558) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 1080969472007602240) (lf 1990891) (lf 1990891)) (node (lf 141304291786976) (lf 9003056021156922195982) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1400875) (lf 1144026468625399884) (lf 1400875) (lf 1400875)) (node (lf 12101460469257547055112) (lf 113261241024556) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1080992019110232232) (lf 116009483075620) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3260715) (lf 882795691481989156) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 1153025969620500522) (lf 13356032135)) (node (lf 1089973376418857106) (lf 918839882200645656) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1080987069898670280) (lf 13422788680) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 202317723713644) (lf 17181573203) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1243039678253408260) (lf 131954482479128) (lf 1071957873766400056) (lf 1243039678253408260)) (node (lf 67624059232299) (lf 113260301500446) (lf 67624059232299) (lf 67624059232299)) (node (lf 1007643) (lf 8855301948771138011194) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466164280) (lf 1098953083654209544) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88859811120682653817520134) (lf 1597560) (lf 140751448604740) (lf 88859811120682653817520134)) (node (lf 12953526449) (lf 11275272232) (lf 12953526449) (lf 12953526449)) (node (lf 6778560549) (lf 1080976069077368908) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 107756703416340) (lf 3326211) (lf 3326211))) (node (node (lf 59926403964965) (lf 10603446296) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906121) (lf 7822257251347178405932) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846250155) (lf 116012436733990) (lf 16846250155) (lf 16846250155)) (node (lf 3277113) (lf 8707908128071660404772) (lf 3277113) (lf 3277113)))) (node (node (node (lf 900812293645844612) (lf 3342703) (lf 114361558761528) (lf 900812293645844612)) (node (lf 105015777091763) (lf 1080976068271767576) (lf 105015777091763) (lf 105015777091763)) (node (lf 134154714497220) (lf 131955623329876) (lf 134154714497220) (lf 134154714497220)) (node (lf 141303419347121) (lf 8707502788712033533960) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10330573011789929414664) (lf 107212987891742) (lf 9003056044246666379320) (lf 10330573011789929414664)) (node (lf 68723839311917) (lf 7600896314765679738910) (lf 68723839311917) (lf 68723839311917)) (node (lf 1040479) (lf 9371864826031473524794) (lf 1040479) (lf 1040479)) (node (lf 16846250171) (lf 1153055654153191432) (lf 16846250171) (lf 16846250171))) (node (node (lf 57728185999399) (lf 918841538850160698) (lf 1153055660595642472) (lf 57728185999399)) (node (lf 97926681079912863791333380) (lf 7600923341861002149928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 1080987064193646688) (lf 7449927751) (lf 7449927751)) (node (lf 3195157) (lf 6789149506826970382372) (lf 3195157) (lf 3195157))) (node (node (lf 1062946280693907620) (lf 954855485616750616) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893197963) (lf 8265096202707324796972) (lf 13893197963) (lf 13893197963)) (node (lf 110016824881924623630630988) (lf 1071972721200316458) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3440961) (lf 936849888703348774) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 882796790993616934) (lf 155655)) (node (lf 12819243175) (lf 1144006672784883736) (lf 12819243175) (lf 12819243175)) (node (lf 12249124504285601153092) (lf 1008900882584829996) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507057873069) (lf 14161412156) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5033517067) (lf 3482023) (lf 104465416306748) (lf 5033517067)) (node (lf 105015777091735) (lf 1080977167783411736) (lf 105015777091735) (lf 105015777091735)) (node (lf 974931) (lf 15033368672) (lf 974931) (lf 974931)) (node (lf 141303419117745) (lf 6272631650169745866760) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2080595979) (lf 918841537642201128) (lf 1153052358839484472) (lf 2080595979)) (node (lf 1423205656265465900) (lf 837756400431480862) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1826975) (lf 9371873833230728282170) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675347548) (lf 747675607495917582) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57728185999369) (lf 1080971125435793466) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713432342661) (lf 7527172394363048755240) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 1144046255204171888) (lf 15638257831) (lf 15638257831)) (node (lf 3375385) (lf 1153012775078117412) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3490125) (lf 828759099868381226) (lf 1089541)) (node (lf 1071961176731369638) (lf 15033171992) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12322848423038629232654) (lf 12214829110) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 69826572574799) (lf 116010825252920) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5301854223) (lf 3539321) (lf 127557308907624) (lf 5301854223)) (node (lf 35737953558553) (lf 92369580261406) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826967) (lf 837769594571014198) (lf 1826967) (lf 1826967)) (node (lf 66528306159701) (lf 765686707470549000) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1843393) (lf 12214255651) (lf 130855843250236) (lf 1843393)) (node (lf 140200686117051) (lf 918821193455861790) (lf 140200686117051) (lf 140200686117051)) (node (lf 942187) (lf 900825486912454720) (lf 942187) (lf 942187)) (node (lf 141304358887615) (lf 1071934784022216718) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 128104447385737) (lf 918844288233209928) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 1008898683561574440) (lf 13490512007) (lf 13490512007)) (node (lf 132506789404873) (lf 1062965520066510862) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309861) (lf 1062946280089419812) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3473755) (lf 1153022671085568042) (lf 4764803079)) (node (lf 1466419) (lf 864793387331960856) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 123158187999296) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718443) (lf 17181696060) (lf 17114718443) (lf 17114718443))) (node (node (lf 1812111379) (lf 107213658325016) (lf 1044932977064640562) (lf 1812111379)) (node (lf 12416630952) (lf 7527046288075924013086) (lf 12416630952) (lf 12416630952)) (node (lf 15101272277) (lf 8855392018564662329398) (lf 15101272277) (lf 15101272277)) (node (lf 8121147447) (lf 8560117987306438590472) (lf 8121147447) (lf 8121147447))) (node (node (lf 95119098552453) (lf 14227767331) (lf 1062963874020294718) (lf 95119098552453)) (node (lf 1581121) (lf 94569274638376) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 918844283468480584) (lf 1597603) (lf 1597603)) (node (lf 141303352131776) (lf 140748494503956) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10994736881380117200906) (lf 1144030866671910996) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 110514274869385) (lf 11543740460) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 122609506484260) (lf 7315742763) (lf 7315742763)) (node (lf 3506477) (lf 140748494700580) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1677795333) (lf 3178857) (lf 1071971071932874794) (lf 1677795333)) (node (lf 34638441930791) (lf 1144019866924613656) (lf 34638441930791) (lf 34638441930791)) (node (lf 1745107) (lf 131955086458956) (lf 1745107) (lf 1745107)) (node (lf 132507192107217) (lf 1062977070374420584) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080563207) (lf 756694358199435294) (lf 8707718987882426777656) (lf 2080563207)) (node (lf 105015911276715) (lf 10604216350) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056403) (lf 7600959380553625829434) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 8707745983091911983112) (lf 2056315) (lf 2056315))) (node (node (lf 100616656707719) (lf 17046683715) (lf 1153055658179723332) (lf 100616656707719)) (node (lf 565315) (lf 819747499211669544) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1008919574282502222) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 114361960480788) (lf 3211529) (lf 3211529))) (node (node (lf 1351139265865949226) (lf 1008893184392282136) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 8560262142083443769480) (lf 9371783753541599313964) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722712141) (lf 1098994318696153126) (lf 62129722712141) (lf 62129722712141)) (node (lf 3195197) (lf 1153055656032239652) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1071947978161750054) (lf 1138821)) (node (lf 16040583345) (lf 918828887084204056) (lf 16040583345) (lf 16040583345)) (node (lf 12249124504285601153092) (lf 9372026947921477763116) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 130307497500845) (lf 13960085587) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476787339) (lf 3506547) (lf 129754184122428) (lf 11476787339)) (node (lf 105015642841255) (lf 1008922871206674456) (lf 105015642841255) (lf 105015642841255)) (node (lf 974871) (lf 16107143280) (lf 974871) (lf 974871)) (node (lf 9445818464106941382832) (lf 936838891573641224) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 34636696870927) (lf 107213659013160) (lf 1044939574134423612) (lf 34636696870927)) (node (lf 69823350956091) (lf 7600923336363444011038) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457348696) (lf 8855446063959214129210) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088509751603462204) (lf 1153014972625010702) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 128104447402149) (lf 102262903431226) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377247941) (lf 900812292772921384) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 122607358771208) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 7010528450110397169700) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 114361021841450) (lf 2483200005)) (node (lf 1071961176328683662) (lf 17046683672) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405666967755) (lf 112162668904506) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503521126143666995278) (lf 1062965522885083192) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10671480967) (lf 3391869) (lf 17181573296) (lf 10671480967)) (node (lf 66524279136281) (lf 7379454321087469649950) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002143725928598) (lf 864791192066850870) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13724936103172250681444) (lf 828759097586679816) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 352291) (lf 12482723875) (lf 1071984262045827132) (lf 352291)) (node (lf 17114341567) (lf 927828392979054622) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 918839885153534016) (lf 1990885) (lf 1990885)) (node (lf 9445881521099733975230) (lf 936856484162600974) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128105521160329) (lf 109964249989192) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259987013) (lf 1144006672785539112) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388457) (lf 129756532932628) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227943) (lf 828752495416639524) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 1044928579018129450) (lf 10134560903)) (node (lf 11289920815357025861650) (lf 954865381221548056) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085556937) (lf 139650862661696) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911055) (lf 1071972722542493758) (lf 16040911055) (lf 16040911055))) (node (node (lf 115460667523219) (lf 548888) (lf 1153025970157371442) (lf 115460667523219)) (node (lf 34638710399027) (lf 774706005648179230) (lf 34638710399027) (lf 34638710399027)) (node (lf 761931) (lf 9371954895824997842998) (lf 761931) (lf 761931)) (node (lf 17114783975) (lf 1153022668803866632) (lf 17114783975) (lf 17114783975))) (node (node (lf 8412490009117514285188) (lf 15033172003) (lf 1153049060707205182) (lf 8412490009117514285188)) (node (lf 175926223028280) (lf 105564391079976) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852597349) (lf 109959485259848) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 93462515236884) (lf 3219847) (lf 3219847))) (node (node (lf 102815948431499) (lf 131954482544752) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035269) (lf 8855256905078282829868) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 140751649669156) (lf 16040960235) (lf 16040960235)) (node (lf 3277107) (lf 936856485638996004) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4899282953) (lf 3342697) (lf 8781713122063677227050) (lf 4899282953)) (node (lf 65424767508519) (lf 1008916274136809496) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 116562057658446) (lf 1744981) (lf 1744981)) (node (lf 141303419363537) (lf 140753327775852) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671546503) (lf 10940039198) (lf 936856486981173304) (lf 10671546503)) (node (lf 137451705688242) (lf 8264961087021922041886) (lf 137451705688242) (lf 137451705688242)) (node (lf 6510321741) (lf 900822188377571386) (lf 6510321741) (lf 6510321741)) (node (lf 8389615675) (lf 1071971069651173384) (lf 8389615675) (lf 8389615675))) (node (node (lf 127005875298439) (lf 900827140072210486) (lf 1099008065410072684) (lf 127005875298439)) (node (lf 1630403) (lf 7600896320263237877800) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1144027563506466894) (lf 16443547813) (lf 16443547813)) (node (lf 3408145) (lf 140750642249748) (lf 3408145) (lf 3408145))) (node (node (lf 11611234469) (lf 11274616856) (lf 11611234469) (lf 11611234469)) (node (lf 7181279307) (lf 900814491796176940) (lf 7181279307) (lf 7181279307)) (node (lf 62129722662989) (lf 950360687853895722) (lf 62129722662989) (lf 62129722662989)) (node (lf 3211583) (lf 828759099599945766) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 8707718977986822127654) (lf 1138823)) (node (lf 16040419495) (lf 1144008871808172056) (lf 16040419495) (lf 16040419495)) (node (lf 15906480331) (lf 105565330604086) (lf 15906480331) (lf 15906480331)) (node (lf 1080994218401956012) (lf 127558315540584) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1679499) (lf 3309941) (lf 114361961414718) (lf 1679499)) (node (lf 7010591510958326464662) (lf 123153356161048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777863) (lf 17046683772) (lf 1777863) (lf 1777863)) (node (lf 16577896691) (lf 792724803009429512) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399822) (lf 918841537910636588) (lf 114362363183164) (lf 10551960982613777399822)) (node (lf 34638576148511) (lf 864777998195752990) (lf 34638576148511) (lf 34638576148511)) (node (lf 17248821465) (lf 1080966173204283450) (lf 17248821465) (lf 17248821465)) (node (lf 14093884496544365527102) (lf 1098975075632054286) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101716168335497) (lf 918841539252813888) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670172895966150788) (lf 918826691014000680) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642341) (lf 114358336774152) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440927) (lf 8781415881189735350308) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 140749300908074) (lf 11074084997)) (node (lf 12953460905) (lf 918834384642424856) (lf 12953460905) (lf 12953460905)) (node (lf 131405532717199) (lf 131953878499386) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194347) (lf 127557509644348) (lf 16175194347) (lf 16175194347))) (node (node (lf 18253725704) (lf 3359103) (lf 1099008063262589036) (lf 18253725704)) (node (lf 66524279021593) (lf 8855193846986918133790) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901717) (lf 900819989354315830) (lf 8120901717) (lf 8120901717)) (node (lf 16443654372) (lf 1062946278210371592) (lf 16443654372) (lf 16443654372))) (node (node (lf 1400995) (lf 12886237248) (lf 1099008059235991612) (lf 1400995)) (node (lf 12819325087) (lf 1008893186003435550) (lf 12819325087) (lf 12819325087)) (node (lf 1990887) (lf 9371873836529263165504) (lf 1990887) (lf 1990887)) (node (lf 141304358904033) (lf 1098992667818098702) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8560118005452542083208) (lf 1080976073842098252) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166948361) (lf 105564659515436) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461608) (lf 122607359000612) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162411) (lf 9002839860469435924516) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 936853187506716714) (lf 11208351879)) (node (lf 133603213598867) (lf 102262903357464) (lf 133603213598867) (lf 133603213598867)) (node (lf 1008921229322191048) (lf 123158724870216) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946281) (lf 140750642372676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243039678253408274) (lf 109964249595928) (lf 114361557811256) (lf 1243039678253408274)) (node (lf 33539064487963) (lf 105563719991326) (lf 33539064487963) (lf 33539064487963)) (node (lf 679963) (lf 7379562422871689527354) (lf 679963) (lf 679963)) (node (lf 66528440295481) (lf 1044909887320457224) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10846928731713944436742) (lf 983075) (lf 1153055657777070142) (lf 10846928731713944436742)) (node (lf 12953575601) (lf 116559507521576) (lf 12953575601) (lf 12953575601)) (node (lf 7315693605) (lf 8855446073854818779212) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 129754184122388) (lf 3285391) (lf 3285391))) (node (node (lf 8633913990596238000266) (lf 139651063988348) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668971721) (lf 7379535393577343860780) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846282987) (lf 1004403883113906214) (lf 16846282987) (lf 16846282987)) (node (lf 3506487) (lf 1062963872275464228) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110512261111941) (lf 3342701) (lf 140749435174962) (lf 110512261111941)) (node (lf 93696104730989123407855638) (lf 1144024264971190296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070630109380) (lf 13825441870) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507057856721) (lf 6789041405042750504968) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31337759301653) (lf 954870333990141982) (lf 1062963873617641528) (lf 31337759301653)) (node (lf 35738222026797) (lf 7084387480700872769566) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389369933) (lf 8855355991966666555450) (lf 8389369933) (lf 8389369933)) (node (lf 17114816747) (lf 1153049057083326472) (lf 17114816747) (lf 17114816747))) (node (node (lf 22542605918217) (lf 107214598537270) (lf 8781713156148537688168) (lf 22542605918217)) (node (lf 55531042086981) (lf 837761897989619752) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 116556555026516) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 140753326931988) (lf 3522833) (lf 3522833))) (node (node (lf 130304007577765) (lf 900812289282998296) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 8265069181109560524844) (lf 13893214411) (lf 13893214411)) (node (lf 68726792429645) (lf 116012436766762) (lf 68726792429645) (lf 68726792429645)) (node (lf 3350935) (lf 140749300875302) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3244363) (lf 1062963872409681958) (lf 1335435)) (node (lf 12819161231) (lf 13422362648) (lf 12819161231) (lf 12819161231)) (node (lf 15906480325) (lf 116560447045686) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574827) (lf 134154580000884) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112161729888388) (lf 3424633) (lf 140750240481342) (lf 112161729888388)) (node (lf 9076653869361651826838) (lf 131949717749784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023635) (lf 7600896327959819272246) (lf 2023635) (lf 2023635)) (node (lf 16846315699) (lf 8707610875103090622472) (lf 16846315699) (lf 16846315699))) (node (node (lf 12819095695) (lf 107213927415852) (lf 1098986069003108412) (lf 12819095695)) (node (lf 11732417495893935570974) (lf 900806795214782494) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 876645) (lf 1144016568390189114) (lf 876645) (lf 876645)) (node (lf 141304358985967) (lf 882783596854083598) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 97318121808009) (lf 107215269593152) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302181895) (lf 927833890537193512) (lf 5302181895) (lf 5302181895)) (node (lf 66527500509225) (lf 1062965519663857672) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178789) (lf 855780697230000164) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 828755793951522858) (lf 13221798021)) (node (lf 132503030833321) (lf 1080963973643681816) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125265038) (lf 109964048269376) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 134154579509308) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 18253725704) (lf 3473791) (lf 828760191998033970) (lf 18253725704)) (node (lf 106115288719529) (lf 94568603549726) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288921) (lf 918834387863830582) (lf 6510288921) (lf 6510288921)) (node (lf 2023543) (lf 828737102253850632) (lf 2023543) (lf 2023543))) (node (node (lf 10773348923201055662114) (lf 13423370312) (lf 936856487383826494) (lf 10773348923201055662114)) (node (lf 17114325175) (lf 1080950780309930014) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 9372026958916594040896) (lf 1925315) (lf 1925315)) (node (lf 141304291786944) (lf 1153051256509267982) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 10994520700901422022666) (lf 1008922877850550356) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12101532535098123534344) (lf 116559775957036) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1080992018976014504) (lf 90166329311268) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3309867) (lf 114360215633956) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 936856486041649194) (lf 7305658333200028598407)) (node (lf 8929061901273685835922) (lf 927847081589604376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080987069898653896) (lf 139651399532616) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 202317723713640) (lf 17181597904) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1237015) (lf 13087211544) (lf 1098979471933276216) (lf 1237015)) (node (lf 34638576115755) (lf 116558836432926) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 864793391090106426) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466033208) (lf 140746615652360) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10847144912192639614982) (lf 1335420) (lf 8707908145663846449220) (lf 10847144912192639614982)) (node (lf 141300197695665) (lf 11275305000) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906709733) (lf 9372026965513663807564) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 13959135252) (lf 3350935) (lf 3350935))) (node (node (lf 59927477723179) (lf 837756396002066456) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769540) (lf 8264979109117012951084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 1044957720237375526) (lf 15772246187) (lf 15772246187)) (node (lf 3359035) (lf 1153049058962374692) (lf 3359035) (lf 3359035)))) (node (node (node (lf 109962438189190) (lf 3375473) (lf 1044936280431722552) (lf 109962438189190)) (node (lf 101717107957927) (lf 112158239719448) (lf 101717107957927) (lf 101717107957927)) (node (lf 729159) (lf 14228062292) (lf 729159) (lf 729159)) (node (lf 132507057660081) (lf 828737101985120264) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573028832560988180) (lf 107212987924510) (lf 1153049060304551992) (lf 10330573028832560988180)) (node (lf 1423172670715281452) (lf 7822257243650597011486) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 778271) (lf 7822347331036307374138) (lf 778271) (lf 778271)) (node (lf 1144052310303654074) (lf 6272631653468280750094) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 57727112241161) (lf 927843788759089210) (lf 1153052362329145452) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 8265006128515753967656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 123153624793184) (lf 7449927719) (lf 7449927719)) (node (lf 3227925) (lf 747687702123823140) (lf 3227925) (lf 3227925))) (node (node (lf 11879669927) (lf 1008898681950502936) (lf 11879669927) (lf 11879669927)) (node (lf 8634004080183119200394) (lf 8855392013067104190508) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630630956) (lf 1098994318964588586) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3473729) (lf 8560118003799113007142) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p36050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80c7778e7b0afe49c6024815ea4df0b440e081bf0a4600140af46038b8e180a936c1eb03ad17fe32b85fea46f195c91b526b874e0092934c36708e20dfa933c12b027d49963dd88990f4604fa931ceef1dc246262e59188a4c309b4747855b1de21a6c2a586b6a4bf09b4747812b027a49761368e8f24b700bc741524b9dde15fc2e5924a8bff170c2ff52598f6e1eac0e081bf0a4600140ad525783e6075a92ac4c9095d494e2c3813504da3a3c0958145027a152c2ab855b0aba05cc7768ef11dca1a6c1b685490c0e16da928c12b0aa6051202ec05d02e109b61368eb290d72264435524f8b9e184a926c32505d94876381921c86b315941ac524b825e1eac3db815b000a070a924c7bb0ea647fa923c5cb1ddd1d263a4800a8e9b1d3400552458ad6184a921c77f248322643f4523f825a099c0ac81570afe0124777821d1cf548f60ec8358872f0db420f8396a4770d9c2ac847107011f2645487c88f2304043b1c7630f2148e635880db112f1d6c44b52378b8615dc91b41518266054291bc5ff0a5221c4454885c82a315940a852358266054202cc059095d48ce1b68396a463203444ac87b112948be2b7814d82660532916c56f240304cc01d815090ef04cc900475f8ebe21da915c8a90f5548a6099803f0ae205423a9c7530f5d2196294875f10c9489e2e381c0a44b1844911c5d10ba613aa0b7c549004a05bc2a480250da64886079829e82a704cc2b7869b02a6004412d521d9de2486634d86b69b371eb46cbc8ab0f7109b61368893831222460fa814b826600ec0a5476183fe3aa23abc0c904911d3e90b87e48e9704cc0a9463183ea0d66099835884db09b477881f5076b04cc2b783598076054a137c67d1de509b674d81f5026648741368eeb03424862136c1f5241a3b141338ee11daa04b42bd817d04da1c0c7768ef30ad619f430985c10baa3aa41068e7b010647fc3d6874f0f72071c17d81c284db07d49068ec502fa15ec36c854f1d06224c2d283ad24421acc448874b0f5607d49068ec50db2153c741817d0af6224c2d283ad24421acc44a8757101a1684137826d04ce1a8c6cd8d971b320d643488ee506ce00c41da83af0702124441f8761105e22f423e8631177e17d4776469186da00fc2b883928c6321e442e86550af6153c0968d9b0ad618542e085cf0baa14a47778ea90d2247fc38a863107da109a1acce8308020d64772836700620e021acc1f5241a3b141338ee11b320db401f8571072a11ec2638359083e3bb21acc6550cae3bcc77783590e4f1c9c3a2522188de11c477291d786da00fc2b88394912707d49068ec50db2153c741813310d21d3c44986b308e23b9401f91d6a43b3a6c0968e8303ea4834762921d02e60684775854f0db215ec910846f08e23b941b6803f0ae20e541d685a5243e219a910ce9b243a0684775857b03ea483476286d90a9e05cc3518e831b324884772836d007e15c491185a10b4a19541d6839508f6131c77983630e8d488e096886710d21d2c3a787ab0efa0fa40009222a44348740d08eeb0af607d49068ec50db2153c0b9812d1d0600c491086550b42219c434874b0e9e1eac3be83e92447001c06d52219d0600c490e81a11dd615ec0fa920d1d8a1b640b9812d243e0d9c2a7880710ce22441c085a10d661004912521d9d0607d49068ec524123b941b38559006211c490e8eeb0db215ec0be92210d66488c3d5874b100e219c1c085a108021954912c5f10c2e3bb2911cec502fa15ec3c1c12d02b11d6e3ad8782a44305f42bd812d1122487e3a587ab02b148760fa921b826648662b2814ca42f22a43db52158f5a22ac3e5521389360a7a908c4c908f5202e44c880aa41f1a6c12e520d80760674905c13302954826099803f0ae2053a903c8990f4548162ab802f0289480e2ef809303ad48062b7869b04ba00440a9461b8ea6218429446178c2e14b430d51ff825e01240ad51fd8eda47ee45c87929ad7158c2da4b3d967a029c6b551f98d361aea4f8c2b305520ad44f851f7a1f644ac1a4914aa307460c8be51f5945601b462d51f3808a15ec0ad5183a302195c8c151f1812613aa8f7c5610d6947b636186e323d70d3c44f88a10ff947a628085170a2a1cb427484388b7f221c40d45bd8b7e14ac2de51e78a02119c26384aea3cb140422283f70875478e28191c0a3c30f4c1e284aea3bf175c32951dd85e6476e37e86fb0a910fa62bd815c87c70fa424b83e2a3b304cc8ebc57102a51c9639287448baf17642eb84eaa3ab0fec27585d70881474e42891d1916220da8e7c8b110a147361f68408a3970ff422051c98a0a12bc38e84eaa38f140c1d183f7088610ea8e2c1c9046208aa8e1c501089247061d1843ea37f0e8c2808449087546f637c8730a3771404227851aa3730fdc21051b78a0a1b4437c8735043a0bc28dac6f90d3e09728d9ce971d5e05f475a51b189fe131407082b5023246be08091ad8f2622e43c351ab89fe0424379811723531c548d3c79b10b223028d2c5770b9618ba8d1c0eb024146860a485b10365467e2b085b4a33b25744ac8548a337131415786dea33313e425984ed0a1d465e5158c4b054e30928cac0e90229464e2778408a32313e425f8512a31f13bc8c6c4f90a1712fc285518b811a13aa8c4c12f05a207028c3c12b028146162aa855d1fc1) (ReplayFast.packedGroup 6 0xb7c02480830ace19a40af87ad11561ee40df8b4983b2184a293c0231d7a0c047708bd504da3a3c09587af1d36148c0118ebd06023b8413885cb1d52080c73d804902be1eb445587cb0a4e092a3d7c1ff0416491c754424986023b840118ebd049215d43d7826104e2098c74d8ec50416064477785771dd615842db823b05851ebe2ba83011dc2008c75e826d1d1e04ac5a48eef040a082c1088ea91d3639ec16f857b0092020c77581c70ac219b43dd88990f5e055c0b985b6969314941808ee100463af41368e8f025615fc74d81ff04123aa473d82df0106071c3dd88990ec31f3412542498ec23bb41f482491ddd0fa61808ee100463af41368e8f0256081410582111d523a6c73d8b4904e201243dd875302bd09263b08eed06023b840118ebd04da3a3c1f488ab0f421ee43e58b491d5209245eac2cf1da909261368e8f252a008c75e83011dc207fc74d827104da3a3c0958249000605125a4c12b05be077491343e99de61eb41808ee104da3a3c1f48eeb0ac21a0c5a48ec504de494c74d4b498d0615840d585b70f6f14dc35b43e984da3a3c76a925b07d11d8692e87611dd60fa476a451f8a7a1ada0a1c12b02850fa61808ee100463af41368e8f0256147c0ed8ea9040607fc73d8e9b009209c40bc83e9251a050a3b0d25d06023b840118ebd04da3a3c09586791daa147c0ed8ea9040607fc73d8e9b009209c40af87ab11521e7c0ec814317aa05cc122451f80463af41368e8f06023b84167812b028a1e7c45487ab0f6e07049288ea91d36080c13892711cf50d4e0af8005038d0c061368e8f0a3e3aa493c835311321eec1808eb286a71d840b9826d1d1e04ac3d78eb3040e08341078e9b1cf63bbc0ba80490afe3b140af835304c20b0a3b0c7611d36081c75947619daa147c754826d1d1e076c28f8ea904da3a3c92f813f0f3e39ec45482232495147e1008eb28047008c75942e78baa022c92b426f84ce15fc741402382720b9c0118b491da9008e13782011d52008c1368e8f040e083428f8e9a8603083c923826d1d1e04ac106921e85cf008c137826d1d1e0b341738ea91daa076c945925e804709bc0118ec504da3a3c0ba82071d3509be3b0921d04da3a3c6cc8d9d1daa07840ed8eed1d520bac942830100463b141368e8f0256022c04f8027007a3b942ae81ff04de3a6c3d5817524e549663f9887b0f7949460ff927d1d51490692087a2a43b2f5490e830100463b145db8b4705662f1290ec761059a09b4747812b02e6487475492651d36494492c526582e648747548761059a09b4747812b032a3bac2a9820b1dde172c93281c0a4ef174494247618ec22f561b18ef28ec304e476a8b4900463b14770834906022f541688ea90ec205cc90ed25f0f3e22a43d5921c8ec3008c762830102721d845a4c26d24ee3a3a3b0c34904da3a3c5a48bd502ea0b443b08e9aa4c719e42af92538b0e06542db415982561f643ee88a910f61eac3d2815902ae14740008142a43f48fc73d521d804609bc7624301860207ac754430183b2008c762826d1d1e0c049298e9a8603008c762826d1d1e3b540ec812b24c6060c7758209040e39ec770808306920b440df87bb0f6e226445487a30fca487c180803303f23b9477685632439498e0ec925f0f3e22a43db82070416498a937c5cb247d494e0ba9253041a147e73d813f809204ac28f815b0a3a148c09f9293247d147e09587ab0f5a22a4455879f0f7204fc28f923ea4a709b4747817503b204ac77082671daa49bc928c8a90f3e497a8f4c497093247a23f5c87b0fd548fe04181c2a43f07640118ec504da3a3c0958145027a154c0ba8eeb24a63a6a741c12b02ea0562137c26d1d1e07fc1008e9b1dc205d491f40239d66487c76a927f04fe3a6c13e8ee100460984759826d1d1e04ac6cc8d9d1d0600bc94c8ea905d649ec92881d903c23bb494285d5040a080c777826f1cf615fc30a80490abe057c77587ab02f249ce454879f0285494694c8ea904da3a3c09592510f3e22a43d5820524e549ee1368e8f0aa649ea928c26d1d1e3a0c0179250a53309b47478e83005e3b5409581db24de22a43cf9251a4a249ee93d8eeaa4df1eac3db926ea4fb09b474781db025649f294bc52302bd4a560f08ed4a527485c3cf527da31249f40df529182721a6c12d528f82721a7c12d480f909a203a946d22b0f3d4a2e3cf88a90f6e09b4747812b041e491c0e0525184da4944747528982560512943c1390a5e096a942c41709d54a0e2b386b6a5030e941f3527f9d660b1411b82c6a4fb020c77782111cf549ee0d582ca80473acc011921f86be3bca011c2c504fe3a6c130927b1d6604e41368e8f0256008c12e920f1de2156c90f925b0289498620a84eaa43f09b4747812b0f3e22a43d5927d0a6e14bc0d585b70d063bca011c2c504fe3a6c141828104c249ec1368e8f0256004401180c304aa3a0c017927f1de2487c35d846f01b61e0443d87a524c2051290fc26d1d1e04ac2a58561028a3bac3cf857b02f2487a93fc26d1d1e00bc095855b028a1e7c3d288a910f61eac3c080db08de11c4772927f0ac649f293fc26d1d1e04ac6cc8d9d072a478493eceeb0af605e40ac527b84da3a3c09c8eb324ea3aa493cc1db1da949d676a826d1d1e078493a527783b6078475492759dda022c2ea926ca4e7)) (q (ReplayFast.packedGroup 6 0x20299ac11309b6109a999c3ed080d4cc6071932f897e142e27c810124f2142a3c8c4bf23321e4442d532da56a1b7a995c03500f14ca62b086b5264f14dc2db532581c609ea991c503074612ba3dcc5050f714c860bf8f7ea63f01841b983e0a63b11c470f52e5916a209e42c8826a533140494c48578a0a1be43dc478b89f2142c42b885310b22284452878b25c9206e443848b10360efa972c4c5056e01c42cf92e48a1f13e4287531b85321c2a457c0e1115d4c6626282b700e2167c98bc101028a1b8a98ac3f726271114210531189fe038408a530fa4ea0402986c58f069d1e4e2418792a6171fe41a6481991422062984c2c121c14b969728100a383190c8e052c789fa1bcc96353078dc6226c45bc8b909fa22dc38a52f98a0a190497c53058ec21b8a981c6f309fa0c643648714a43f487c241848123514c0623684aea5ff12f4379831b243d4bf615692fb8d8e1b8a124c5070682092297cc3430e61470628380b323814bde03780c0a58b13fc962479389fe0d3c3fc87fd117222843c9889f022a4b9624786e2a5a30c5436182b309fe038497292d08eb3002c4268758a4ff13fc93f52f581c203fa979c06b0201465627f831d23294b2628292c8a5e3061c74a526587464992402c5bf0f191dde4028776a5df49d43b8482b917220aa081c5810ca503ee081848301f54bb693a87fc88ef119c23b43e988ce0fa2975c59f098201bc974c39b077d4b9e42d880306a122164438884a3673fd40c391b2a5cb22e4971c7f9069d4b86071827902fe0402457c6ef0d864b6a334c4ff0cd10a6614c88ae8b830c34070834b0b82218296fcbd50ff54b7619a91b725b14b6e18d91a989fa46a295fd2bf0dbd3a3e27e8e8ea5b3141c078812084971b44282824aa5af0fdc275424b866a092c37c92d30e694b5605080b8a5a719043a352a789f213c437492a6a5a31e4c45b811509ba1c52967c1450dbd0a66458889c852f0a5c2568298a53b4a7436d51a9a3520452966c4610d5611d2965c2f906954b2619a824aa58f1b0c1878e8ea58b04542e0834ea587163c1a652c18cae1c1a95fd1d111391ebe27c84bd09e21eba908c46724211f8645887e0a57b11841ba8472a57700d404f47d391721f4a95cc89d0dbd4ade32392b2a56b3bbc44d483b917220ec24852b38d961b3c2a4521da43a0d3a958c4dd1d794abe35186dea55b140422a84cb0a35200e4028802906f215c17c8836a55722fc418c88710614aa60368100a34f13fc18e91a6a54f1c54778850ea54b16642f8912ca5471304950c5990dc53aa68ed8ea8a53f11ac2754ea986620bbc17882531d514a7624583bea5371ba475e529988a6146a94bc48d01f94a5603680fca34f1ba48d391948a1b12ec286528b8c3a08aa93fc50b01c2216c08a879d900a1e7293ec2770fab22843ea527b81fe49e6429927591421e2a939c5f123011ef61a586f302121fe445c87bca34f469c75e46698cd2045241bc837069549c645888af0e193a0e1898e831dc9163e2c788b6a4cb18fc21c52638dee1bd42a4479b8f3620dc1a6525f8a0a1be419d873488f7119c23d4477870611da92ec46708ed496e42c8856a4af038443052538a0a0d0c040c6410e6501fe03f800d01014946323864d0a91492e03683bca48f1bbc17c870a8c7318cc31c8548a43f13f490f47bd89fa1ef290fc50f109e22e43dec793116e1ef23e6c4b908c21f3290ec857106f216440047cf8f9e20da8e7c6e923323af4778c84f1ddf22e445b4ee589fa1b2418987149d7b13f4364831d0e293aa60ea85489d3705b41504e8f8e2a3a0e45b88b90ff20d2a6cec3a307cd36663d5870a97ab22c4457486189fe0c3408481148f9f22c445d47cd88ea03fc3e5c83711621e223dec115091e1c523dcc3390e5d1ebe385850f0f57473c45747a3814e02fa3c7c8590f351d8642b8859114919a61a585c18f26163e45c87f88a4f1ba4385414180660502290c4c908f10fa61c1847886a70ad426281008603163c2c684ae84971be4124c6d10e5d017609a858f00b9000e0018eb2828b2294011c8590f1d00262af85b680070c0477080231d7a09b4747812b04923bc42ad869300120b3416f8ea9026e080c0ff82051cf63a6c777804904e215fc0af87ab0f5a22a4455879f0f9609340019275028900260118ebd04923bc4349826d1d1e156c09583e91d52092c74d820b04121ebc7778e7b0106071c3dd88990f461f34430824f000600240a2852903ba15dc77692631dd5092e1f48ea900463af41248ef10d2609b474783011dc204ac138824b0f9e21ec3d887bd0a4239ec1088eef0b9615fc1a945218106012494b81c687d3008c75e82491de21a4c1368e8f06023b84095820303fe081473d8e9b1dde09c4024857f049648540af424984da3a3c1f482490a96155c2a98eed1dd619e429081ed0baa184a290c3e904920c0477080231d7a09b47478ea905be149c73d82091d36170413887bb113214822e0c3011dc2008c75e82df24fa3b52290c52102561d82293c3010a4e09b474783e90492154c77585571dda0284931822e8a4f0fa4124851d06023b840118ebd04da3a3c0958205041608447548e9b1cf60b7c13880490106057c6cd81c687d30c0477080231d7a09b4747812b0b82148c3d78e9b04e2149c777820504220fa47548e7b1dda) (q (ReplayFast.packedGroup 6 0x50363778812902f205c45253d9a7b2044aa05c79d114d50264529407a4b6143aa02c6990d6d500e37c8734a8030e8c21c53ff89b210329fec8b527f7496c28853f987da204a9fbc03d07214fd60538116a7e70e6c8db53f182424fbe05580af00494fb605093eb888e0fdc9b353e987364ea28dcc44723714f9e3378734a7cb0cd439a529d80de167c94e53e382c6017a9f0c2530d414f7e36493568fef1fdc0055371903221149b853dd8ae248ca9edc83110a94f662468426a7af0c5c084933aa7ab194421c53d389b6044a9e8ceef10561ba43138713091610aa30ac5cf0c294f3e02881b2a79b12a4220538380da4e0a9e5c0a710f149ee93d850ea7930c6c98853c7807a0e4a9e2c3f70c8610e29e1c42525561c4a9e0d275105d4efe044809ea7770e6c05393bb105d4ef63289220a77720641df529787820efc2389296a77317c49dbc40d09b21c1a9dad30f105d4ece07886d106820a6a9c3c4c30d4611f41b983c1270e0ef20b4c1690da616429d8c03900f54ebe36883410e694abe957847aa6a304249a853ad809a01ea9d5c0e12753029c44c53a78df21cba9d2c8310f314e8e20e809ea7431ba4389539f891e1b7a9cec4d90e254e6e26e8714a733074c1785397a316027a9cad1fb1dde4ac69589194a727131c28d463587f618d421c5391909a21a29c7c6e9271b1b0c389538b85d613aa75ecebd256a466a40ac46107ce0f8c1cc8373102a4744239538987ee194421e482f8f2e20bc44c5369863a4da475e5387891a1b640805385806a027c00b807aa70712fc2cc83c1077e123424580fd08e21b6a9c0c6c30e294dfe351847a886f175c21b83fea5f70abc97d537d86ea4d8a9bdc0e3055e04029bcc6c3254d4dde1cd8426a6eb16449315373908221a29b8c6ab26df166494e536d8ace184a9b5c3f909d5228607988a0a6d323043c78118a6cf190c21e53658dd21c1a9b1c4ed0d56474e8cc91d308e54d86427935fa3f6044a9aecef10a1d4d6e412883881d703ac01253598d864d5e3748714a6ab17c432e53538ada0e4a35ec3f708711ae635e852f0d714ae625c86ab09ea11d43e691d1091e4ae29a8c6f3062e46a29a7c3ed084d4d3626d8426a697154c8c3534981d6033a9a3c7591085187e30f877910854d162b18392a4430584116416782ce4882932d2650db5475642291d5247e4d0e1b993358d4611f2998c16103714bfe3a4877aa5c31aac8cd5227820249d4913526d8ec2144a932c48b077548fe2cc86e4a44f214c2895205822647ce8fd91d9909e144a8eac819108a16641dd848b0dc546de1f68424a357058414b48b98c4e1092458c2ab266122be01c8478915703cc454c053095d22860768024913f0aac970489989f64cd2447c109115d223608492fe910f140c8ea487d8076476243dc331236d21e618d91aa90e7112c93241418aba05022ffc54d0bfd21be09b926c90c704b491f475782621d5a42fc17f23e52176097922690b304ac902411789fe045a0abc12d02ad144e27c8512849b04c4126424f8262093a0adc12d02b5057e096815e838704bc0e141bf825e06fa0e2c12f0389070609781c0838f04bc0e3437d86ce0df21bfc36706fd0dee1b3837a87030d9c1c0442789f6109a23ac46108e911ce23084728a2313e4288471589fa1c52089c4ff0225046627f81188e2f13f438b471389fa1c4a38dc4fd0e3510b627d842c885713ec215442589f61092214c4fb085104f6095813c907b216441e481790b2205a3bac8590ee9207642c881c8ea322643a8477f91321dfa420c8ab10811d36455874c901322ac40447e791561f9a3bec8ab0ef91e8645587a0909b22ac4394825910e20923e2c8870f891dce44387728923228424848459142227a411c8b11089207e458881e904322c441147c191621f02409c8b91041032e45c80ca8fbf22e43ef47f78fee204a3aec7f70eb9212e3fb887c90931fdc43748118fee20423bcc84d0ef11dae426876a8ed321343b447f390f61fca3eec87b0fb91e0643d87808a5322a429443a191520e823a4c8a90e91211e45488788fdb22a43f64695911e1a52422c88d0d2914a642e85289087218c294484190be14a226fc84b09bd20fe42384de907b212426f48219086137a40fc84509bd124641f8490902f21042484815907a12421fac81f07e9204e41083f48743204c1d04779902a0e823aec8170741032e3bc80ca80171d7400547558eaa002a3a8c75100154d0636192db8de6042496d533f8af60576096815c8a1b13e4286533d8ac21ada99dc0e9022b13fc08a42818d360334140825a88ef132423b471989fa1c628cdc6c72335470622591c08a43119c290523b806248ea937c12f24dd47e62b791f8a41f04e490751bd8a0a46f28e5c503239546d609c91b4872b0db41ca46a188d61a82067c46d019d053e099814e82e304d40b8451b8a02146a23ec46708f911e6233847887ff0dc41ff439186da0e421c9c36d072510ee281843a83af04dc0eb443d8a0610f221cc503087110fe281843e8883140c22047358a0a1cd2396c5050e591cc6282873084bb04e412e425f8272097a12dc13904b5096609c82588e5f141439747338a0a1cca99cc33325b10b9e09b82e6a40704dc90151bb899646ea8d1c50723454b3e36192cea66f03c419e81218a0e0482040c5050612) (ReplayFast.packedGroup 6 0x168c43388690a522024376837d0bd21c1a93dd19910a621144288821109e3bbc8fd846128ba12fc27c82bf0546309c64786c701c6466c97d883b24f652ac24c812315ce4f5c9588c3b192e52be37c8327295b1ce439754ab8732164c27694ab295a317293dcc8f09da52b462e844b08a231dc635927b08e24732a56c3b3265d52ae1f380610f2152a62d188490f51517609382bf054628ac5138a25143228b454786c70d56517436f54a789d21082a52c86b0b45528ea2e919aa943154c8c3949fa51a056aa4ec21d0241526e36492a6a4f713b4259927aa933504c1be486d8ed221b2a4bc43308b552561f68428a9270724176549181d24f5c0898a1b014e46f43288a22a91f13a4398548d8c4e1c62998c0e301c22b4a077c0e3266103ae07780ea91730fb41cd88b8a91712dc2608a6ca91300d49d652bf8d564afaa43c5f10dde1c32a42c4c500da4dea95fd2bf08e51f2e3e58472a9070ffc275546d95ca28aca3691f5235e4f5a9adc4f306ea4d6a41ec83d116952060eb821d28ff1bdc39a547d8bf61c32a3dc6ab18f551d6a3d9475185151eea3d8c3d062e2ba2a3dc319063a2b52a3ad475182951e60ed81dd211d51de2b7874aa8eb0c6c5694a8f897a2a3aa39c06d265d51c6268850ea8df4d7438c546d81d2038c4f44a8f896e1314547546b89e611d26b9c3d7079212ba2c2c5850b0612ba537cd73152612f426284c114dd35ce25984b9096a29ba549ca93097e35caa34c56f0d75519e0ed9036a483499c183d241060d51963648bef97de143aa31c56b03f61d2aa14cc83063a307aa13cae7184e0c7464b54178dd24cb69968714a707502436f533181c22bc20dfc083037d4bce26984d1235149f6192924583920bc28d6c0a71e5107460e88548a2871b1c6144c1190ca1ea2604cc250d56309a603c4712285300e364927d117930061d1844b07cd2ff61c5852097ef10fc24b851a8dc31b841ef4bef916e213a5f5c6ab0dbd2fa615f941e97cb46b49eb4be397aa1e5230fc2a3283d13f627e8eef10761c4c31386230c3d2f7e11b933097bb20440054bcf80d602fa5e6c08f00490fd630d83f497970c8c1b24ad181661102567c5f108192b2e29488069593175492240f7976e049c07b4a158da21f32509c6e91d79276e320873092430adc979491ba72a213a48cc447087923ae028932a91d3096c00e8011013d1b8601c92328b8b0dc427540f7a82e4e0c3708a0917822edc09184f90b8a2b2456788e911d650a4568846109da1aac9b186c30dd246643d792a7109e21444298eef23a22f54422871308ea1c1c36f86db0aaa170c15b80f70aee246c41d8ac3075e0b3c2d1882326e517165df8bc709da118407084f92332213c428885323a22f544228bc50d564d8c23a80d301a2246c2e29341123117161b391fb124217145f3491b859a2f2448cc6c30a4e20ec36f86db05fe0adc2a88579075e21ce2d1886b0fd11b865db93830dc22edc368832b10e62f0a3fbc2bf04860d922e2c1090dde044c40987070146029c05285c508061fda439c7390f9b190439946e182461b845088a13142a276c50587392332213c8fd93d728c22832370c1230dc22b2c5648acf2852517ca1346e1a82e13fc07087cd10e62ff46048bcd17d6301c23084f5055e1b1c03686ab02021e1c3c48023107647444528473075e1b82439c7cd01c2505c48c8c0318022fa45e584f110e5246607084ed179e518c5f18bef17a63044439c06d055e4cba3e6c0e109fe1414a0b83ad17ba246448d8c0517fa30245e68c0708c213d415786c70d561f3406980d128c62f7c08486ef27ae1e543cb91d1103e211493a849108e60fac3708101008e21cc2a8857900d62fdc2d183f31092002a5eecbe518062f2c5ff84f128c62f74a26850e97cb2f3ca318be317ca2f4c9eb91fb109e506a5f1d41b109e214c8fd884517c64b845d954638e7251861938c0d8c8246f25e7cc0d179e302ca2fd2e128bb1d848cc545b90b61ddc05f54598476515e1928364a83713b42875383976e049c5e08a0928362efc8c8885324ea20644228bb927062f12a2ac2ff0e19514e2568120a8a305840b38297289f0944012544d862e042442791fb26752f8ea148bd117c6042418b9310a8971f5c3ea878f117a4ac2a24c161168d511e084831b0de6487aa22c6c30dbd510e11b8161036551060dc943f80ea01dc01245b18b5616c42a4543d8eba002aa0dd41b177d50ee03582b7265d506e5e3941714122f045db9199109e21448fd8123157e506c3558bc4a837038427a83ad2836044c05080a727722ef48e38bbaa873194411654379086203c1be54358b620e141ef54338df20bba9dcc82117aa4ee2a15c06b28560adc452943180460402a17c6e90d861c1c36d86570e2550b68cc8853108a1b7c2478790a8570adc2cd86e4a7a7029c9e98428a8371374084941aa853048c566542782462b02568c12315a1509626d840ca84707541785421814e044aa0fc23706c9507619592630e5d506e5ea91d109ea11cc23a870b0e0e00c417f85f10bda1fa4405837ca79304249e4527787f249dc210541986520d92a0bd417142212fc5fe5417897212cc50954158be22eea458c06b1161504e40887a88c9742942388f588c8b192c3228548a6a303a49a85411814e4dda9adc47326b61042a07c8271181)))) (q (q (ReplayFast.packedGroup 6 0xdfa495d3730b4518e609a8133036903be01f84788103049c196800b054603bc25e863901d224ac2788081232a143c427885323f649d40808927254201b462f51958102049c19680ef0c7230064938a2e810302046008a29024e0cb449584f101de18e43638361097a002c151850f232a213c4288853143e47ec410884509924f5c36f8a1b0d460c9c23b8a210be2524426d93d498030d84005846f024e0cb427c80ef097a18e436380e9054624ac278850f10a649d4080884f23f61f4c4ad94a30ef20c2404093d724da1264264872f0df230dc8ca8c2c8103049c196892b09e203bc31c8361097a002c151850f010203bc093832d125612f431c84f106c2143c42791fb27ae518450d40818d8e03a442787d312b6214c93a91fb097a13e4237926d2946040424c80810ef124ae093832d01de18e45168927192e0d8425e800b054624ac647851312be258442791fb27ae30ec193927c92571b1c25e919518ba132472b933b0a1e49b4429492781d21b1c25e831d25e6246e48d850e8ef300a4988811909ae041c08280430922036c1b492fe8c730d840778127065a002c15f81731432505460c86391cae306a31ccc190992042c998892b124e12f423782a309de309c287884f10a2214c777884524ea528c080806106aa18e461486c30dd21b7c37187130d521a942c985770ef2308c2d18c0110ce49ec60e463989de12f42878853108a21445ea884f18321324494892d1256249c237945d182a1be48de872f0d7e1b2c36f86e30d461aa4352925d071218e461185950ef15176494892d0dde49f461185f126fe1c1aa0ac127065a0afc50c810b266203bc25e941510a6143c2788c26a82b0afc50c8127065a12f415192752551475628991d510a54cee27884ef18d54a8625e84c91cae49b445e88532562143c2778c6ca4db2114a2e5195897a49b4950495b825a04c413c495792ae17cca0a495798d61d562fa8bc681df0d8407743e989e2143a077c127065a28ac25f82bf021603bc4ab895b184a002c23782a328da0fa48ca84d3020e0414287932f10a6019c03192750eaa03fc3c080da87d313248fd884f231a13bc1f48c68a32b4f5c8ca933b022630e464a8309014e52c2a36ca2b097e042c8fa932f0202134c3c3946d23f60c2499d546d95ca28ac62d91f509860404a368787187247ec415919527d23254a58d4ab18e913563cc88310f2e13fc26a4805898a16640368101100a0f0226ac0a70736124426a8426a95719448de54a3898a03faa31c82117aa1c1c351925d06e61042a2ed37f233550b626c8424a81f0fb4313840d281e1c4a3dcc69b25050cb651382bf1842038c64384c500160a8c1968c3502462b849eb879724ea04040368c570992506a1bdc2590d3e1a74397432d86f60d841968237057e30843dc8c8b063a427a3dcc00b06c20cb43dc53b9a7721adaa0dc6c7098a4f5c3cb8845255d4f56203837324b91ee64a98951237a1be43dc864709324acc23d93b98ada11e295bc6e90dbe4ad4389527d8c821ccc39884990d9e11e423d856d24c50cb615f8c21190e1b1c196832f064a2b846459351186948fe1fe8024a39f10fc736c4ab0241395e26483e89597174c1ff494b819e00924a3c03d08f1204695987328f0b00eca31400b824e002c63d8c8719121ae41ae83610d5642f2294c6ef0e150dee0918ae080170afc0058c2518fe324c1bd8c95239e031a1bdc36128ba002c63f82bf184a038c25f941b109e47ec415837a88eb1cbc95b873086f70cbc1bd91bd18724f5c063437b8c3a0dec3288c7486f74f4c063c12315c9011e1f6840c8017517400582bf008e309c07182a3097e466442984750d8e21149508c5d25f6164c27c8461109e20ec1cc8eef0fa647ec3c88061018e0dec27ec12315cd0deea2e82bf184e038c15193d7256230ec64b86f9064e50cc11b927d048e09e40aa887d0369031e15f8c2707ca12640918ae727ae4ac461d8c970df20d843dc4047801613b423a945d097e0afc15186ab294646649b1942d109e2144429837300c247ec4158845247e1b7c3728c190916164c1f1812315a64eac60e84432772306a005d45d097e3204278850f28ba0afc60f80e30d8e32044a5894708ea12fc27c82a3109e214442987d3108a49d4950919b25f6315435286a90b2a040407f877918c6031c26c83eb09aa20ec1cc804709fa320c0058c6f08864f52005c0470052038c4a5894707e20fcc420886500161eb41bd40c7a8ba12fc23a89471296320415f8c1f0d8e038c42788510546214c42292a123361a9435492fb0b2a49d408080ff0ef200a43e980c70a5221043bd87ad01b60dee064885f04f1031ea2e8c8109e20afc60f80e3097e13e437685e5018e1194631802901b61e14408837b06c2397473684191cad031e014894b128e20ec40f8047018e036c3bd87490246041c56f47798052208427884f90be21de4203837f100e203429487810dda036c23280c7103d1de626a83ed07de20ec42180470ef117a6206841107de2b2c1bf447588ea17a293dc6290a5117a663e8c8109e2517425f850f109e3bbc8fd82bf183e0d541b0812315be4a6c9eb8c83181a30ca23ad45d097e0afc151817309da4664428885323a22f54422927b0d564b8436f847308ea1b94493892b091e1b0436280d30bd20ee499745e98aa2) (ReplayFast.packedGroup 6 0xc3496255b18a3242a27b8d16f1ee211c48ad53ff89a24ffaad7c6d1067e1cd423d84790ada501245bc6c3062a0d3c96287f909ba22daad6c5f10e1156ae18a95a9a702137498855a7861e4c3490f55a5a12a568e28c908aab430be417b8bc6ab3f44e428c9124ab3b41f428c9084ab37441428c90f6ab3302f43b691fb1dde045c26e9380ab2f131415a86e2904f17d48df91c307d6187420688272b154c5e2629316ab2b435c28c90e0904f209c44455938db60a6614c8706ab2316a42d79262ab1f190419f822ca0673e9ca3c9032a19b0ce437c9244a19331343558c449e1b08c40b088a103960892782cf251e0a076c786503ba076416c86682d5222140ee8649051059e40ea864c2df05a24322ac6c1d70a5a1d2aa41c01d08da520aac5c5f50cb9562610582070e69561e9a9847aab0b08040ff829eab0714b429a85ba9f4342247d081e121454f8e1d393e2ab03422484984711ea555fe18a830f15a92bd61868af4aafb0f9c1f0957b8ac648caabcc04d006a01f2abbc33910ae4b4ca0150d1a0d2434416a912aaaeb1184279881e8dbb1b7424086e4aae7190ca005571a5565252a06c109281955be05691caaadb074c0e4809eaad7190c8f152bf89ee0dd495f528b81424a2a4fbc59b0b3227da57ac30b061e2bd295bc6c3256d521e27b9486a903023ca404921898a24829bec4bb26f94da60749368a9ef0c4ca7b54bf8aa652fa549ca8f15254d8e2599362a5f7131497d537b898a4dea065c46501951a5623186949047118c411475d86d21d721d0c369074155a63748ee4aacf064c47546638b02198a9eac03727a9522e262948a828304ac0a05543898e11e290fc6f3061e4e023f1c627285a1c5a3f0c6e9062a487a171c2e30fc61f843c788bb2a8555963cd8116a47f10fc21e83ab247d558e28688552ac32214330555f8486557639c8364a4ab119c92a4437a3f613fc377886102121224409409188ce13ac0488436aa8f0db42a185312a8d556e1f69376aab30be4a435557929a1aac4b05555a80e22d248ec4f7276d245e48b85f10bf6247248bc9b70be6245aaa9c327286545e62da89ab22f155462f886ab2301553e45d954d97aa1c1a989c36d06e24c4aaa5c4c724b95526355917caa8f1adc92e55458dfe13aa25ac4b50982270a8cec5310a8614fc29c919c829f067c0a748d791be166446b49ab93562722a0cc2332831550e084954186361c54a9fc48f022954f6035932ea7eb0c6c9fa4825904a215274bce971d6a3e940bb8ff4aa77068490d553981e20a7aa9bc61305f617cc828486f811621baa51c2b529451c3e0b08331053d1c2638484d10e1d54d62f9865ca8370abca0d4deb89a2137493f4db79c1236dc0ed8deaaa67003400b809e9c3738246db81e11c3554c65c28aad063a2d8a1cbc03d0ad20e5a31bc63d0c6e152214ec1610539380e70181db1c8d52f62818501297939c628185011cc652f47384e2d9ce2391c0f08dd09bbf04e409b82f29baf17842a4485f825a217a6e4d28d028536e602880789b6336e46d88dc902ea377a6d8c17d030636c26dccdd71c5a05e46dc552f8cca08aaa96d51d028554ae2e581c0aa531a4c1275527a51a055aa92c61d0d15548e0849310aa4315940d38037029d547e1878afaaa3b1da43d3551b835a1a1412255198a0a14043438742aa2f138c92240098cea0022a8ac3db00f9385e6db8d8f030a385aa89c58702e15446028804d0451543604c8095004953ee282850729f65434a7b950fa9e62c62a86d4fb0a0a141c5768cb12a170c6c64c55098f7615fca83c0490ea6057aa82c5c70385540e40c92e8a62f038498b46018b8618029a8c6c926a1540694694e8a9ff05940d954fd89e2511aa7dc50729f62bae18a8313061e2baaa7dc5050a0e53ec654830d15e953ee282850706160c4458454f986362e12a7bc31d06322bdaa7ac04529c953ce18b8ce2a9e3020c0e154ef808a0572a76c5030a0e0224a6854eb8aee168aa74c04929c9539e024815696f30c545bc54e58afe056aa71c655298918263048548a9c3022405a54df809253762bd815aa9b7144428984cf29b311fc21354d782b653562d194d390921ed2a68c04d0169533e94981c284eb060c7d4427384ea123c13954cd8056461aa65c3d10d21532605391f3022d531e0599338a98b173c308463b8c760ea421c54c387ee111c305838f08414d6e1cc861d088148de1ea856300720e527ffc4b526b53ece25d83e89f0712ec2894e9d8a9a48da212c8bf118220c492d842508fe143a748ce9d1f663e0c0bd8e909d3b3ffc0ba81811d393ffe76381771ffd53064428854a8db0eb42da4e97a8da06140bc8e96a8db51b474454bf82f2499a9c1c4bd2705198e33180089357272c2cc89aaa97b107422d4f9fa0563e7c0ed9086a9773e7c84d81e1210d417616a905ca97352e416f82cf209d52e688782d520b152de3bb885aa96b081439854b3888a146aa58c00b058d524604082c6a8db05fc7bd545d897a166ca0ad3050a1d4f560cf920a818f160c36a4081818e02049b9c12313b94cc625e850ea5ff10a4979c4cf0a1d4a8629885430d6d0cb6277850e818f020415f80c702462b4a063c081018e049c19680810016048c8cad27b232a2b6293dc4bf00da144c93c937aa32b132472b926d15b6214c8c74bdd97ba)) (q (ReplayFast.packedGroup 6 0x15cc36195cd0742555c8c786c310b61ddc4299275108a12f4070892106462d7c11d8161057e16cc5ef82972ba20184129825101fa510411280a12ba50e868c7885b0eee214c422885123a2213c25e86df0db60adc64084ef09f20384230946b08e620ec07c83770af2168c1d088668ae7358c64b404ba31e213c8fd83ad0096258c3558c332792548c2b983091429258e8c7885117aa213c8fd84ef2c0215cc4a4d3c912c515ce8c7885324ea213c8fd8ba52bd230f2025d18f10a649d44278eef01c2358c2b9804b2aae1aac4a48c8312421b0c3748b570e2616cc30e8ea902c21b4c1d2859080970b348c7885117aa0eb4277804b12c71ba49e788728097463c42895df01ee03848c7885324ea24846b1832310a247441d684bd09de25a44b28c8316c2259c4b18461259a034406982bf01320254450804b0d7e059ca27829a8097463c42d877710a6211442780e1097a13e436f86db107603e4ae9857900961e8c051943c8ae7358c191918f10a649d44278eef01c20eb429785310b5a15cc3558c8312421b0c3748b570e26090c15f861d02c20a5c11394ad84a251022b9c54b1ac60b348c7885324ea2144070857310e721445ea84bd09de1ba438385fb10e515ce49095df01ee183435c8c8316c24d8c0a483730ae5358e39c92c8948b0eb45188a19242214841b9838909de12f428788511042213c8fd86b7280a1a6c34b8d63148a30526b1d3c92a4630a418494ac948b0bbc184931109b6464a518d4b11ac628ec52184ef097a143c42896072bd229145058a310e720c9c12083649ac7309c27784bd0a1e358caf48c1e9ac7358caaec6ab183d358e4288bd5097a13bc6b186e90e0e17ecb054d63982a52c46148d63183d4736195955c8bef1bcc36184bd09de463c427885110a63bbc4108bd5108a1c4c38386df0db6170c2bb85f7056e168c4338847239a18bab05c5f710e54f3e2fb87069a1b1bbc68653658c0e1522909c49924254a5e9e7807a8c67141439c83270df246f48f884eb0c6618fc1ff437989de12f4287885117aa4d941bc937d2c11490e35591d2877b01b41de4d6389de12f4287884f105647ec4289243252e090435595df01ed343617d947c974b2a5468680e12a460424490830902262e9405080a704760584b018d62ac1313bc25e850f10a22f544278eef09f21aac9b193590dd2149c1bb95e705a621cab03c6ab2bbd21ce429884510a22f544278eef0d861ba429386df0db61c4c17f82b70aee21cab02d4252621580e321822cac030cac50ac73914294d9635585fb26c929165228a4306f31aac1bc55ff864e4e9aab9c5fb08194cbe197955e8fdb112cab943a18fda02e402583a1014e0c7a94bc739064e46f45218af30c3a18fc07093d31989490e39c832706c90ef625e84ef0a1e214c93a881923a60dd494b83bd0db21234997457d8afa048c62443798dd212f427784f90a1e4d8caf487af10a20de48e88bd52bce4b3438381050bf60bfc92180d4abfb1324936457d8afa3122afdc19300a201f2af3cbd523a213dc25b86ab08e6579caba51d386ea474a2bec57d15c557e62b786b68afb15f464255f785da09fc11355f58ca257ce39a84e92bcb10f422083a308bd51fea62947f0c21573e37c84670a0a13ac2ef83ff013e251c3288499280515f6647857d2bc94d0e7779358a5b713ac2eb95eea3e3141437c91f105e115f62be8a288c3f08cc1b2457d81c2573c39e92db01c213dc25e850f10a649d440c884509fe0b34191934303b215f430f86a31ce711ec2648c5910d701b49c3461f81c212f464886c312421b7c30f8b5a8afb1ae4af68e73227a57b427b84bd0a1e214c93a8845109e3bbc6488c7d05fe1b0c374892126c64df43f4883b0e261b6c1bb886b0afa168a9a1c4f7097a143c4288bd5104257cc5e184f70bf63244374870726861042af9c4010c2e1ae4af68bc30bf64602af8c5fb0e11573e19580e109ee12f4287885324ea213c8fd95cf0212044c05080a7124231ccaed8b5aab9f573c1958401186e119c36885050df2500c17884eb0bb6022caf7c65107fd573e61b92c906c20cac37c943305e2094412990cd2bda100430b95cf178557b63558c7cab9f17ec35c91032b9e31f49be8c58abd70bec88855e989ee12f4287846126c61aac4288bd5109e13fc27b81090dde204caf3c4030e0d579664795cb09ee12f42878853108a2144410884f1dde47ec61186c725364f5c36f86a30d5630dc63e8c9108ce11f428286f906e613ac1f59192abc700f4ab655e181c22482aefcbd5104213dc2fd93b6abbb501435b825305dd576e0b0823728715766348847c97bf0afc5ef55d7924e308aaead56d007600d40dd55d381f202e2ae8c4c502021b8c0308593037105be09b81d503a605baae7c2a3056e2d6c4aa9441826e08dc0b081d503a616c4a2055cd9bd61c52ae5ca29055e308aae4d2f524f2463296dcc3726823242387c49909361c3a654c0e125b52bd6188830d19512bae5758af51611571e17c85c0ab8b4b7c38455c389ee0be4aac95c1a5be0d326cec4cb08923672adfc519221947b618a88b7090647b23c9c109061a1e4cad955bd87da029c08995bba74a109aad8d5b1217156ae8fd8eef2b5547ae18882b523d6466aadcc0e1056a22daadbc3150cd2137474755b5a17a146485655b38212) (q (ReplayFast.packedGroup 6 0xf4429053b9a6fa4f3ca6286110d6e174423d84990e5a1f6c513520f86c24af439e83470216012c1ad8363241d4d0e2829203011613ac37b81d6a41f17c42009343219a4ee451382af056e30845ac86d102c20a7c14b849b01da483c23d53b988024ee42f890e7186a0c5c87b8c2108be116c26486512b5d503634d95f8a7734f3c30886f727714f3e2b3856908f94ee69be86b7298a11ec24c8734a6fb14bc29e8610a687119c30b93430df247c4ae782f0a68730d45e082fb211d4cbe1578c20a57b0d1c0858655024e012a95bc4ff281929ae54292bd14d5352e25b84c11a9522362b5874a82df05bc2d785a91d5105be0b0816f111a06ca94ec2990dbd43b6045809e87430e8462f416f8e1e058492e82970366094c2b8816f0c6e089a319c56f24690ef615b8b588097012c57083bd009615f431990eca52f4844aec4633944e322420092970e7257fc24f8632a52f098494b949128b14a5e15780e90d8e1004645831d25361ba445e8ebd0faa1a8ca3d8277048e11f41ad95e305d92f965f28ba8a4fb1e5c921d275124148e6197911497cb2f9449050ed944e322461a90ed111e0cbc64551c582aa5742876c26129220c5c15790ed0e72223c64543bd80960ef45704e31839208aa6b1d3d51f8d0ef60258a27009615f41de8c889aa71b0c65443bd877a30823fbc39b2b790ef6b0083bd0fb7322c4478c34877b0ef4b008c8b0fee1b0c3ed4a318392089a3edc23b01c213142008c5700da4afc98c931718f62d642c982bf02c206e40d987db27091fde19184c505460adc62b8b5900da090c0b0870f052e094c3fb8835a77211ea3fbc6e90d8613dca3d8c7b06ea11cc41a88391dde1dcc389861d14610ef61de8c35111e580464543bd9ac6322c1de947b0d86038426287f70dbe229401189211aa60afc5ac4d53a8f61ae4884836318f60c8c26286ab12a62d6495b81610c3a0a5c113825329591fde19182a3056e254c4a88b59048616cc0b08bdf052e01d403b825304a25104231c025011208921ded2110a420e243fb40b78ee602da1d9c08f04590c0e05880248097012c18189dd076649ec56c43b395ce463ca2f88532bfa2b7a181c04b0afa0c0c1d984bd09de143c4278a2d1dde4a6c51788d1119a0ef439c91c4876728b425e84ef08c60ecc28744638d461aac9088a248767213c777929b23f6214451795df27ae0dde50490cd14350c0e18184bd055e463c429927525ea4dec014884523364bec2a786c701d2213c8fd84ef123613e41bb8d53076620ec230846308ca48e26a9cd5327ae1ce4a308cee86ef463c42982af0d8e03a442787d312b647ec9eb84ef097a246c1bb926d093249ec61694af18bd0c0e8c78853108a466c3518261075a4844a5884bd055e463c429884523364bec36380e9109e1f4c4ad91fb27ae13bc48d8377192e153c25e84ef09f21ce48708e31060620ec3f48579287652921bbc4bd055e49d497a937b27ae211407486c709f24b84619877919060c241bb51c5865e49f25d2c3272379259e4908b7686ef1ce4606404b86ee27741bb857d00962b6425e84ef0a1e0de642d87770bed0dde1bb8379145925260fe809e86f315f4025837706f122362b795dc8fb71a440a487f708f9149e94b81ba86f312f42778a1f0a1e21444108a1906f21004b008a2f111a286c11d85270d4611f41b98691278e00f420885692ada17ec0fe8a088a4f1b0c25e84ef0a1e214c40c884510a22f54aef929d0dbe149c15c82ff0fce1f6a1dec4bd09de28949218a1e86f3289450f937d14590dde2be8377231e216c3bb804b06f258041de85f718b90ef61de8949231e216c3bb885324ea213c777882b23f6038425e892100da4fa45d286c327924a9c3748713169a0c2430e824302c2259a5d2c0e1187a08ec5b08c790212548c089830901420584b01494981c230b49a08c5e877b358c8c7885b0eee0ef42fbc06d01810ef68c7885324ea038462f892112922d4435182bf0e1e11ea1bcc37919020ef462e4379a31e216c3bb884f1dde47ec27796010bee1b0c1bc86e90e26315430e878b00da2d5c11d816114624f246194a318646259e96a822c8bef320c9be8c5e86ef012c2fb837690e701b465b45f7a31e214c93a8819109e20ac8fd80e109de30643c5806d27d22d2c9c38c1d184e02048c7885b0eee213c8fd8851097a577c5d9932f017230a405086c327924a9c60a83090c8647121bbca31077a307a025c04b13ba012c5698377242214841b6838906e60eb43fb8ae70d461adc4b38ae90bee2b521bbc3ad15ce58041bb86ef15be2ba435587af05f658221bbcadf15d21aac8c7936306ee21ca522c8a1264515ce9a188ac8a8b1aac619404b89de29140258bfd242214841b683890fee151435b8967145e511c50d4545a31e213c42991fb24ea15cc8c7885324ea21445ea884f23f61a8c1d684ef0d6e15143668967174a25268c7885117aa213c8fd84ef12912e960708c3d0212548c686892102260c245e48b6101420afc50ac1611e1a0a7a4b3c6cd0a8a14dc39c941c8fef0c8caee404b948a012c3fb8a2c92c7112cab547f78fee286caf48a248fef358c517837914490e862d98bde8097463c4299275109e47ec522804b074215ce2b993c9187515ce07089211876548c1848c970e721fdc5af43a1a31e213c77783ad059a) (ReplayFast.packedGroup 6 0x56cab25c6c70622592612796478ffa0d3ab21c6d1067e1cd2b1fc6d1067e1f329cdc2b5098a1b0c18a939aa3870254450489b8be2226a413c6e5056a571c07084c523861ae4b1f96430f1230dc2f88c330d56226ca1595b518622d3441382311769590e15a95c709ee03842628c2d186601b41ba86ab0f971f2c1a954638e6e1f328e1c6e5056a571c23384c72a8e518c5fe96430f12470c61b8c310be258ec44d51c3856a571c22489310fee19441628c1523865674188820d21c5590eb1f86e4a8c71b9415a95c701c2590ca3188051859590e372963f23d20ad4ae38c2d056a571c070806d06a61e1c8fd882b27d230c2b1fc2b52b8e56e461e559f84721134321868aa8c70ad4ae38c36a87317d42065317a3fa02f2413c4f72c0e209c3b7881b814202f23c6d31710361e328f4c7370c7e11348f4851aa647058411c958e890b13fc242529d8ede02f2242c3ed014e56f40898485142b207c3ca46e58dca31323fbc6d10a024c8c1d184491142146c1fe84eb0e3e10e23c4c73725591b96acf80e109fe590c3fb90c90dca0adc1578b4f1856311460b81090dde579c3ca931102260c2405080a702c208c4a1c8c428dcb038426284ff1856311408486ef2bce1e5444e878902261b9408080a70b2601840368c431b3a30fa3fbd64301c2131caa3929d055e30ac60b81090da21fdc62485f118561bbc1578c17056e2d3c15184f726fe30fc5fe8a1528c61e529dac373081528566158109126e038498881130612028450a537f898a01b42cc937f0e0e564c45a848b103a0efa3fbc73727264ab422687f6a53b4ed4b1f93b501c230ac6248805187e58ec377810909ee03842628707253a226c4568487188647ec95b811307d6590605091be900b20140a2954d86e61a8caa5535f8e3e13aa44dc4f701c21314053954d09164a7436f84dd26be226aaa6c0a707da13dcade842709ba55344164145898a01b42cc8101028a1b729dac0e1098a1cdc9c992ad089a4ed408487f7987e1fdc62153b581c2335c66d806d014e0e6c9da563f8be23122acfcc4d176e10042fd963f2c86567cb2386b9219244dcb20913cab3f2edcb1f85fb08020a8c15b82af169e30ac60b8d0d115a47eca91830901da567ab23c401176e17ecb1f96472b3f185cacf56478e6e4e4c87091390cce0b14b22c6d1067e1ccab21c0e118564d0462756418e6e185ab1fc2fb185558de37486ef19c5528e36382a90dbd48562af85b48cd30aa407486689a1b13dc686424f856a211493a87d525f6466ca51835304ee09ec34980c9049e485442f55a9ab8a0d2a938c6ab0e15253e3fd84dd24e11de651395a921fa0024162963718421de40048c4706223224866833917820bf48694779929e00246238c8b0ef23222ad4ca272c6e0024623894f19121de41258c8a8ef30ad407084c509fe1b0c18a86e90e2a56a445e88c111361e1c3c786df06a603fc3558778ac7b0cc411655a9a3f63bbcad4563b8d464842b1cc831107158de004963681db1b4432081610e6a1bd407647b78a561eda522ca4507fd58de6238c89144e30d4b1ac2b52b8d58ce2728440ac630c040b8562f8a6214e42db55d98a565762aa2c5430a7e0dc4aa2562d8a6214e42da562b8d56320a29dc5330a7616dab14c4410cde10ea2b9c19f0ae5589e27f81090dde579ab12c1ed0c2d588e0fa93d4ac4301bc4fe53dd807e4f72b0fc2af184d587697780beac3714b429a85b6ac3317d43305617a8960c7413b539b8dbe226c8fd8eef27364c42b0ac3db0b794d4e296852f0dfd002609380089a2b131c23d93532a85333e0708c3b2682325a208c5d503ad102e20584cf08213286650831b062e333a650cd15063a3282a05d19b28164f5ab09c07b009a08b2b08c59922d900260048c88ac1f55b41765561aac222caaffd5ff0ad213ac37e8610a68b0f3c9a2560d898a0384a15560b896e4b32b04c6f905e1580e1f5840cabff15a42e98610abf31944a0155e989824dbaaecc5350c21573e381917aab5f0e9c03a83e4a94b058c0da451f8a5a147a9e7c0a7084d4cbe9be9282a57b013403c520f8dd2529253bca9506ea29da004c127001143ae296853d0d6915ce2b781f50299002690795af00120d841ae947b21790026ad783470216012c2f8920f257a13dc200800921d615ca0fbc1f70c2d43aea3d91092302185c11e83bc8ae70d94a3d910921fa0c8c2b94009ab5e0d1c085804b241e4af4200835b06c600242f8947b216d002639e8617219a4df439e800921fa43ac1dec3bd144d43f69978a26a1d74df4861c6d102c203b614b829f01da0972004d47b21be43ac9e790c304b2097436880ed053e05b40b0800921fa166c5ac55cd82d60a7aad7d20f0d7155ae0f590ecaa9f15b4a57c03d2465483e093920ea83b0384a1053b989ee10449728706a41f0d1c085804b0be2483c20092bd283a4ee41ae90b8a79f0b3c61a53b9a79e18442ea85d127720d5417854ad8da21cca2b9c3090ae60caca5686ef0e0e22b48fd952327ae28f2a56ca51055e32822b9d4ad09ba042438385731a2952b6a5688ad0e0e1bbc3748d14a95b47ec777931126b22a6aa52d54f26b1513e0fc8616a83b483c1a3810b009617c423392bd080250749be93cf0c221adc2e985d108f6125624a84eaa83b10047bb9105144e03e48b88efb08be))))) (q (q (q (ReplayFast.packedGroup 6 0x6d2402c4cb0892146a3bdc1fd0bc6103221bd5bb0231103e368833f28c50d4e1a9814514590dde239883923a216fc44e926486a70514207920f081e0d4c0a2877b06ee10da3fbc59b0db910de44186b9086e0acc5118a2513de029c3fb95b50462282221bc8bb1436205453543778ef6103c1a9882d099613dc0a283a3089210dc28d873f06ee0aa420086b9143628a450c85f10da20cd48b7931f28fd0dde1a988150ef620b426584490a361cfc27b8437028a0dda3fbd60725391dee4168789081e0d4c0a28a25119e232c51784b70ef5103e1a9882d09ee05143fb840f0d46552c511837307da029c53b8a2f0f1228a42f88805080d29de05383ed062a49ac45f88c110621e3c213848d023122ee18691eb2b862a1a207c14506a61fdc45d8a1b081e29dc4164bc38df247c41788a8d8bbe0ffa53bc4670a021be427584cb080211ecaa1851f07120ffc35b80930d360ce417a48bba3d6288a207c40f06a60514441ca2f09ee29dc606440f905a11543c487f709ee0d4c0a288830566288c51789ef07da029c18a926b181a16cc20788bf0bc62824418823f2a4a10a2441c82d0f121fdc1a98145144628bc1f680a70d8649ac45e88bf108a20c4a6c86de8fef20b4b1d882d08924e4c265954717fa119c1a9814511061cfc3fb88bb14ef17c451447f789960aa446687f7143122ee27b8437143622ecad482fd14d7433450448bb86120c4450c86d12bf110de084830d248e22b48fd88bb086d28468ed84ea910705141a984f7105a284420088831435284692388ad0fda0fac21b48bb87d6590408b482d86a6051472d882d143d1dee35584f709fe0c54374926b11764744af3960b08e60414083803101aa1decacc891d814a1d22416cbc3105a29ac48e482d89ee1aac54283ed0dca47ac4168831149e208445f957324d628448668a9494d7522c27b8fff14d649ac53b88b7149e29341ba92ae94d722ec45f91d110621b945354a77952a2a3453b92af8dca58e42394fff89ee3ffc9234bc39786483c48ec91d145149ae18a9358978747a45e1920f8d5628925e1d48b09ee28945178375178547ae05383ed09ee13fc084830d0dde045c24287950912207a7ffc2f9061a570248ec5f10b3219844408bd510422472606c315241d2f0e18a93590f9e11ca522c0a70179103e9ac88bb104213dc2fd920f2a9a103a372c3ed28210d4e50e814586a61b940a28bc3181a43341628a44981b1b941a986f90a021004368833525921cd4323865105e2074c102851918192f0e0a283531ffe1e2437285010df210048668bc308ce2ff49cb4bc3856a209c5e18815191d3ffe1a986e523d63ffa522c655056a100452286172b353ffe86686f90a02100419c88b728663ffc474869d0e6947ae96487370df21b4419a87350a0210047ffc6f905e2176c32881d3040a1164606c3ff1c2213aa522c40112ad22de39b88ab8672303244dc4c708f5209eaf68c8e8f97132c1d1844907c10d4e1a98145056a1b9407087cb116e132c32a873f0a36112415a8c79148a325c413889a8f97051415a80e1116e05143728353148a1f2a40ac2fd0bf657141a847cb856a10044138c9723d61f2c5e48c911852026404a823508aa0724265850102160cc47ff92450272094427384e921f21fb4abe88150d7e12bc4558293016a089287cc36f24d51f2e3e582fd0bf657123e5c35105fa325a1a9c14501c2396c3e58c972b5631743c3806d06a51f2e07084c509ee56e4b158c8318be0dd403687ca9cb7100468a482985fa57c2413d62b192d205e4108bd5276d051695786e5028a100435c90c9102e0b1423190f90a32442240bc6f90a021b4419a92c90e6a0bc42ed85191cb613ac8f895ee900b02f43bb882888c70abc60b414588c620140a2481581c2131436f88a500460404030957d007a0f82402c6550996038439f851b0892310c62780a72c9d118e0a286e5102e0adc15788050996038426284ff080231145a7893b126e313c6248c1709e616cc36184552192205403a807706623ffcab681610472094423148058802201460b4817828a4abc62280e109fe13cc23084cb098a43246248455189e1b0c41386df0732205a957c145148a1b927ffc3312c1d2916200888397fa550c9088389280a1adc34d956d05e52016265954717fa119c280954324220e2428f94050d6e377c8c584eb0d2e29121e0c76d0179051637284c51ffe1be49578145055e30fc60b85990da20cd462687350be2187432c888911062074422806d2bd20f0495f90c8828b4abc07088052192051461f52af9ffe1b94b2984011a2a1b947ff86b92192312439b92c9058a44227ffc4c51ffe313461f8c4f09ee17c42cc86c30dd2564c86484c726fd3ffe37292af05460adc1578b4f189a312461f8c4f182e1b0c3748239066205849dc8fff176e0724113861d0c86310c1f6839b27854ee638786a308f643227ffc5fb1ffe4ee462292bf86e6550a957c0e1098a313461f8c4f0d864afc62284c700da04043b188a7255d345626389471a29594e1578c49182e594639b92c8ab6f1b0cadb564f8c4e525441988310f3a22fc08984dd27191b8622483a309961b846ce531f8ad2157c1ef4827898a1b7c44e88a523a2008c239931f020120160708805187d1b9637288272c9a30eab25c2b501c2592ab26c2b501c2) (ReplayFast.packedGroup 6 0xfd649783f18c364d1c3f8806726f60c821ddc4bd0a26214c422885117aa213c41591fb14ae234c46a8a4d09e2029c1dd811327d24ea49e984dd1492122c53886a30d5611dc52743bb814e13c425e851310a621144288bd5109e20ac246848f01d2109c21584db09b20fc431294c914e20c8435286a90c361fc2172c32f097a2614289884f23f604241dd80e10226028417283f70ca21104254849d0e660d8c115809d26850b9625e8513109e47ec08483bb01c2044c05393d7183a12f4289884f23f604241dd80e10226029c63b84f1097a144c377884f23f604240708113014e0284429927512420cbc42a888510b61ddc42287df16aa08dc0408161052e08b411282470c3a06f417283f50b262f7c03080c087eb47ec08480e10226028c05384010cb217942f687030db6121c95b836b1286121c36286c107ea4ada1ddc4bd0a26213c8fd93d714320eec3288a3f07ee042419784bd0a26214c40c884f23f61b44399836106c628e408980a1088208b41cc816113ed28e606f848d2afa27de4fb84bd143e0efc03789ee8777142451c83ad08ba288c2cc84bd0a26215444288531032213c41580a707364ddc1dd83eb06e610842f18660947312f4289884f23f64f5c0848853108a21445ea882b14a628e45218a35014e13c43778113091a123c2158a710d461aac23b8a3a94e34b0436d4a53821212f4289884f23f6294c08980a71445294e50f8a23065e1b4406f848d021212f4289884f10561f7c282810b014e5324213842b09b21874b21873309ce0d841b1957d053e0a6c0b582471946294c5028a711ae63c4a529c4e70c3a14145298d7316e5328e05a801d23692dce11581bd05ca0bec538809d168d29c62cd8f1494a73c4c845821505a240ba500c651147d261625e851310a649d44c28a0114a60384529892116e60cbc3288237147e33ac93d8ca30da205841168227013a5202500c4bd0a26213c8fd93d7130a214c93a88191846194451f832f02120fdc368873306c20d8c50080e11242044c050822d02c22d6a500c65114e2340408980a1088208b41cc81611401340606f848d2afa2806b428a00947f0fdc2219400930b12f4289885324ea213c41591fb147e1b441958d09130e26145298d0101c224849d593e927a62dcc1cc8ceb0c3a0afc399873506c61bdc37a85b102d2498cb45c6d102c208b48d08d19a902089a684c4bd0a2628a4084884f23f6038408980a718e528fe4298845109e47ec51f8a531a32328c970927b1a12395c6754a3f82124f5c51f941d19812fa61948be8ad1301b405f52f38f3247ec418884f25e6109ab43c5030c764a7ab42c06f0b3e0efab41c4ef0a1e213c8fd882b27b1530e32894ac9423530c5085681888e0fdc31d8503074618d494f860b070a46e294fc54923b64a7ab3fc6d106561cca9ecc3ed014e4f62b3ec0a126cd59ee08993d309a620ac427918ca77311449dc52ff8f3247ec418884f25fd35761a3810b00963572b3cc251019d59de27496429dd73bac7ea81772039558e2cc9562a7334e6401252fd8b364bf274dc3311d3559d60b081b0ace715a491956718bea3102a79ce5b29e632c2b37ca1d056e2d3ab36c02b2cd7155c0a1563d82c258f2b34c2a9056a28f29f2c6d127c9561e0dc81b10b5e1d2a425c84b0f692de61868b78a813561c23c5407909e20ac8db4b9380122e4a718c3311c614c1ea03880089a31b0c98386e309a25022983c6c3260d599e15982b513dd599607483110231598e0048c6495eb0c5457a54c1a982197a678c30d062a33c2534c00914d15986351889a9803300450c565f827204dc176565d80ae05c2b2dc5690ace4972419c8330f3a044a655c2af001232aab2cc31724fd595e29a8612902f13c425e810b009617c4287881710a15956085804b18cd594e2a08612ac9f03848d7811297771bbc4ab8bbb2c830bec386527f89e249faae4c4f12b9158e666c93411a61583e026802497d712dc5f543778d560dda6cdcd9b038d582e07080e91485581e0158142abf32da44938ba8a7ef106c9fb55f1862203a496255ef81420462af6d1fd017d563e0b0958ea62f4c5c08b55e989ea1f4635592468eaf0aa4188834e81af1d5c06487d10eb6035c06a803126c557162988024ab87126423d55bb871e11f2ad5c6f9273d56a608493f4ab370bf41a655998aba4a223cdd2ed06a104563cd8114ab274944b21557d82c21b4419f829ea8c712f418a86c301c256ac6f5884f28c646a2ab6c4bd07d1549624e84eaaa1713d492354d9856a1702a45c65118ed51fe0539564a8fb152430283f903aa1782a31c4d30a1d4f2e35c93c389d250141c7856708414ee623b83830d6e15841ef53b789e24e0a9cfc6412c854dfe241939ea63f17ec9ff8778a2df55cc8b752bf81c2044a957c4f70e1a1364203529d85520ad450c526b8c7e22ea932c6610eee222a907c6d1066a57e272dc31d2a1513ce1ba8e5a86ef13cc1ba859906ed45be8668bb29fff462c1ff4e5b896e13cc2394d6587da50e25e1cbc309d5303632086511ac92ff6ad38c34950f0cc40b08239045910de05383ed086d29de0f790ec919f07649cb48bb8da20cd4a0147938b360acc3c9437789820dda441cc7b0d56322241cc375223d1de627b82fd28f90d4e27b9246801300241a98778905b1b0c9e5481582c2)) (q (ReplayFast.packedGroup 6 0x466c60e43f1a336307a1cfc4dd14e10da602386f9064e0bc446a88d30cb20fd43518369184631f493d847718b10da635486a50d4612f41f4885324ea03844908845109e20ac3e991fb064e50cc12386f9059a1414388834710e6119c23b84eb07ee24bc05393d327564fa41cf839d0c4204640898369127a041c08283f0925f314c93d8c1c90e75574a58887316ad234e32c84bd07ea0fa4429884510a2474427880470df20c9c17881bd059a1c441a3846f0d564b34970936301a20d9c04e80f711a6308a46ac3632969234e25e83e910aa221442d877710a649d44288bd50f8213c42f9866103ca1c1c05e85950b2e04ac3768deb0dd6029405183f08cb312f41fa83e901c2213c41591fb008e1be419382f11bbe4b249f283610c3a4f4c32c47dfa866094c37c93e50da20bc410b829f093620d232cc6d10136025c10b8651053e251445043f587ea28b22f6c0a707750fd602386f9064e50cc282850907ea35748c8885110a6208442285ed0fbe466c65f84ef11a6332423384eb07d650e432c48d3a322214c4229275109e1f4c12388d28fbf17b407080472322214c93a8921108a213c3e983272866091c37c84bd0d46587c080806d11a623543ef83630e5e126423d8c8091ab0d84a5895c30e5d1f7eb0f86a30fbe484462e47df9746332436387de91a7587c0708921184e1b1c13c815511a921ce36382af0fbf471413c4659a19a2f4a312d0cd01ed17b607080472322213c41585ed0fbd0fd6023919110a6216c422877707ea466c439919110a6038493a89210df20c9c36892c906c22d7c4b0862487eb03848c8885324ea248442d8777108a213c3e983272866091c37c85050d46234cb0f88730d8e09e40aa88d507ea119c32c43f5ac3e52c41fa8ba291ab587c23794b107ea2d7a439c0bd018202840538873238e3312469d191109e20ac8fd80e10fbf1be49f2861d27a6522a32cd26108f918966ef809b012e51421fac2372ba108f615b945c80ef0d1c2848816808f12f42848077008e0fd411e8513109e216c8fd877727ae0cbc3128a430ca21b4440d95f28c4b142425e851310a213c45ea86ef0c4a208451096270be21c1c3518a25276a11f2312c3470216012c53e423d87ea04240238077097a1424070823d0bda4f5ca91811306124644429927501c22484050862512ee25d45b48651046e08acaf984a90d96110421f84e907f6480c22f8731256616c41b0814903760184b0f81008c4b028424345eda3f617a64279190847b03841fa8109008e01dc1a384bd0a12042c1f4927f109e214c184831723f649d40898921014208f40258b952bb632ea11ec3f50212038425e83e9109e47ec089885324ea13c44288bd510aa2214410927f062e0c2402380770a1208f2243c6d12be908f60508921047a17c49aa861d2be612a4b018440847b306c5a98bbb047a4ef21faca1b00ee011c28483f5090e30ea1fac34702160fd2243c0e1097a0fa44299275124221144288bd509e2108c3888347090e02842f4919b0c4a17c4aef87070e1237ac2f683208c4b32745b6861b8656576a2f4c0e1097a0fa44299275124221144288821109e1f4c8fd84f10d561a94354861b24f61b1c97d82af26f616544ad8067185e17c420583670bd1186e0508c2f0c364c441848b4d2bb6305230dc4db09e22b3a243c0e1097a0fa44288bd51042213c8fd84f10e2213fc08c811309ae041c082848710a649d4422884f0fa612f493d86c725f60abc9bd883b0b2a256c031806706d250f2243c34706421fbc3f38c2f09ba136c2f8943928a9011e03b8347097a142408580470212121c0258d5514fa029c0709204890f042425e8513109e47ec243861b15165a0c540461b8212038408980a718ed121e25e8513109e47ec429927510a204242788487097a288cb418a20890f2f549eb810901c2248408980a70dde121c38385f118c1121e35186ab18de30745aa82bf2afa126c23d4047868e1424085804707eb012c67b4047987612f42898851104213c41fa8a4b149a17c402343f5897a144c429927509e221144288bd5109e20ac8fd8711068e0fd40538c3087eb038408984dd07ea1c1c2f88cf327564f4c2458a7087eb03840898105020e046435286a918624eac9e98369073e0e7431083f4884f01b49b743bba7a6123421542e5aba603f203bc2e500ee286a0a3c5f30cc101de4c282e500ee194451f84bd0a260384429927512422d340408147185a49ec60a4147865e590c37a90c280ef0cbc25e851310a649d4422884f105647ec38883470776038403b8d05132226344b380a727564fa49e98237022604641cc848b073e0e74677861d0c42134c0838105028e466c36d9383194e164c15186d102c2590cb459374828f262c4c786a308ee342c35686a707e101de25e851310a649d440c884510a22f54427882b23f61c441a384f1084e01dc673806d0b324dc41df8cff09164e1c36d4077897a144c429927501c224841a38711109e47ec415885117aa2114278842716de08dc4c0897f065e215444284872336327c0b082bf2afa186c050822d0c3a54d45ed8f0d00ee051c0d8461ba33613c40708113023213743d78707064217cc2f6c7ef0fce0bfa243c6a30d5611dc67f442781c2029c9d593d3022604641b4848b073e0e7431084dd020e041453886a50d52) (q (ReplayFast.packedGroup 6 0x249c3618509068e042c0238655009612f439785970eba22641f486e9254e213c429830923f620ac77792752cbe1c4c490861d11a630745a593e9275630641cc887291a7111c232836f0d7922660708927097a14244ba897708ca33140538513109e214c8fd882b24ea4fa444c8921196e0e64afc887388a20e0c26488178b660f7a3aec0e1124e1b0c32a84ff184e0da460f4597808e03f439780e1097a165c1f4884f10a647ec415927512421d7440b884386da4a8423e48178136395c191965f01c2119440b816f857e0c8c11d816e902f2d549f48b5082df597c0b0816f04a20a5a3aec0fd0d86165c37484bd07d2213c77787130c3a038442992751242216c3bb84ff008e195428483470216012c1b4872f064625345ab823b057e0584b1e8297044e0284129825128825a2462a4597808e03f439783232cbe1d744b0846501c212f463b8513109e47ec41593e90b2d1d7607e80470e5e320404e8097013608ec19180e12332257c4b0885310b649d43bb892116be0afc0b082972b0e094403080250f4601341d08c768e5f03849a08927182a03849a086c30a120d1c0858655009612f427f872f07d21ba49538369109e214c42d83091dde49d43bb8713124218743ae8b4d0476058411680a11cae5a2461647df87ee24623aec0e1268230ca397c711199d0da625e83e910a6211442891d1109e1aac36d86df056e0da2232c4670a060fdc223863b142103f607e8465145d1ade28192d688cb011c39c846528c212f451683e9109e47ec50d93d714311896870910503be411a07ec6b701fa189464b40fd8d6e14241a3810b008e19540258c6d0d6e325c02380fd01c212f41f4885324ea248442d877716c2026c04e823b057e05843ae958700c201ec3d1804d18f20e86321963c81fb12f41f4885b0eee213c8fd80e10e5e03f43ef8e570c42317a07ec0e1097a0fa44299275124203f4030806d07422d82397c0e1097a0fa442992751242216c3bb884510a2474442791fb09e258ac39787df02021b74030859317be2d823efc0e101f230f43d1810918f24fb4089475d8b662f7c03087a318f21d6e1fb87ec8e5f4b3464146eb8a060fdc223863b2372182c302929e8d6f119402386458e720cbc11d87cd09321b2c1b28835296115e6040955e88cb5804023c579145215e402384652bae3242232c0e10a1215e402384bd08ca0fa439e885324ea24845f48b5a8c4301b49134579808e14242bc86210e7a300427884bd0a2621544428a2f0d864a9c1848be913de166ca2e8661054617cc1b28233141118865168579808e1424310873d0af213c4070943b097a0fa44278eef0c4a4a6c9ac8b4b06120204a0f4625897a0fa4429884518524b8493d8c832bfa317a2bcc62109e2011c284873d01c250ec25e83e910a649d440c884510a22f544278eef0c4a50bc35586450af258ec5f48b508cb34844616464597d22d5a312c4f101c250ec5b085090e7a2fa2310c04708ca325c4938c268b2f395c62e457990d6109a243c4bd23a9119607080472322214c93a89210a121cf45f48b5e87eb44ac3819170873f107420b8438860702b41814077882613aa023c077008e28a21b4c4f1097a11849669363107600c42a88579075e168c1be8091901221a2023c077097a0fd41f488511042213c4158047090e024451095df14d5024625e80470df20c9c1fa83e910a62114427882b10a2208403b8487073e0bc4a19850511aa024423387df09d612f450c846525fa1a6c35b92910ade15b42b089ef002214842934091897a0fa4427882b10a220842438855110a024437c834727ca18741b4448789e21be428286a30d56289423384eb07d61194510957314d511961f5847707ee287ca088a2287e31d6c4214369aa6a1892048c4bd07d221544428853108a21445ea884f23f613c437c832705e206f41a38091147603a436386db0b32433453680f70be654d4383861d09ba28fc08980a71509024625e83e910aa22144288bd523a21f042788347259a4d8c1b38031013a03dc2f987070cc2079437686eb0b3616542cb812b1822050a03bc3470a120da4b2a809106d212f41fa83e910a6211402383470a1201dc40b919b183501de1f88467064e47c437c82f10a0a13ac2ef83ff06e212f41f48853108a206421394331bbe4f94129864500ee31441c4852087e312f41f48853108a466c93a80e1124221441a383f11836577c31243f1897a1be419383e910a621141cf8855110a0bc4a198ddf068e1b449f282510c3a54d407b81cf00ee2d4c0b383470a12026440b894100490e7e15183610dbe1afc397409186d20d1c284965507ea0da425e83e910aa2214428882109e2011c1939433048e1be42828509073e0fc423384eb07d602448b78c1a8123119c19391f10df20bc428284eb0bbe0ffc9f28091090d0fc635586f9068e557463193e50c3a562c312439f8d56038425e83e910a649d4422884f0fa647ec27f927b0d8e0abc97d937b04f2572442f859500c6019c3d687b50efa036c23281051076044c053875c86d312f41fa83e910a62114427882b23f6011c37c85050cb2234c1b4919b073e331c23384eb07ee33049d5848b2b961b7a1cfc0e1097a0fa4429884510a22f54427882b23f613c437c850507e2119c27583f70c42029c9e993ab0226122c1cf4621908a) (ReplayFast.packedGroup 6 0x126441a4a7587ee0424070952302260c240508a749487042425f80e114864f5ca91811316d20c240538d490c420a8c5a84a43a3f6213c5218d491f6635b2521d1fb109e12fc521918d09e2353a5b4c10927ae044c053963f198522664ed810901c226440858509025217141ad83610e72226442791fb27ae044c05080a716a20d6c44c885110b62f543bb8b6916da576c060806d00d62e325b6ccd109e2035c04e8bd096d31ce46464b518a1211746a48cc300da1b44001807f02ce2a7601a807a94ef171461c4a758ca229c69e6873294df122c38d4a43814e290a48ec0a3123929ae0848eef23f61bccaa049db8b8a0b9461c49918b8a29dc2e289db05ca2d4454e8a7123f6264453a91c6932317142848a6f0a2621445ea91fb16da29ac48c873d021604a41a38991288e2a8c6c48d8501c2188406b83290546187c07b49db8b8a276c53bc84f113129d60508a771871276e2e282e516a2395c8fd8b6d1f0621445ea84bb14d6142439e810b025226444ed80e12a464f2431083091b123614151836509e2035c1198c12932347ec5b68d1714ea2fa403f85bd13222dd254ec0a71132213c8fd8a9d1a3a347c9e88d1696a30b942e28b5107ee111c5b487ed12321424537850f109e47ec5b78c3896db354453993c919d92da65a88b6d16d12dbeb3e8a778212045c089831b14ed2db622393c308f6125c9e24b6988ce1ada535ca6b02122da48fd884f1f0632d46a791a71aa12da69eb8a412792334a5a8c2e50b8a29c444c884f23f630e454ec0a702124fd40898a7781c22a8a53acced00da2952538cd031ade53f46b64a6b94aa32944068d1e94a745248a3865722891c3e074870e9473029c51c851309a6133c23f8117274a4f3a419c4831065293e26985109067029c4198428949b19445084a45a72a305a4c7d395131d290e1cd92f2947717146494a398a22229c4274a238c9e1102508c339280527de8fd8eef0e2e1c6426e953e93b7171454e8aa30a121cf444c884f23f63bbc9588a411cae2fa45398a030b7a01fc03789918b3a3bda4c7c84f0a21262e0368b88930b05940dc4981a8ee56ec3a5497f8dd21c324bbcd89101a33424bac06d1719259e236846b04b5256e152834e8fc71c6424587e292870d1c094493da4b60fa2497c6e90e2d246e3c3810091ab471c1088a3e85cb0b942e28509021604a46498a2b09e2463442d88550eee221464983270df2141486688d5178a3234a9a861d0e6a127c27583f7148a31d248cc4f109da35da155c06b0555235639c89da91a7134c98848738b8a312a406c4bf01c20c74364891b1bd6134c8d4470f8d9246a2172c2e50e1e042c28481290b8a28ac8c8885b0eee142439e8be9101a2d72387c5c50e1d203603580c08e1f32546498a2b10e63092155c2ab02010b960858509025217144698899109e20ac8fd83232cbe08ec4068c931456257463a84f101c2029c9f493d32752316c30e839905ca2d7415f870e85cb12fc070885b0eee214c93a806b05ca54f2387c4510e1e16cca1a81691d51234e08585090252171411d83252cbe203464a8c93184a31d437488cb814e4da2453c82b23f6029c08c8117091a4d3243cc0e1023120363218879101922662898511097e13c4550487989d2111c35e863b06de476c30584210ac61a2a439c4f1097e246a406c50307ee111ca9286bc88c7118c50e47f789da318a3ecc2b514411d8e15a8a2e8ebb43cc1dc90fe8e5f12a421f46a988e242822cbc5ad0b2d1a5601d8a768b9347ec41096048b8b042c28480270251165e2d3854889131aac15943f388d21712159c2b30fed039e28180e687e30fdc21e43afa33628721b5c61d2a690da637784f107d21eac386416faaba309a086c781101903f6276847281cf0fdca92844081af1bbc2f9964080970bdc1a6404785fa0d42013c50902160d1c023865500960da4510836901fa011c01386c3097a286c084831b10f2532495380a127d62a2a013c04701fa0da42cb83af004e28b40728489059a0da407e89270d8612f427f84f107d21ba4953884f021a3bbc409871306d6172425e83e910a6211442891d124b613c44658a25259a4d8c35580d700621b6c34a80d50aee15441f84027945a03940738489124e1b0c25e84ff09e20fa437492a7109e043440986c30dd212f41f4884f1dde1c4c4298819108a21445ea84f10646597c30e88d30b920dac37486c311962344511862b07e61cbc35186a50d5211dc9a38a1f004e4bac0b789ee8e5f0c8cb2f88d314462344465823b068e1b7c36d87070b26178c3458451143e4bac15c89ef0fb205bc0138748875f011c07e83690b2e0c8c27f872f145a1b0c25e83e90dd2213c77787130c3a08ec25e83e910a621144288bd5109e13c4512846126c61aac41d87070db60ebc2f18593143e1144345472facbe12f43ae88e308ca2a2c289884f23f620ac9d493e907321cbc53a475d8d8612f4b2f83e90dd2213c8fd882b1dde1c4c30e88d314464fa49d48a1f07321cbe23b84c9277214bcaee4597924e28621b4c0fd008e165c07093410a120d1c0858655009630bc28483470216195402580e109fe1cbc63586c306d2318a397c0e10e5e1b0c25e875d056e248498c92750ec6214c45383e90dbe58ec6a3475d96a60afc4a08b530e1e251c0b7472f924e306a2cbc0e101fa)))) (q (q (ReplayFast.packedGroup 6 0xa34b1855418aee168ca478866aa7f00f49309396aa53158490c4d5d825e020c021874881b311c42aa80d886b307641ac40d9819203642fd8d5caa4b1a1c3a354d582fe5352a89c035257953562bd83b9005a1554673885f0bea5352a80c1d9241553f63438244a4d300c493454ef83b221f2a6bc1d90295534e0ec93d4821b48ec01884710219533e0278078a99305e42bd804929ad52de1e8807aa96b2de455354b1819254a29a6c00701a922560ec83b48d5f156c1dc8185269a1e943d4889510921abc29285a4a95f00f41c992112465527607c8a249993332443453e38af64f8a0a7c037029d21b62d2886d00e5523e915885e821b043406e548b875a01ea3c6c0e1098a0ad42cc806d0f1a3892127c6c7049d5206adf91148907120c7125479862a27da214c79d11861e6441880a70c4e10a2a30c55d06fe504c0a0545d89020402a2ac2b52b4d514607584aea5870c549615441862a29ac17c930aa87b042417c8114a86f0e6c215543587da55ca955d2ab2331505e27684f119012fbe25e86c309b2133c5f74b9585522e5225bc4b70d561b0ca0b4e1f9c0e1c0c70f542f856a4382a15d2ed01f529c6a478a70a83f178c4bf54159a021442a08c84517d517662ec83fea80749d4b2351af81c20ac48d753f98ade486417653f5827204d414b4bd18aa22f429f6c6f906760bc2823c57f0b96411a9f4c1f903ea3f5a9f2d22b242e47fc29188629dd706ac2dc413b82763e040bf8eea827704ec0c28eeaa7c7056ca6985a0a7c30c540708436a7a73ccc73dce7b07723cba9e8c5c500114f162af8610a7030d0c059873509d239b422052c38dd20bf49619380a7870584ac786411a314ef6391822ea7730c441868ca4a76b0be464953ab95ce4ea617c8ad4a74f11ac12e539d989631049bcc00915ad4dd69a18ae6a6e3555c4ae51e189ee55ca84ec5050e3e462c8f084eaa133426484e865721353ffe7ff84eaa6df533c8dc536b8a56595a875d0eb26d943268648c4aa69b156cb03534799260be461c53438d562b7a413c82719194b6e282871f25b547862eb842f07fd160e2c191e10b794c6689391230cae4492983cf9d28f240a28d7c06b097246bca9152ffab9e45f297ed13d0db244ca0ccc1992a254bce014854f077211c41bf80910b494b8601594ef251a461a96bc6270dd24d5443f91b790563bbc8db848b0e252ffe2fd85f117fd4a9e25f92a6927b24f445a52cd897634343d5832c85c71bcc084831b05c54b2e25e9378a5834dac2a452b1888a0fc2741c6f31d05225e07088969e2b13c425f93071e2908861109338a55731bc4274deb867a37aa954c0e3055e03fa741c2a71d054a8689c8fc703ba415294ed4530e694a4615a92c6a4ff57044ed52498c1615225edc32d17b6213a91ac367286d48c692488629baf11a423584e509ce375a359c5590d65262e918806b131548c6b108a6ca40b171ca7842818b7a1584140869b0b6e161426486baa403157c5a446b388e249a491886b2a38f126c14591c6a3e7158ca57485983c221620e2c5c7038947562b29200a38f01740b8805b095d4716a808142a373077442c51a9805e469e0ee91a6801f005c0078078a34f155c944879f242e171c431516fa2de00bc0198f5ca2df3d0c0188fbca2930f5c2de51438ab600bc0a150f38aa6050a861c1750285411e0ad800503853c561538b949e1b158c2dd4ef18996146a712c4c3255137ae0788d85816604826b7c0a70bda0f0244bc10902291ac636496168c07077430140d9819211c434980d9112e1ac26aec0d9021a0e026aac0c901a9352e0bb8ff69a8f3b7c1dc91209a6f008400a809e9a2f00cc3d08809028217d41be4ab795762adc2f88ab09a1712f4a0a4d09a45248d42b283e49a0f2f7c680d4b7017933fe19d93a7237a12b4a4e4cf78d86450a675c1332b8a48d2673c55110be0df440487ac999f06a403c4cc98aba331e3d0814299831be42828bc28907120c24683be87670ecc0eb4cbf8bba075a65dc50707e5328e4b38e24993f320c778921e990712f42894c6f90563bbc2144c558d564e6a36fc4c5056a1b7a628c03702a1304e1a3929d232d3006364827a97bf13bc2884bdb89f613bc9fc4bd3a9220b12214c42b0852122c9ce4a4f8abe16ea419c84f1dde487c42986c301c60c4c127442d8bda213c5278832822f046408b848d091e136c26e842d25561c6a5e8c3b906f92eee0ef885c972b0c2c9654b89a5ce14425bac109061a045a5b9d2632b252dbe5b7831b061a34da5b7ccdb062a341a5b6cce30c4e33722f6c82b23f617b223fc79925fe20c423f842a9067144428984cf10650eee05391fb1056229c18487330c3a0eea51cc8a7109e28e206bc4f101ad2da68f9952295eb01d49f14aeb95ea2baa07ec4b301f92d4636693e094eb12f46a54a43898a50aa3f0c4f10fc1276e27b9558913312fc07089db0212226452191c701424812521c5c51322276c53a8a4323f6213c44c84bf0a1e395c48c4a43821212fc070810b27ae548c0898b690612029c59e8d6d198613c4368850f0e66215430e88852a6a290a53ac9db021203844c8810b0a1204a42e287392322213c42891fb17aa044c0538b3d1ada13c406b8a43813a2fe244cc9db1322042c28481290b8a22645218a7523f6213c8c68919065e194439887330dea) (ReplayFast.packedGroup 6 0x25848ce86c30f5e236c15a9557276d1ebe65d86e7233a1aac27886c3097a143c96587af10a60d24a08490d921625a2462c8c51351242e37c8cba920b0a9c951490189de120424594070a1d23fe0c18e8891fb08d4718442589de0fb421291b70e26213c240850e91f321fca9a404b809624ca1f9c6f90a0a0fca23fc0e1014e11fcb3d404b80964672242c4f709091f4635589be8097012c2e287d08097012c4a9459f91f216642cf890a91f326b42cd890491ef236c35588e291af271c35589d6918f270435589d0918b1aac4d8404b824e012a3e8c8f30246012a385c611099b0274309404ba33a24ec4a2804b02120c34a3f82f92c9a238a025c04b099a132c385919d12760db41b78125118a0ad43e8851907be0f84b1781af035a56723e8d1bb11ea23ec29f85430a62581c47f86b50c22554447b44cd899a254a3e6c109061a4c5a266d19d127613343e688e3233a12f449d8513109e47ec92b88f301e2467425e851310b61ddc19e881b02411f368ce893b0e16012c27882f90dde0db4ab687af10a21a8c3558bd5099e2704b0282b517111c2e463893b0096467438587cd01e2141c25e836f0a2621445ea88d70da249544b084f10fa2253246bc2cd08d25512463c7cd102f142409447cd8f9a012a385c04b0e161f3625a89528e17467449d84cd899a24b2267c4c924b91336266880124b6320a266c2a906160d3a25ac36d002a0dbc00d84cb102e1154b0e448791f200244da404b92ba150c29884b51276012c3a384870d6a58b426689ab139a55244df44cd8a8614c425a893b00961d1c24384cd0d6a58b426789b10b324dc48be44cf9276012c25a848714ea13c4287885117aa4dc492344cd939e27244e889c123321aaca858850890f25541b68371090e272c4d789d51f661bbc17c84f110a22f544ed870d1372178c22e8420890f234415a8953090e24fa214c6ef09f60fb421444b5927e012c49d8125002a006c03d962d128a150c0108531016a581c35a84b5099a23f447f88fb11ee01b42cc86ab1de9133692b87990ee601b43d144b58a8614c435a962d11c6237c46288dd11b6029c46b86ab1e79012e49d89450042006c025893f099e049405a87370a8614c4b0386b5096a238c46f88db118a1aac0538f40896b150c29896070d6a12d400a801b00f60db438588fd099a01b407080a708a639ec9dd470b802a006c03d8737056a1c2cb1a88f700da1aac77e470ba782049447f44cf859a11a42809544899b0e6c4dc95bd11f9012e49f89530096251425d832d10a62064200893b002a006c22b84cd00fa133c9758003283a231a267c90d00de000a266c4bb065a213c41593f30c3a556c42d880310a620644288bd509de0fb41cd84cd0dde0be4966870d0bc6133c48f823f0d16164c974806d11bd133e26680a1279e133c3a09592899f2e5449692d911e5133600a801b00f629bc001404b9282251449d895309760b3404e89250a26012c429885b123e2f1c40c8803172a4bac48a8b4702370cfc36882392785012e17b82cd0a7e008404e81d7128a12ec289885310b62064401804b023608e4266834d2c7e0c2c4b992eb1201046e4a284bb0a26216c3bb885117aa213c41586410042006c11580a1016a4ddc08d84d9099e587c3e6870b0932551c9b8404b8612012a266c6870cfa580a08dc6410a72006c1a1811b25b208ac117823902e1046e65d86e70976144c42d877710a22f54427882b06da0dc4234836f0142046c9bb91c9099e1334b0f93350e15587eb4488e2924b0b3404e8741124a0bdc2348e472a89249648f8c9f1249587603c83e0ab1f131415b958eac2f1aac4cc5607898e551a40bc36d06de132c22a8816ab7b042407095bca5b30d0496c541d80da01ac48251d38966474a537c8e300da26c2461c0a70de6230a30fc10928390cbe197861e890b038424248c38f3a230c3cc88310c4e0c6c537842aac0b035c4ed88c9013a2362b01c36d06e21082afcc2b106a157ce37c95dd8a020fcaaedc2b50d862faa44ecbeb0d562274a85cbd52a1531460d38c50abaf139c27184aea5d312ec97455d382c20912ae7c30d1a3556fe07095bea6cb18349b25259864249640e341e983d2053aae5c12d0afe2192a16c6272555500e07192e2849f093c3fe52eda5da3892971c06d09860a9ca018100a5470c4c3f192e2a1f30abc07186c70626569cb2448a581c24e54153944a870f0f9c1f1838721f1228e1cd8627285a4e322dfc06d0b324a8c45188a50b7e008c24155c9824a2afaae2c17520fd4e666ef9398a72f13ac2099396ab87146484b544b8f0e3892600c0e928963002925c37524954c2e1899395054e4b8a4bfca6b26151ab635694f48fc73bbc41586270fc5045e18a8116907b17c4374897f0c4e46dc4564429907a521a08bc6270852029c08b542185f24b1aa07c2b5178924ae946885e8d5b4a34a6646a78d5a1a9c49544d78d861ba42f884f7281d135626a849109ae508294ac4c3252957061cd93e0a783029c1cd80e127823892077c0ef28ed56fe261806d277556ee1ed845eab4341f47d181751fe5564e11c868c97a300b45e84c0f897e0aae07182aa97f7303c2328bfaa803112ca00558f80d60424b27558bab422ed2ab9c06d2c3a3892775c3cf1dd54d1620d9344aabf158c9e3555d81f200a40395559895e)) (q (ReplayFast.packedGroup 6 0x48ac0ae826104ca054c6f6429b800e21f46d942639bfe001c6d98263241a37ba131c1af1b1636a401480071b66119c07c826302e606240d08dd31bf201142bd854f0db24bcc6fa91d7075a21b2131c1af1b1603e40038db30266139c2728467093a127c9048df508e227f40bd81871ba637e42b282090b0e082cac4851d1bfa110454a8a910c4e2a120d7c0071b664f5400381f51b65001e6d480071b4200bc0d78df91bd2098c6e981790af60124a4f829a84c7559c13140079bd2001c6f78263049b01340d4932a835f098c12681d9000e37bc23381af246e37d4019855d1b520d7c6ff92890f4e203c2ac8525875a01fa131c2631bed147633c866d1bad098e6f48d8b005614741048dd302ee098a28ecde9000e37bc1ae851d1bd21a140038def0a4a09340ec85a5198e37d449283ad013a117a492c4e5093a128449284010252116c090820f0881331e34284e5093a0f3c2b18eeb08ba160422045a59b1605dc6e98de90a4a139c24f95890e8a380228ecd8b1bf214746fc8d8b0056061414d87a91092154c6f4824d198e37f42bb85a30cae1692663cde90a4a001c6f784a1198e0d74094820f0241331e6f48df91b1600ac0c2826385361e7c91582628b4b07e46fd45259c0214646fb429b849a076477a918684c708441048dfd29ea374a126cde90a4a380412681730536362c0c28cc6849b093470085251bd2001c6f78ccf1bf2098c12281a90322362c64c8dd284c738046f4867d0b4a098a667c1ab1be11476233851c998f37c46fc429b999e3804292829b0ab637a40038def035200d412295130ce236846fe8cc7049a47146e94ccf999e05cc70085251bd237c63418244999f37e40bc81851ba6362c01a8cc7800e37bc0288ccf1bd1098e14d8263178d21a66638868937f0ee44df45259bd2001c1ae8dee85370a6c6f485251bfe0a6c23390ea993324ac879429b8536169673d8df086bf11ac23391ee853737fc6f480071bde38041af8dfb0aae11ac23386bb0ac215b414d8df5006637e46f480071bde2d1c8c381a903221e7c6c5948f1ba50a6e0038def02e60b2a131c467178a1aac5df4007800e37a20cdc03500a2066ca8a40079dda37c40038dd3040e37cc1a484e705e2128410481211b421274272820b088237f424f958908d611b4131825f02c20a6c5568b0f1632060c3138df91c021a0c589429b814e2dba131cdf306920a8c24f84a11bda0a6c16782631931149633e8e008a3b0eb41dc8df527ee37da003c4670a4a001c28e820d1bd114766f481750a3a16946fa80331b4247146fe820f000d16963d4884902ea37dc01e8467268a106c6fc954f072215ec6ff83ad0db2169228ec51d1deb119c292400788ce001c292c55d0aae37d41cb8dfa800f001c3d687a10a3b430c126c02f1b51001e6f9826702ea119c00387c90f3e093499f815d1bf214748618033005637d491b8d8a849b05d42338001008a430c8798d8b0aba37e491b8df4800f37cc13381750f0637cc13381750a4a3bd46f6824d000e055a77ac49f054612840aa829f12cd3bb61b18e0088d300d4234846d0112583a74dce7b1b96077c6d94e7b83c2076c6fd4e5b9b5a03e46ca449589261252317c1770afe53a4425862e9c630ac45ae471788ce13aa21ac503093a10d4275458f869e163c38b4d1795c24f446434ce78a32117a65dca21171327740048a2a96a354740394b118afe4b82564c2e909d52a3627884bd26ba4e3a279c6ab09e529d61dc8eec94df028409049d787720dfa183c307251117fe2a685770bfe4e442d149c78ce6525a359c0310d6512b625691c6937f00b467349bd8aba345a268c4bd09a11886261862081db56ac0764925806624924d9c4c5255126ae27b9434916313bc45849a980665182301c5570c05266e27791d2870315741c041f183e22b222acc55924d125ce34b933c92d307d4a9d409381262a32260d313004d109e2608426875f528c1d740ed867e03b24aac3312bed1ac607486b092a71b4c74d494dacce59ba4a2c3151cb50e060198380928357c41a784d327f6200249fc16d053d24ee37d8b50926752a409e492d81f201ca492c55d2932050248fc557230d192e32590bc922b3fcc7d18179214d243648691b31fde24364868eaf02fe41fa486c17d02f63ad2485c90d12163e6c0be8fa4921b3dec7f781831fe9242e0bc95c491e73b3c0bb8fb891cb155ca6648db8aae47120acc1590571236658b8b110d562c5246bc52f264d232632893808fa30d0c32880b314e24e0438e929c8f5f1f444e6404ba2da45c432b9172804f012c3d7919d024e009c4a9404b80961ebc085919d128a150c01085310036236c46489a313365774b0386f90d6a26643558009016a265c0538f410e7e114c79b48c991b6254c46d87af233a00243d7804b2bba1be48ce960711b21ebc085919d128a008400d80b511e6235c47292c31191235e15a85430a621ad41b6801506de006c05393c12b7226f446b89b31e3a132c22783e1199e3c5a479c9d72b72238a46cd557013a26f49cd88d891b746742e287af8f5e254c09288f28f5f23cc09187ae91a31b1c071883a8f5f23cc025893b0f5e242c8ce95470992236c36184bd0a26214c42288d106da4cd436f48db897a275c47289b307d20ad4310806d10a6123c40c9275270e4eda3d7c90d1276) (q (ReplayFast.packedGroup 6 0x2eaa311c31b062a33822f2c3450402083c106820704c2415489d8f2920265424937458f848a07642f885e518c6188c57d8ab716462c3459589e50dde189c158830f0b1d188e5cd8cd9222a0d14107820d040e355c130913b1e52404c3dd86232a0d2e6e6988a8319fa46bc5cd4d578402083482a94f11e51336618a831b19b134f60938d1691a3042450a475591a235f43aa8d589a2f345c6324c0594f6279c5f9c009152d2db62a693e291a3234460285f117e52a7e297853d0c2517762ee86fe927f336c5b691b68a4f00d429348d18be617ec6ab4787a90a0e6c46887868da71b4c49f4a7d9a7a2a7c2fd8a7c9a7b17cc2fa8a809a5b59c469e85fb1a595326a8583552991542e870835b21a5540e39d929896f701b40358b7a96db2db466d54c986c244520e8d1db03a1531693688bca9732ed45d988bb014e19445de424f81c60ad4127834a9d3b1b1c15486e2981b029c60646f18de23a72425c57f02b6212c31640d980620362a54c6d9211937f63518dfc98df189c63751bb855246eaa46c3132919228e2cc88a2a93f178c0f35495ab961ed2a47c1651e8150fe28c83e0870f16c4227943f070d51fe2ae81428c0b181421048a38c4e197c43f882b1dde228a0e8c1d105e151f6071824e940f01b40378a0693e701b403789f28bff195c2ff483d89ee20f2600c31d18014b860bb92e0a8e74dd4572523f9e3a48fa7d3c3471c612b460598fa68c03153430049f1868e27c24ebc55113ad12b625084ac86df0dbc56842f58df20bd26f6c02b1bd94d1601e9344a8cf58d4b254cc9805e3322a32c17f2a81234626288d0a8c3154ca6451af861a46baa2dc2b513b9514e05393168c6f476c31b947c94b3296418689eca89b0c047a05443846a28c2a1dc2a915a54f3e9e79132a86b0ad42cd95f90ffa2114b3086dca83b21f4aa14475868611d209dc13b0005232696492db11751afe36888c8853b1afc14e4ad18a62150c5684cd195420a9c66851efa4c61cd237bc36f06e247ba23ac6f708e950461868114a80f17c44108bd5080e5534ad653cf8a32448a4a0c2a706222502928d3cf24a135d61a28aeb222933561888cd497ff35d45ff8bc6a33b0c4c8ce53fd80fe3b7a9fdc06b05620402960d1db25814f6e9ed9494a7e7119cb2d9224a7b74f6c28853cf854e0ac45b253cd826a04dc11253c3a446184a9ddc643272125fe18a897e95a33aec1b88ad1004d162e2c591dea74f40dc28c902ea74b428428c90a4a723111435e5381aa061dc29bbc33724894d862b185b8a67f1cdc94c460f816e1ffa304c60f0c114cf6665830b1a214cd68d1825aa6371b441a09538a4bf4c6c92f47338e8e1cca993d4530e654c861a1822aa6370ceca2942f586760bd28ead1d503f94c4e0719472a4a3494451e4d999b320fa2928c2a513fd42fe328802724a109c685f8ffb04e2434a987d079210e099c7f8530d84622f1a983cb0706162bca979c31101d20452975d571271d4ba67ac85191ea94b962cd8921091e565a966c3eb2c514aa637293a52b5135d65ff85f51ae94a8eaf2845aa51f49d41555269891e50ea926c4e905dd492643f8660a4730c5c91c51bb897a46ea91bd44d0a2518163029248a41b1d84a5151ef8882009a8e9c3f70ca24f34508423d9242123c11e51cf8d8e0abcae851c9816608aa8e3ccff27d946ee90e8512a36742941dc8eb8a33b3b94153930c9d1f0ac4035834d1d1e1ff42478481261d43a64d592e50ef1439e2fa8b98a19704dc09c924ca067141c12d89670d3e13aa7fad3211d193fbe0bc8ffa9f673b7c7e3818522653e9e19b8643239d3e264a691969c6325345158e3118953dee8178fa303b6422a07ac0cd01e93d0675d82269e7b3eac75c818121093cde84a94671f553c761b783710872009a77ad3071dea3e9c0ef8f889deb4c1c0f09032994332845778b0106322cea776c08b03ad3bae2ae91c49d77190c01386369cf709541504e6b901a2d82077c0ef24b939a62c285ba9c0311c463f46cf81f22762326c64d0d9e2842557c06d155d37fea2d91909a0334048c84dfd88ee16f25d8c2ed251e0bc25d5cb9b175617c45d8472b89d21cac2204dfba0fe06047d24df989e24ff44ed40fd90a6211442891d1097603f41dc86da9bef0c4ca324df5a8b646626f9d18f01c24d826f8c4f50dd20ad436186ab26362faa5b1d3b915e20c2c58249f196c627c415882a5148137be3a391bc8f371e6c0804b67867650ca300c6570c012d8e5b189f513e2280a5b1cb6716c60abc5c14b67854e27c45b34ded8aa606148c34287850e12ba549c4b1106a2a3e5498a8f096612e454b48119da23a9c16f8eba8def1bd437b9251102137a62bd92309ba744546e990ca9baf04d409b82269ba70b7c82a4db38d7244f26d4c2bf28853686873865721d1362e0849658999f1eac3834cc78ac6158492e4a95897a12cc6bb4a9188a231aa542cc93056a28b24fec4c7106924b6a5c90c6924b0c341888ca690db11b49d345a58be255844ed455b9b5e39ac2388e548a3b1c0c734429b893e128410b821b053d09960d9890b168d098e33394c4835f156c9444007800e37a20aec2f918b9054e0d28150800f001c6d981f5000e36cc131922f035e362c0038db304c636a40148173031206740d08dd31bde37e4022857b053637d41dc892d0eca) (ReplayFast.packedGroup 6 0x6ac0c88edf1f8e44cc80985530af64b821ddc1f71a2e13641278337016607248d18bb085c311c44c541f783ee04940fb82e10776170419e91150246163c645830f1869163e84a8239046a163a2e0c2e10b8242522f2c1d9013d170611a82390476163c92893088b1f2dfc530806b1dbe003c95d43bb85c258fc0fb82e124a619041a192f90fa212642549115264e009c09180ab188e163c99e82392cd2375c87084752b221a24347860d0ad2115c65f83e5032e089a18dc1d904890b860fb8125049e07dc09187d1188e37ac170831b1a22332c7418d80863759a42f242e194a22a5c54d9669258d093e22d912a83ef07dc18d82e1049e1d541dd92ad0b8220b43c3883d18d224fc68f95c11a0524fe92b879910621b9463a483d9aa235146768d491952122c9f0482d81c2002415a95b718d9170695685c102120c3441e88d9105a2a2453f92a9154520b60048c6d105a29e246cca6914e520f622686430a36125c21f80a12ac91c3652d806f13e90eee956870d01c220f466f83bb0f0f11348954755a55a1e1c3aa4485890a278c03789d88f0f4ab44ee878700da3b7c387807e8f0f2c8458e929115f11d564f087870e1f08e484a424f849e103c170448580d62aba127c24f1aea23643aa442981c60a9c976834a849f0b848f492ad08521c3c24285c1049e33b46528d03054e4f02127c009193a0c4412745c194aa00245254485821224fca6c85c119a20a9c3778cbd090a330a49fc93f151229fc8f58aa0927f0c3408480090cd228da387c70d0e1e32ac66f83bb9a5e34941dd8d328f0f01fc5bd8ede8e1f1c3c0048d23278234a2387cd25278234ca214d1e91c8a390495684290e1e0b1487082b5054e2bc2387ce451c824ab48f4842913d250ec2f2458f93e24c22214c9e1162a2bb4587878716150b862c78ae108520b844bf85948c1f2e4c5d345959ab600246c0458f95c210a4084963f05c20c342c78669190d163e65c800919950eee1cd95bc8637049c1dd8ae1085204242ca8d8106361bcc387858e8777049c0fb893f0c1e10a4b0083bb2472332a1ddc009077524fe4f38b372c022bbc157949121c123661a294f32229225e0849410907b0024b1c475596320d1457694f722291c3652e800914c5183e5f98a7a8bcb0b1487045a58416404a2cad3d11ab633d46a98a7a8b1f44541948cca83ef07dc09384d90466425226cc6170eaa44e2214ccf5001234421ddccb9062e0abca64434d93b62f8c92b42e19a56002469c41f785c204a421483bb15c62b6c1a68ae709b217c489c861703b242540fb8fc70b1e277c2d2859b046227622c7c12b09ee17c415a83510ff61ff43ff882117aa211493a8885255e56b438692e50cc20d9c2ae81410d4a1bb42ca8c1089b30c245828b6313b652b4459861d110a4d521a6cadb025213644f5834d212a1ff4422927516860ad497290e1157606440d4819d0356404c76f8fc72266019c64c44d98be213dc1a687fb17aa276cad6870d160a1aac26c940715fd0eee2c78009077617941868c368bcb30dc88a8a290b820a9c2f243bb8b1e0eec307830d1a39183e88a860f14ae03841a687f9114e34144028cef067e4b8c653460f8212045419f960a8777183c184830d27721b44a56861d0ca24d5468183bb10fd183e27b85f124fe2954070834d129e04522f2c33f1845163e2f2858f1502225c67d45e586120c341888c9d295a42543288211235a33ca2c7d1150b1e292c0709095041a3ca40538cf3100a0cfc67292e31939163e084858f25e60cfc51b458f81c250f2214c129085244ac28a8b130b1e44e47218e47244a4fcc2b388d9227910a60948c41001234ec2f28d4106123904214860f19be0c5ca618cae8c1f11648954429900a337c27b8109085234ca2f2cd41222a337ca4388ad23f6548c9eb833f14650b8669e8d1705c242522c7cb0d0be22c5a170c58f2272185c0ec85e505c22adc88a42e1a272589482a861703b2390411885e5222a0b8403f8edf00e301c4307883d061e2af40358a58907b27cc57c460f96f62782038c60f16f233c418a807114b1183e5bd8a670636291a170c8050c1e2e6c49f8a0f09ee20f45988b0905c210a241ec83d061e2bf2507d51f165524fe5868b1925ae2c3a307ca0f16de0fb4307893f163d183e5bc831514b257e4053806b0c1d24fe27b96370e1a22b495b893f19c5163e2c78ac7156e445410085e520aa076453e81dd048a3f1c9c2819d1eca3b7c07c90e0956f2c0c55b95cf1a7d2b1e58d8ac6963f188c6a14b1b9a5a17d42f98b22958f163c2f29115158e08c458d4ac7978e17c45078ac6963701fc76f8b3d163617c458f806d13d52c6e58d806d13c92cf650785f10c46325a507ccd91a620c3467e458f900a163c5079115040208342f290551e5207646968a7d03ba09147e3819d285e2cf2507cb0316de283c55b8d3f1a3647ac6c34b0396262d041878b02956f0c5418d8cdc941f33646af458f900a163c55b8bab0be217cc50785e522292ade12281d90bca445450785f117ea2adc5a18b17286a27aa5fac0090c463622507cc6d19b22bec1878b0c8b1f163c5078baba61a34b42fa8b2398da33ec4bf8b28941f17c42f98c6d046203dc5fa8a0f2b722b1a2c7c2450b1e07642f2911516462e6e5838b17061e2d12591c6231a8634845528d7b235e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x467c23e491f8a0e5142449c0eb024111fe501847f1739202e40585588a4f149c0dd4037806e36e243ac09d243521c69c8849729651a9601d809d2415016605a86a500b1213624f84e70e591e1e24f84ea8ec7404480384711e911ab69ee83cf27251a9602a80b48c5f047c09446019c7e38d42388dac8bfb485c82343cb80a200d41e54459875a11621c9c5770afe402a1c0c3ad0725093e09b91db197d07a607c8d5480fb0e040f4909500fa44e42fe824f226515ce3a9885e849f093c7e3803b03ea18bc1278fc70802180476f820b202615ec0fa819f241244842b9913d0416404c10290552a263ca48ff87ad10121d8a300c20b202644ac200841b137e4482127c20b202605e410590130af6081482a81dd0b8e48c412745fd83d242542fe90130b0219b489c89691f8e081482a85c703ba1a940b981771dbe084479488630f7607dc300912083ef00cc0fb46a592d23f1c102905503ba160433682111e524f943cf88e502823b7c89081ad0c030f549b045fd83d2082c84a41e983d20e0603e841d225507de903959883d344ec84a807d227207a40ec81f7070241540ee8d62870307649ea91390b8610047e3812b0aae080c0ff8f29202601242bf87872266195c0bc93e30d5a539489087ad06ce213440488410bfa0e04352846f1b65169601991c483ef07a40ec913b2272425403e84010b4a00ec4b491330a9a1ab431781f68b4b3b7c7e385a50c02404a356c41b2255180689d8177227207a40ee90550056155c30091c51e51180610190948b4b44e40f48fc703ba224c82a41f79dbe07dc89041e9a27644e484a807d08021ab4899860110e221d490b880b0b4a247c76f819f006e07a482a926f257a3ca20f4c1e90ade15c489e87632241247e2d2913b00fa10043008875101621c49158bd12242247c42f9012923f42540c488d983ea48222d2d13b00fa10043008871242e48ac84a8fc70b4a41549378f290412404c0bc90468b4b01f4200860110ea481c7e38893202605e42d246ad8d5a25a484a46ada27242543568edf0f0f44ac0d686852c291ab67e385572276425446c90550d5a00ac2ab82090f0d23662ab88930d5b404c0bb86ac912707fc84a40018002056a3b1d23b1ec9169648f802f1ec907de6a38bd1012225fa03ec07d2256425433f944e80fb07dc2d290952c4614247e3807d2256224c89981792ace404a387c28d095d01f689c8509225600d4ab5905503ba155c2e38893226601f41d683d122421c3c0a0913b0f5221244bf407d912644cc01a956b20aa117c339913b0aee1d8cabc807d1e52014491890128ec700d4ab59055032608fc809809f24621d8a449c6852b750f2ea67807d07960f64aac482d806a54522e0c0c501a916962d2803b212a07d42e0862f82e6482a2e0cedf227225a489981f5007655ac04f90550112171c794862f1126404ca6a85c08c5f2d1c0c48de9202516960fb90951f8e3b7c89c85a503ba4154317817711b118be89c8fc70b4a077482a82052276155c76f8509105a0eb4895956b007a3d94890862f226633244bf462faad600f489083ad040a44ec342845b0846170c10181ff1e52404c31794e9137a1eb246cc1ff202520b689c85570a1244acab5845f007a3d948908cc91059223601e956a8b4b3f1c2ab8edf0a1244ac46c88e5111a1e7c3d49345007a211c42491332ad6415449f83ad12fe44ec4e38f2927ca169249fd12b0a12117c22b86550ce6108c8d2913a91b33f1c76f8e431c8e05cc7d9817703021a1480990e108b6117c1048587229212b41d184af051a235c063820b040e29c2446d12106ce44ac2ab8edf005614240a0879f0f4e1ea43b48849105a117c1d689a9111a02645a38f65127e44cc4bf913b138e081479488d920a925fe32b94ea927f06540d5901321c20114aae488da24244ac2848edf0aae05043d48849105a117c1d6956b111a415246cc0431aba01cc0688f64911b26a48cc885b0eee05043cf9217111a404c10492051e5122369f280bc905b19543428673226644ec1dc94ea8f0f3ca493787bb240e4a22387c9c704163ca4809817909b34f943cf814087770764446424f84223ca2122c569278d07de12781f70776091484a84d90cfe44aa26cc70f255a01fc76f91390f0e20b4809820703fe236490493f92242550c89e84d9131523667d98685225520b60bb817f1f8e25a489947879dbe2d1c3c3905503ba3f1c90d92092266351c5c785fb170d1e1e5a381ff040608148098f29227653a43d687a122561a1489994d522424824416470f846a4252122c70f024e091484a470fa12a072416681f920aa076489c885d0f76481c0fa8fc723723d921ddc70f07751d8e0448f288777093c0fb812707761d8c11890948ec72edc30b8d2d22710eee1dd909489b311c47b243bb824a05cc1668e431c8e08c430b91390f0e445426c83bb0df22f0a26cd1150462185c89c812529560eee1dd84d90ec6438226cc161202609840d5819d035213648998fc71dbe53540ee91212bc641523b1c83d062a1d8c64a483da8b62b92416d66d1f8d1e1e106820f040e0804794913b202641542e594e90106366a3aac7ad0f4252fa2c7c8d913c50eee1a382c518264382127c24f1a2e048c2c7870f0775170643e912087773e9c16590e0849f345c0fb83bb298e093a26cc1a9033a) (ReplayFast.packedGroup 6 0x142c4418ae101c22d645218c848a17142c9ba8aa715c6198c2478a428a1713c48c6850b10a202740358b572c4e2d4a36ec2bf0546289c51489ef144a166c35586dd23311c4e61d8a8f14362b5407087131106343c5218b708e2713c41f4885324ea08f2358c0e317ca344a331d41726ea4e0a215d05d219d109625e859b260a144a141d3c901c249f208cc127023109de5418aa284673ae46a58faa839f00740e7411982460c940e482ed02320a0c119827f044a020404a924509ce545c8658251013a026454080b100b212c405089550c3a10943078c05054601ac05c876d0ee220ac93a8101091a03842158b2c82330c940e482ed048e491437390cd046610941518ae10392198c0708c2119160c7436482770fae1f543c788bd0e360462331ca3d0d622a6a307c60f15691096091832503920bb41198081292209fc04e8099084a1c4c65e81c9044a0284331922d252e01ac6fa8b350b8a35da389c32504660724176949104fe089404090cb248a139c128809d01322a040588425097e255430e86e7219a238c1f4884f1dde2a2c9c78713172e24045ce4a8b957a17145d74a81839208940449517004a32c46758531244a07f2471c4f1084a0c9411981c905da524413f82250142463442d8777179d198e0e4866303f910960e48233064a524404c809d05da09fc112808912aa187412892450dce43348658a9315022a944718425004a02c45454a93839208cc1929491013a0bb413f82250112255430e8361219a27b40e48225248a1bec3738a93195e0fa4058884f1dde4e3c5f9871293db27b42e28aa2997b2eb42e28aba9963072451882250c8602d2657c1c91462089405a8433215d198e0e48a31044a198c95e8e9697d71a8c9a1921115b11d86277953c8dbb1d8436e42998d861ba414c471ba5161c6a14cc6ab05322faa601c0e9063a300c94d4cab80d6142a652c36106ba42d264ecaa3131e29024bbc977154129ee04e8a7a84eb420c13a90b28a1712fc070850a927b1a8c49e4bab94d64e5460a4b8795aa2b4c5c38ae8877f01bc2ce8bab26b60efa609d5d70e69304612091cc97eb1cf4a0c432f8e720cba5f9ca89120229fa5f1c59b055a43fa5e8c3332cbd2f0e8a582d120d12eae286859d29812e9632b90aa973712643658834915325fc0aa88a8847b30e461b823d16992e560358dfe839f073c5d84b37a5fa4382519c165042e47ba4bfc0e3239d253e45d8b368797065c1e54039807252da454c2af129d118e60984628d5b05dc454454d83d628ca2a3c54d12fd12b63568690823756ac08d4037831a00da253c4a70959091620f824486df151c1b74b9389de4f6a588c17716212e46059802727dd2e3e37e9422970f4d749814b7fa3f657ba5bccebb0d152dbe7ab90a308e242da49ec4f11b3114a6278893d0a511eae5ef87ab17be2144410931e96c70ad40234b37867e2cda5a0c4f12aaa035a59ec0a10c352cde36881611a324882213c06d108a206493a84269467022c5194427a70e109a538c3430ca202cc53844d589aa349a532d635143d135626a8a6496630ce4a554b2ba6724cd20f4c02903d10f0605388a707812c5e0bc8ea095d74b1c56a46c58d8a011a4a2cc9315ce31741cd8c76905f501438b46d784720b2a27dcaeb128913566a08d35162e0e6e1cd84fb098a038405393c12b7e20bc36b84d4964b014c8f247a38c3e47f43d149eb93d62a8245ac4c7115e22d403d4b2398da2ba40048c94964317cc2fd8b248d8b1b143fd48b5809e014c8f3489d898a0ad4af4889d116a123ca184b1fa932050a58ec6512cee10e2584cb050c4e2c22576c0a715d92a0e4f680091505118e231919692370384654806b14d6120448d4b13955a53e45b54945928a543c65846239a86188c58b4945928a2c4a58dcbd515f12c6605091d2962753dc5764b0fa4da1ff45ca494f8d8e4c9208ac5f32b360454269894e961b4b7c1a84b0b8d56318a1a6cae5069a30e2584c5ed10fd2c16313953485130d1c39f428785120a1a4f5ca81001227aa241c2b50b3201b4241489781c2225a332c6651e392c0eae08c7495ff1de496f959a8e13029c68146eda56a1b7a362cbd50ef117e60048c6a88e70ad402387fd24ea21143fd8bd523a2131435584f525722fac57c937f0e1220a423980d30d8a1b043768e250bf248d257cc4f524e11e6e26282b501c21e6a501c06b00de29ca4bac97514052bc65038b90929702544a5470f8a562bc2145c28b0e1d2bc629a861893af00b44eb4ac7a2463b541dc911691cb157c47244318862024a55bc08b25752abe0fd80892745239695988e48baf175c7f84a97a11a41e40c38eb094fb3e747588185211929e60538f10915307744544a69870635aa4efcc87055e289a472d5910e59117e1d6845e91534f943cf88e48e53013c45445d793be3e722c4c5d70b121ca43294a33840a08045194a679cb6389a519cba51465296681f90db03ba3eba51bca3714b243640ba8fc094c73f140ee905294c32e1c03689f894a329448964a5d9d1a3b640ee8ea694b3296451b4a0f941e449252dd0491f7607748884a5982fa05e47d749f393e64032528cfc103ba413a525cf0103ba3c2a51bd00b1efe060c7fd4a33997e1cc2507d04d03ba3efa4f9cf7f03ba3fa24f8c3b928c1278e2eb8ffe93bf05dc758493f8a42)) (q (ReplayFast.packedGroup 6 0x5722129ca0917822f1c5e287e70d56049412988d104c2225c16686f9066a22ec1788abf0d72087410294b91e2d225e5e08bc7178a1f9c44b8bb7024a238cb1a8bb491c70ad456182f9161a57a2468cbc1178e2f1444b8bb7024a2afca338bb2918747ec43c4897824e2f0243ec2f9112d1fbe153834e8fcf094c5df4669acc24e6a129c2532b911936a62956884a7094c132c127176d094e33487e7068e131c28495470012094c4918c6d142e0ad472b8bf127821e345fd42538a02119c37c833909d60bc4177825308ce0ce48f8864d116e507416289fd0d961a6c508954b040a085c1328a4d14d21762129c3390df20bbc12989fc8cd319a42848009098e1f9c5068bd917ce4cfc5f0878d1cae2f5a334cbc70fce0be40849635061a19a450b8a0b067e52023f3d5b914111f5e5e78b468f231fe4400882b24b6536a3b0d2a10ec23f8c0ef8f988ec3076c0f090708dbb3bdc0bb90228c7f429c5d290a88a4f077c77f450b897a31bc8ec40ef90fa03ba191c20504061bda17fc8c32a450b4e639880518b10906af6887881a7049c169812301a62b9211ec0992811046604c91c281a7034c1698c8681a70b4c649823d09e20b4c06988d11929034e17f824105a6034c091811906461d849fa81c92926094c285816128863d048d0866b0292149a285c95d292609449fa8b5d0c7e05aca8642ff920208f617f82d3113213c48c6884f23f6034c36e832b0da208f48668c691872042430f8df3167a31d211ec4f1231a214c93a884f23f643345ae823d172a187c05095f518e90bfe51582d385a6322416981230b8a2b9a169c123013a1f5c285809d0b8a0bfc16946b1856e4dfc49042d3897a0fa442992751032211406981230232277456d8ae90f222b54374830905a61ac435187dba42221ac56c46b18d86048ca2286db056e164c5538da92356503494b42d3897a0fa442884f926ea2b7c29482d32bcd0bfe0698323059a12f41f4885117aa213c77785c509e2142c0918261023207641a387db048207245748791271e0c7c30e87ef14621f9c0b5816105fe1ac455347db81a6238c285c1230a162b8404e96630a17034c04e86dd09e2171425e83e910a22f54866937310a6048c1a3890d12321bbc56d850b0fb617c4b1d870692331714197490d897a0fa44288bd509e24dd456a86ef0e0e2b6c2f8850a9203034c471c11917e91f6e56c842715c51b7608c8c10865f048c56a40d3824e0cba068c0d301a21d4223fd0031d4206047c3432f82460cbc643847f065e15f647184f10afa12fc4bb83e88afb32744f4447f865e321c1978c93065e309419790cd145630e46c58ae4865f048c486832f15de002404e8cb8865f2434570857d01c60abc197890d120211fc36e8d831cae4e54a258d4c88ff15f4486832f0fb60abc23f457d921a279c0048a7a865f2434610890d15c204641978901121a289c15786c7219a15f49eb941b190a1e5c264842718ad15f62be8d0f1cae16fc674490d921a1714569490d920224342e29194921b17144ee447f864a524c123809d180611fa480c90d02462a3c4808c87151e048c4868901110632246108a2715c2284c6454901920224642878977909e3bbc6498ae5184a4a6c64a491b947e4eb2486d0cd024624346438883186a3084513940b15c12436547890115ca309491b8c389203171457389dd15be517c569480d992e309c4068ae691c725dc5a142ad856e0ab450c48d1a88e30e245ec73b17d11fde27f88d12a45073e0e78257a3b60094177825703a11f569ef88bd108a49d43ea88a88f232b949658ae88f1739b48e588928ec304645e5422184424c6a389c1751d291ac6a0f91d526562a5a31fc1c9288608943358643011253444864221844222ea2cacfdf21fe060477b447f8b2a2cea212d07705aa40da15fd3c923f6213c8c78c68850713bc3fb41198246020408c828316bd04661419491057e2a9c09381190506524415f842508fe1ac404e860e88ff0afc39c967f024e027430e863f0c1e2a9c2e2847e8d6313c45a6944716c10a0e1518713024e0a0c5a18aa11afe038444c87611ac10a0e1b08713084a195408c8ae7024e05cc2e28d1315320a0cac786b11b063034b3f8ccc8e27049c38982a3120202743c58ae50f22360448d8c048f2313c4a238cab13d91e2e09388e315c20a8c56d87910f161d82471c5c511c52406212836102e658fc16348e3980a0a0c2ca47d7acc62b823c5c4bf07d2214c42284f10f162fac9bf479193ba13c4a238a2e8e271c4c0938119186a046425f83e910a649d461c95e115a91c4e08c8a1a8afb34442be8b00884b048c093842529220afc3898b431afe2a845d680e105461c6e25f806b244d1c4e2129491057e2d7421282a31456321c2788c8719562b9236ecb39001235622bec00919e9142e2be8c66884b049c36e87130a16524415f82a3084a2ce46be8ba9001203842cd871b1ab110962e28b3f157646442128853091e490a389c50b29221b7415182bf0e262b8415182bf0e2603840048c6516b232142cd871b994a37f4521471389e217145538ae324d2109236ed491057e142c4f78a290b36329446b85bd099220d2285d491057e0a8c2858a2d0dba220c59c8d7d2c1a2ea236ecae701c21b743c8806b16bd1b765d1892124f24642285c11929220afc15187130dba) (q (ReplayFast.packedGroup 6 0x35c01080150036201403d85310a72069c2da80fd0a861ad41b6917d1dfa459c89e83b9135e26c42cf82fd01ee08c485e402181ae009c0108147089a19920a3c0210a6214fc0a386108043035c26081a704a60084b16425381fa0d1c0d3873f01ae13042a185310d6a009c370825304ca26b44d789b10be22314af9913705f225ea132c0d70982069c07e83470e7e094c1b695f304ca27544e289d10b320dd430f915884cb03f41b6826505f20acc2f892a522360dd44e142b38a8614c435a836d13820cac41c4265930e26241bb898284a714c406b80270dc203f42a186b513760c8c4dc89b7134e166489882f92be625f207ec0fd04a6268a07ec0fd04a7069c06b80d30a7e14c430984c11a6d03f607e9617133d069e30d80d681fb035c013825301fa051c2438996828f035c29f8531099a130207ec40101fa00842438146804314c429f861101ae009c1b6801506e200843e58449237e1b8478e8211043a58bc0d38948828f267c4cc899506ee267207ec0d7004e47a42268f1d0c3a03f40a3873b133e26644d28995271e1f3c2794147804e035c22685430a621ad48ba40fd896a035e013837101ae03f413281471346267c4cc89970d56266c4ca87ed01ae051c4d1899f13321aac13289970a8614c435a853f0c221d1c939899c828f4dc407e8265028e0dbc15989b90b8a23d2159c14701fa035c13280270c8609cc4288bd506e21fb415985430a621ad441480f7046a42f43a083531386266c4d74147856603f431480d7004e1d1c0a389cf138212f42e2850f11f6214c538884513a6576c46e414781ae1d1c29885430d6a051c9b890bc86472c2c4dc41478646035c3a3853104ca14fc30882b301fa18a42a186b50a22214c42d8855108a200c3bb8885028e0764118832d0be24d546fc866120e218742e586f70382082405087bb204a15cc05f432d9372318c2448906828f03dc48b87ab028e011c8c086d913710ace13280d70a8614c435a836d002a00844e284470e8e192c1598231013d0ace07e82651376111c4e88a95065a214c42289d5121e4dc4159444784ca26ec4e280fd004e0dc43f689b126e2266a1a9c0fd0c5212f42878853108a21445ea83532946111c4cd8983117625c2223c97b117625ba132c2650a7e14c426684468c5313b427889c4888f4dc406b87470a8614c435a9181002a14c404e80f7217a0c8c83981dd0e963f9a07ec0d70a8614c435a89cb139a1ebc07e844713921d1c314809d230217cc07b462981ae111c4e587af0a8614c435a8747217a14fc0fc8612888f099407ec44706de26d44e587af139a035c2a185310d6a14fc4e486110e8e49ca06bc0d701fa272c3d780d30a8614c435a80270a7e14e424382650c26580c221917881fb273406980f70be617ec4e482651369035e069853f0a6218a4309896101ee035c39e80fd122e209207ec53f0a62184c2a186b5004e580c22180fd102d0fce2cc88c48657231c4e740fd8be6274c4e789c1135a1b0c54688c7233203f430e885b0dee1ddc96a40d781a614fc29886290c26258407b8027090e580c1f9844301ae17cc4e789c1130e466437782fb1636214206bc4f101ae273c4e08987118e46643778cce81af035c4e1832b1311035e27884bd0a1e21445ea80d72ac625ea419c6d9216d20962a185310d6a205e9b891808c53034c00a802104ca027a30fc51922c1186e0138253889a094a243c0d31a6d111e24389ca877f07847d54335a19a03da195c4b316810a0e84a903703be42e2139c2830a210996013844704a7190c78e41b9897a4834ab640f7941218a45e482650372094c19a92dd04e60d1c07b846723e2232444c8abe84e709940dc92dd102e094a132cbb5037209cc5db882504a612fc5e383e910a6206442791fb04ca038430f81091066044c050960104a62f1c27886d1065614245fc8c0b2bea186c50083f7168e0efc5f648338b8a094a139cbb504e6094c25f8bc7281e18ae41b83e884e709cc1868bb484e709cc55f882504a606e425f8bc707d20be442d88030c560d42139c1b90c522f9c56182730c570a8c1589449263509ce139885b1006562c1a8427384a612fc44b41b984a614244198129104a09cc9f68cff0686597c5c787d1004e20cc5db8bb3054e038c12984bf0a122f1c1f4885310b649d44018777020201843a395770c824acc92f82150c5616bc11c82c5037109ce4198bb71766094c5e38f15176904c6096813104e5225e1f48bc690670d1c12984bf1066048c07b8ac1178e2b341f4927b10a657f45624833912e094a412c62917910ed601d83b513024a5a314c62911a11b7e41291928c5328240918bc7176e2f143618253097e18a45df83e910a6211440c92750dbe1a8c908886b17711f9e25f919d106651c2314ca090c52094c3f38bb7176612cc276850f10b6200c3ebc3130fdd18ae5a382b100d60d3c080830901be048405087d68c5318a412984b309da143c4278eef0fce2edc5da921f178918a64688deb0c52282499c80a104a612cc276850f10b61ddcb448bb88c5328245de83ad267202843f38bb704a650b425984ed0a1e216c3bb8853108a4aac314862b122624445e286c32b2e1b7c3eb81730d4d23461298abf112f17145e247e788de0d1c07b426582462afa129cbc104ca2f141298bc914122f045e387e718aa) (ReplayFast.packedGroup 6 0x764a90482983b2546a413c1d924352096a8b80f6902f07644ab47d583b223a23e7c1d924111f260ec92028f5f076443b41fb83f603da3a5c1d90e9507be0f780f683eb07d407b41f983f203da0f9c1f301ed026604c80f683db07b407b41eb83d603da0e6c1cd01ed072e0e580f6829b07640a646078c0e03da11fc23f01ed08d611a80f68c2f076430b461983b218620ebc1d903ad05260a480f68c1b183407b435786ae3cda1d9c3b3044d150e19885430f570cc4ae6478b85ee0d42397c0071c0e076c6da4713824a13ea37bd0051da2442c88794d522211bae1f184510e8d1b865ac8b5d0b8a2a9a332c9ff16ca0abc5d34637940625d2315c1df2055187e30f90b087e70fcc31581df212652a483c462ba06a409c36c90308c53453482c81df221d187e0ef90308bfb48ac2fe431d95c2322c18e8c208c3703e40c0952d00e512ee25d8a1e8c27176c2234119863a1f5200ac0150231095e00a8256839f00540e74303802a0c0a304c0150f15181600a8b728b73005451945b5802a252a2d8c01511c9093e00a824e8b47005448f459f802a224a0e8c01503a1166600a92c088eb005423a4597802a18121c3c015070d165600a86368ae70054304454f802a4fc22a4c01526c903ae00a80ea8a8700549cc453f802a165a29cc0150dd514c600a96808a53005494f44f9802a5a1a232c01508c913ce00a9590899b005445044c1802a16c225ac0151d51122600a92b2890f0054931447f802a476a230c01523b9111e00a8548804b005401243f3a16220cc84043778a66594a1b8c1e106e23b240ba8e9e86e306040bb900086df0dbc7ee81db20d50dbe0f081df1f250db61b681831fdd0db67bf817d1f5d0d4e8b4901f02fa43da196c595065a060c0c28ece865b4bc47dc432ba11a3e940f090b08647077c81642f58e1e293a0a5c0d3029507260e480f685a70eb42dc42b3893e1294942427b9c1a4c746d5427988fe23cc0bd871281fb2c8407e42658ca21cf2129c02f01b9069e6e28dc709d503f659f85f5165102569a48b908027004c49b82531262069c4b2830f01fa233425f80950c56257a0d3c253126203f413281a711dd099613280fc834f069c49488cd1e2a257a129c0fd04a623bc132c5c512b1094e4af80fd026e04e417a8965119a1ba425f83e9109e3bbc7728bd11251027604e80f684974b9c28942319326069c4b540fd81fa25420d3c6d1026a04e41a080f1054103f607e81fd034e23344af893112b258d409288ee83fb1be46ef40fd802603f449b41a7802624da07ec95112ca049447789592b72233204fc23101ed02564ac82b51199007e0fe8ef501ed004e00f801301a603dc2a08137026614cc30983571de9007e86589310026034c07b8541026e04cc2998139003e025416882df1f5a0774309903a812b432c498801300c6034c07b85410a66257c30985f32bd5007e86589310026018c04a895e8027034c07b81370266004c00f823b1dea027c06bc41d1ef5025606980f70a8204dc299953680c7018c1258ae280f7025407b40639452069c648807b191a1b0c0318c8e80f7035c07e8c4880c7069c64880d7189201ec0318c85062a4d5c65488c1186e1e3c19888791846029c45282d2834f018c64281a7024e31220d3c24b15c6069c514424b80c6049464241a780f60ce419f8c3718460a9cae38c8e81fb01ec5148c8f01fa32446469635067230da07ec711051101ee0318c8500f6140451480fd19220c54647959b01ee092c61b82531ca244540d391570e06454c04e889b1ed257fc6038c7c834f28a407e81a71921094e07e828884971ba418a82f905c64d44ae38e8f048e308c15191ab16b5069e351939b1919051e92280f681fb03f46478a2900f6069c0a38c36834f58d464641478df24914acd80f681fb323c514807b061a30dc8668c8d16c603da03dc063190a01ec18480d7189203f4648812515c60c441868c23186e433445d960901ee323c328887b040a0bf453c8c7281fb018c6428315024a2b8a06bc063024e321203dc7f923f6018c642812515c628a4a918879186e049c62480a718e601ec5988c912b72323203dc063190a049457187f923f628a443c80a718e60284a918c370a3201ec6488a4d0ca21cba03dc063190a1fe48fd812515c628a4988851910f2029c63980a109ba1ff440c8eef13ee1c5430e84810916478c9588c591a2a319c9258c7c80c732340318c9100f6312451484bf056a144c4298845103249d4a2286a31ce6209a031c0d700f631245148c8d056a12fc27c87d118e6144c42788530fa6211493a80fd1846038c4d9919b26f61b1c93d92fb181e1a8c0318c590a9e484463e846110760e742d1886724561f240ad827904f60c2ca5840fd991e01ec28486d1067e1ccc3288c730c3a32346248a29097e13c42e283e904962b8c427885125b230dc4158bd50142491ca1b8b930d46209c62c847718cd01ee03d812315c5035e571807b8b8a3232013c015026e2f32010cc6118ea002456e40159086005200dc2fb0a51005601380d70042005400d880500f614c429c81a70b6a03f4195825304ca01b40a38ef707e62752132c021004e035c40288c5135d051e07e825300da051a129c8f711bd051e07e802701ae008400a801b100a01ec0d3853f0a623bcc76f84450e06184477d40fd804e)))) (q (q (ReplayFast.packedGroup 6 0x10865168c932b72325a11ec50108a64a6472b83ab013a139421087cf047a1a0c28ecdb51c0e078470c423d812e026c236809d0a02114c94c8e570756139421087cf09f204dc012849d07ce4af4028823c89f33a6c0038e3b03ba36f211ec4e508a6127421d809d08421f3c1c2846b093e0eb4092933f024e195427c851d040a16441008595047a188c6e285291b463764a308e368a530bdc0f08b071a0a029c6d3451d88a62de227cc45309ca10841c2846b1cae027412a8b7887570e5c33a83df093a10d21b8c25508a6540c09b850106e21a2c161849d08d60f7c1c28eba86e321d435c8e3120f20bf41b890c91f510b0e04581370d16176c488863d086a10541c2852884ab049404d84532a064a6499f81370a02080c102823903fe0804341867d04aa0b2c71882c30756231421ac3e307be4cac25487288757022c44b86fb294e0bac1c288d90d6a0eac1fec2fd06e243247db43aba1be434c1389473181250a21b8c2fd03c2432488142c38402022c09b84cd2b0a1b4c25483df070a093c462425584720eb432a849f093a11ac2c883df070a23642ca86b5047a0954161837102f2518458982fd1b450dc66f18de70e063762161c4e709ca184c28e8e3684ab37346e587031b7908f624e849f094225246d28dc128c2376a0eccedf1dfa1c0c77d41d7902a0b140dd4145a8261562038c071215103de07b8239089a190c0138bf70e7610f41fe85df09d210fc1d484a9092e1f7c4b18137028a0b149108a8704fa075c12a86a1047a1ae20a2c02712c61134321843f075610f454e80f7047204945fb873b0fbe47a40a287c92c7a118cace41458472072434a967509f60d1423190e281ef03dc321844d004e2fdc39d87df024a27bc5ae8b53028a2a9a0becb4d13de2d745af8b4f2c6a2a9a07bc643089a009c0928bf70e7610fc24e84ab092e1f7c4b191e90a0214240b980f7046a05f42c98e69129e331c1658b2302e638c403f90831d5e51cc86491ed140505f611a81c90a6103de0138963089a190c0b9807f17ee1cec21e85df087e0ea41d5849d0956125c3ef8501026e1f2407b85bb096a1864b1882c90d2a05f207bc44d0c86009c21e87c902e62fdc39d843f095212ac3ef852f01ee080492682cb2b0a1f520bece9106da05f41b8817f030e3df20bec3711d223a2c0be8e8481ef11343218027087a1f244b1817300fe2fdc39d843f0756127425584970fbe140448380f71d2e084cb18924d04fe38c40d8c82f1d5d03de2268643120e05cc280955f0cea253c66380f682d33adc1618e8881ef01fc001908b13163dc4038c1e11f45009e226821504060764093802702e60b2cad040278c86080c0ec802700e205a427c844d000602cc10a8219011e04dc07b85a90b5e06c4127843508721f2425a82c481ef113409b958303ae03dc35e86350a7103de07b8a6089f31404a0087cb09ca13a446240f7a3d214242428af101ee52ec18a8009170501c622686430406009c0ec80b3042a02c40478509026e1a2c48a85d5082201c427c81b51b3a000c366c48514c200244ba44f987ee182c27c42c383c23ac20b4c035123623a2038c5d500e24ec42b48a3f0c3101c609b853911d1009e013807103b2080c10a80d3058a06c40d985b301324eb2013c071039a080c321844d026e05a412a86cd0162086410a8137089a190c10181cd00e205a412a8099011e04dc01384cd1cf505a61d4816884ab152422385af0d1505a62d4816880e307240e6820301660864058864305860b9c226868b01a647a409b932b0132005401385b504aa14fc71882cb1d5e0b2c03891f5129a41ea31ac3a91e190b0e06981c923d202cc27d820304320b0a298c2e70d150b0e06982c31f1241ea0ecc1ef089a080c321808f0a62085410c81d9112e18d424e86b70d29241e2b589068a6304dc34a84650a62475c29c49598b96020c0e349578112015c01249518b522612309ce671cca13aa2eccd8f1b1a13aa2c0c5810c2510be21785d8929f1584734494b953a013459249499c92392c2574937890e1cd2498c3b91d8920be6fd81851f350a16142822a8c1b190c8e443ff8c1a51342a440ab8a0e13249f98467244602cc05583ff0c1a141c417921091f312245084285850a08a23dec30d0f7917b62f688f8925312fc5b44923a31a287248fc0cf004924664358c3e896712cc25f8a24922f0abc57249138e2212f41d984f12ada2e1c5d5884e827b00ac09e49118bb6075a487c56b169118ae843862b213524361288024920f1594345480da9de10821d9c80d145907660ec83b292030764a7e48fd83b23bb21dac1d9249d0dde0ec837685eb07641da40f783b20bd200ac01501ed08f611e80f681df0764077425784ae03da0e7c1cf01ed23eea4980f681a7034c07b470f83b21c3a47bc1d9277d23d60ec894e91e707649b545b58b6a03da477c1d92a6523a60ec8ab691cb076454f424f83b2093a0e8c1d101ed238e47e80f691bf510c07b45738ae603da46ec1d9278523469bb80f6919b07645ff441183b210422a4c54901ed23260ec95d2918f07649cb461583b218520a7c1d9029d23160ec953e914b4fa407b411b83b2046a3bdc77b01ed22860ec922e91330764875489783b232fa449c1d9130121ee0ec947690ef07649b6484383b2561a41cc1d921d920de0ec958c9067) (ReplayFast.packedGroup 6 0x12cc1238c9308c628b461384bd0d8e49ec0718c5d0a2619045c788f90b5a213c429929d042a080c83f87d3108a49d444f95d116bd12ce284834709662e6cabb44b3893213c428483470966143cabb885b10064fb41a386d108c6011c0e444998a12250a240c76d0b921dba229c72f0f0a091212ac1c904a910de364948c886b50ac1a74421a92a057a1d5c0e1062a0d3c96287f90ffa1374777927528ba1c521c7c925260d03ce07987aa853313d414c424f8d3e093a1c3c0332b310b8e09a8956858b04dc2c042c380762aba0cbc19711d50a7609c869b088d045617e811483cf02642da41d1acbe07420bed0e9046a42ba07bc17d01ee049457340f781ee05f40f392ad024a009c28489eb0bf2353c6b095c11ada113411c90ae81ef03dc0be8125004e14244f540f7824a03dc0be8ae681ef0c5407b82c5014e21e48fd87f9053a0ac41a7429d81ee0b140f392ad024a009c28480a7062a1b348d88b8d2b822e5a07bc1e7255a01fc09280270a12113407b829d0d9a3bca14ec31503ce01ac1618ee3041a0e3a07bc1e7089a146c24b849301ee4ab403f817d024a009c242829d0c8610e427482e3046a0b0c55d42e39d5a14040ed88cf00763a52162c12515ba2d54070831505620d3c96287f90ffa137477792750e2a12049fd417d83ce4ab4013817d18b60b141719393089a31a45818a2a85c705f4515817d03ce4ab462d82c5070e123c240848b004e31a418a843705c61e5c63f881924950e1e01382c5062a079c956817d18b64d5c45f88c110621e3c63486e514560b8e162831503ce05f443c80a1071e31d2162c12515ca05f6013850902fa0024adc8a2082fb04940be89dd024a0b1415a8aea858b04949d4417d83ce049495682e3046a0d1c0e489dd056a004c162830906260bc456990850df605f416542c5824a009c4ee8adb056a131437485090842598416242e385fa425411c829d890a4ff20f3c3ab053a0b8c0de83870dd207243bc82fd0bf622cc3e281e6870f0b8c07b812507561424573831500120f046b642e38a120eac1718009024a2b9c28483ab05c6002409289dd070e0b8c28483ab0012049456f82e3053a049428483ab0012131c3268ad306620bc437d851710690e1e1d584f705c61424004829d024a11bc355851913ba0ad46f8842105320bf418485e3046a0bc400f90ad0df651a2171c387062a0d1c14e83ab05c60cc4178965f19261b9c37d8aff046a05f41658fa720f505f611a816102fa3d042a48149003d0b8e1c38c25261628aa162c0090d864dd4996429d824a0eac21a8c3908a60eac1628435276a324c1718247068e1ef471882a3002629ac45686f30ef228ac65480150539114e1d58387086b142400489dd0a12002415a843528422b9a21ac50900122b52162c3ab0e220d1c1a284fb0a12118c16290d3275600249a344218d861bb49ac43ab824a009c56d80270756318c18a8c690fb212dc63543ab804e31a4092802715b6009c3348a20871f11343218bf6870f049457242c380d63ae2013c125004d09160038e0703be38620bec5370a5608e4a4740278586190c438845307ee4d9c229875b12960fdc31d85012776190c255849d004e19f433a824502fa026c27586390b2e0c0c34f80ce804f1f7c0be809d004e08e4acf83591de90b0e229838f02fa08e4161809d05fa422a161c2c3024e2b5a161c45302fa10d41c783ab05860ff4093809d111e30ac00980970dd2108404d86b921923af4621839b187e305c2658331099a24ec5c79679070d10d61c783ab05860ff40938a1c8843140423384c708f2226c9e588c487fb4b0c04e42c3871e0b0c0be8239013a0bf4ad242c38586049c62743ab95ca0b0c64a812702fa0e3c625823907561ba421083fd014e467466144219512232c52043fd8dd24da461243ab813a0c5417e9441210e0cc438483152b3651043fc88c314a90e3e573812705861084626437185fa312a170ce7903be39d2164c6ef056a2c3457c42c388a61cdc9c9878902fa0b2404d82c30a5a0e52164c4530e6e4cfc0be84930a0249dc161c0130c8208e434685b10d1d08f602f802482fb1a9409382cb024e0274092817d047a132c26382c91c620b0c17e9594859338c435c807f21920b84766425586624fd43d5890d05d905f611e84972776132c03f8499024e1cdc45b963f24a60b24718817d21c23cf412a8234847b0274a6b809d0a0208f42339543071e226ca0288c485c32dec386427594b209d47c581e1208909d60ed81df1f69093e17585dc847b08f403f809d024a4cfc093824f0c1609d435c8e3105860ff475f90df13161aac8fa4275824e0b2a127c23d013a026c0929299267e049c1ca82cb049d095612a84d505ee2c1c68e8a571a0a0e6c677425585fa0bec66d8cdf15ee335c1cd8a46849f1ae471882c3049e0bf41fe8b4f219219f433a8274849f01fc86a8ebf21be0b847ad423d813a049494c933f08a6049c2808e57075608f41278255086a1f3c16583711c620b0c1fec6b907f90dc67188a58858731345738b5f145a324c9688c9684ab049c04e850108a64a6472b83ab047a093c1618125267e095429442c38a02114c21a87cf0586007a127c23d0a02114c94c8e570756027404b8125267e049c34185ad0b4e21d400f824f026e13ac3e484b505920dc4294cc4d15ce)) (q (ReplayFast.packedGroup 6 0x20ac8fd8037188610b49ec861d021230ac62689ab066a011c0beca45189d03de01b80f7188e049456b92ad143a30fc036817d18860e6c625417da55a1134321800329122fda07bc17d006e03da0bec037189a08fc0e784f1124621445ea817d0bc608e4383417d806e3134278892310a649d440c8845109e3bbc0be8a1d097e00dc6268c4b044206e4344423f806e1b9c37492f9189d08e601b8c4b189a13c4491885324ea20644288821143a1a8c864886b187e11448e084cf1882310c1b99332844300dc6258a1d0b264bec60b963f189e1b0c37186db129a43242d98918839f00dc62684f11246214c93a881910a22f544278eef02fa28740098c4b03721a3434785e30abe11d462786e90e0e1a8c864886b242230fa0dcc0370c3a19049c78c4e82fb216c3bb885324ea00dc50e84bf04722d3c03582ab182e4b5499b4151899a4c0401240f790e62b5a055c7850505011e19888e311be05aca704037815614241a3812901560dec055851310b61ddc01b881b266d00de07b8347006e02ac231837b0a26216c401804682930c4c1a787f910023bbc92d94711dc903de01b80ab02a205f404e80f7029231b40dc8ae917be258c18880e916fe213a0a4c0f7015605f404e8313047e2b6c57292cb05320b2207bc03701560dec2898853108a05f442787d31dde49d442d880305ae3a742c9823517a60b0c04e801301ee31b451788b126f608845b08061061602644bf81bb12a230f40b18149039d03de1bd851310b6200c07b42d7992a1f5c51542c386120cdc4ad82c318724c0c64a42c384424c0c3f38a1a84432d844548a2e82fb309401b8c2902a208d41a380ab0a12004c64f8c830e82309c60a8851259613c454686e90b8a02740e48821061218745698c1b04562e3c0a3860d0df6307429f83ed02fa1a24161877a82a30d1c01b80ab0a1208840a88c29183a1d0461386e9013a115c0be8c1a82a302ac01b8150859302ac5ef88511042213c77793ff1dc9088604e8235006e02ac99d8511109e3bbc0a88c29184a309c90f85c5259630545698309039218320a8c15104410a6618986c915ca50ec56d88f111da12f426884ef1bee1bc4a37423f924e263c2778c6882a3054462e8a2d054e038c31042219852325c62f8a2f09e20a9c98941b998522ba463c83111471054618986c929364a9c25d4047808e0d3c6138313192d03de189949b0fde28b2055c03701ee321c6458c89044203dc0a88037068e1d046448c871916289c15a9421186a0cdc0dc81c9046a02ac3068c70815703dc01b8c8b1912289c15a9421186a0cdc47d88d10df62cac050809d18ca08d45c780130846115c29f92eb0c3a1a242f180ab053231ea0dcc3470371088657083fd1a2d054601b80f71916322437483470e8205446388c87144e0ad40be8c65013a06e617e90e10dae42520a8c0f7144e00dc07b8c8719160ad45fe80f7006e322c0a88ad115c10546adc8c8681ef00dc01380f7024a2c8a05cc0931596007a057cae90b8a325201bc151068e04a405792dd015e0cec9f68151006e32245e98c210c820cd492f821505fa080c98740af806e05446438a27056a322405c8c3505f202bc0dc8c5700da08fc61080f10682088409094891dbe1a1c758423f861610a2110ca2718ae01b407883410242522476a41b9806e05445138c351cae322417c8c87059231ea057c03702a2289c64382b5191202e461a86ef05f231943628641046a02bc0dc86b91106424a0dccc89190e13245878c21275e1bd441a40af8fa2289c62b845700da435c0018bd3153a02bc96c4151806e009c0928cbb23d21cdc092878902a206e456c8ae5107a01b445b8ad5275622748708edf15be2f4c36888b4837347a4092878902a2009c1a381b918ea31a462d91eb278230e4b2884628373009c8f48737024a1e240a880372c6a00244558c2e82a3251451640b9944e2b84ae38c34806f00dc05c8bd282370bf417b8c3a8173126496e8499017230ec1a080f10242028401b82a3068e324c1658c8310b6200c3bb878b01db08fc07640b989320d040788121014200dc1a3801305960dec1f4885b0eee19049cf811b02c208d405c40ed802619049cf8161017313cc113809d0d2a02e403081d6806f088416b837b07d2216c4018037143630e415a84b506a100de1a58309093206e4078812127664c6c16b837b07d221445ea84f100260be43778369248e24f42f180ed273e1b4c10482151f4e46d4243801f002215c4a6b8151006e02747ad929721aa2a5c2388b5683730d2c16b837b07d2214c93a881910a22f5427882210372491c18586a31812286461282d910d6484460c41b9943630e40dc8c14896b088416b82f90932286c1a582fd061206e460a80f10242028404e8d07185d06e60dc927b0d4619642a2434b85ae0dec1f4885b100608841a582f9143630e415a834e86970b5c1bd83e910b6200c1a5834708c603b4718437b897e12f451542d99866289478a8c1e85af126416b834101e204840508a2d097e144c42d8777179e03b45af42d7893228b425f82211876309c153830b06f612d48608e2921a6438c16c82d70fa2324c63b927b17b62a4462e44b586861262259c2a724390dee24c8a2d184e088461d830b054e0d0c12c86f50d960dec9f390e2844312641a380130df24fb45b3833b0442) (q (ReplayFast.packedGroup 6 0x95406942238f0a00ec0dd813309ce1394235849d092609ec1f283e11a1216cc2b28153098216ac0c7923d03de1784235846d093e0a440449497004a191c11181d102ce1c4c2318e2a852301ec07b427b8376124c628825502661e1401d846d00f60094ad7922d04f6119c70c8e1f1901095634a8452837704cc2368493013a00eca6b923d0aca56bc0dd424386c601f211fcdcf1ba213aa040c0810295003e01a80d3001e179211ec0d30477006c30b4239877620320e7c18711fd035e0698363039e006c06b8616846b0a4436a422191ca096a0e7c363003d06ee04b8024837324c4877417d8baa2d220aac41d0c2d044e394807881ff225c27540f789421274236823c81e3435c87b81e11f6103b60898a5a80bb3c1452581e100b902be50780af03be07847c840afa0ca076c7eb40ab9d0e077c749405d8a4e3c12023d06f226a076c7f0403786de294200ec5f321cd006e0238127008e034c07680ff015600dc00d80ed015e01745d8801d0032004c02380d305da0bc437d87d501fe03c420f8539016a54ba057c04701da02bc3c280f181fe03b402380d3003e535c07b835b01e10466a80814d00224a1a078c04701da017417687390036034c07882f10df61f52055c0ab1e6d03fe11d8046815f034c1ad835680bb0174076804701a602bc11d835b1e6d02be3c280fe80bb03fc3c28119006e006c0238155015e00dc076801b008e08ec1158089044e015c05a80d301fe0174b2e839f0e1d0556023823b01fe03b406986671ef5046602380ed01a608ec7cf41138226077c0ed8fca82273e3c0f0905a81ff03fc07680370036011c069823b003e18aca6b80af8af2328405789130af903fe07680470476007c1ad80f7808e03b405580d281db00dc08c804701da020400d80f70476034c08988e90376164c68b857d2676171467b80ff1a15044e02380ed003603dc11d80f1806e006c0898ad315c227745728ae701e2517c56c8e5715bd046602380ed003603dc11d803701a61a5417a811315a62b844ee8ae515ce517c56f4113808e020400d89911842289c6458c870232322207fcad3122e2772076c04701a608ec04594d701da1f2420888971c36147427540ed808e034ca6b832501da006c01b80f701de011c11d82c701fe242c0aa81130cf605f45708c211916277c600417d803615f4156907c822700dc00d804701a652ec18e857d06f6320c2e2885315a64a3c4ee40ff808e00dc00d80d30b2619d4a5d831d0afa0dec1d98cf72ada0ab498240ed808e006c07640ef96b22d2c5538e6b13dd03b61639458806f048c023401b808e048c02381270036011c00980371912321c51380e12c02322c68b9341186a03b42328c710736395c62b40ed944e0384023960119164d0461a84c5002651ec04b809b099a59e4012816b01da2d641de92cf2bc103b6023823b144e034c040884300ea522462b93eb073631c201bc01b008e034cb0089910b8a4cec6348a2b19264634428885b10421ddc4d591e118ea136c1f58df30fda028462d92f701d9006e00d8ae1024e011a00dc01b154e2774572837b056e2b9c1f4885324ea03fc490401b806e2b8400d89dc806f22f4023401b808e020412180d300362b7c1948be902c200dc90994ef1b5259d433585b3115e584a01bc0d3065205848d5921301de4974a948da88037011c0408243239a2ba457286c3097e23b4478826101a600dc23784ed2332213c42888531dde2f54422832923562b9ca39824726c64d6437493a100361b6c411831f0e0e15dc2a887f50bd6219207fc0e1008e048c57280ff15be011c070812315ce0384247956d276e214c35188190fb503fe070804702462b94247846f0cc503de322804681db011c11d81230a12171407686e1074231d2078d27b0af903b608589910b8a02bc15f8c38808f00dc07b80471882009c6238c4d01da312c3a084bd2ada1904ad58a1110a6305c4228b9b21920eba076c037008e31040138c47189a13c40788ad71246216c3bb885324ea211450e84bf185603dc6258741068603fc00d83af0d62305c5a792d9014203b207fc0371896011c6208027188e3134278892310a649d440c8a1d0d46432423b891881e300dc0238c41004e21cc6234047806e011c6259379006e04946234047806e2f7c4298845143a12fc0238c17189649ec1d78c3f0d464844864404781ee00dc0238ad7266e02842848deb18862e4c5ef884f10564d3c1ce848b091a0e64aad833d01e22874283885324ea044c5a78161189603fc368874081ff00dc61f84bf17be214c93a884510a220842778939126a195492a829f188a0a8c9c186e301fe1a9c23885c32665044e01b89211895011e5ef885324ea13bc01b8113014206e460b80471856511c627932318962d3caf08a1c808f00dc0dc8c17008e044c0508963187e190c5ef885b0eee2a1c0be41b9806e044c050804701ee2f7c4288821109e47ec277898f27ae313c6158a4d066a313425492cd23c105f697b8b4e822700dc0898c2b021237cc50e4113806e31345ef88511042213c08991e103720cd4198817c822700dc02380f717be213c8fd850909b6044c0748c1724d61d020dcc0470c862f7c4288821109e13bc01b91e1046a01ec19a81c911f6237c627877b272a305c4aa8295052600ec12a404782162f7c4288821109e) (ReplayFast.packedGroup 6 0x5cc0c985308a8b53a40bc9615225914fe34391388073150c89281911db23c947e18829063644b40b981930aa640342a288ef007214fa2a2c1731e4a40347e1841b0a7f169488d419180c23c947e18ed9224a06440f5905124de1eec9038ded225a4d141c3911a83233b647928543224a3f0c015831b032205cc0ca9345201a3bac88d41919f863c9476c8543063605cc7b191250056010c89685530a7e064486d80f90286186c3d283ad07721e0488d825308de4fda29fcfc3225a154c0b98ed9005614fc792454386c644e229fd1c5201914e623882988a6353a480645298ac20a72235c46b0e5e04dc2ea84468a4f373c0ed8e428a273f6c89581db20d1036601d8785112a54041ac874b29de05cc898852d0a5e152c88c8513033a534c0c490d91dae149c06c8f2311ee10040868f608a4f03e47b040d9a25a44648058045005a0d9c71b8e392246149c43788c705d63d8406c90c68a4f402c096912d209e171c0418527041e44bc1c994e90f5a365c3a6884112b2030c34982cd04ba431a293d04f010644b42e3812d0c52099ca7387ad1b2e1d340e380c3059a0974496451386b24232287c5f308ed0eae7f281e122fd0d3614d90b4868f104c21743318076022c41b429ba172195c85d42899eee3de432b8f7483a714cc2a0861107d900861448125080214240e9800913ba20f401041d3824a28ac23b840103a6008601084288513049423b801b0802142414485f105360cc400493ab107a2b5458689da866311dc1a68a2a85370cfc36883bb11760cd45268cc1040a185c70c428995ce0024649402188ee006c2008021077622ec19a82050bea185cad8402188ee074c092801b068e1cfc2008509164611dc1448ae50d8616fc56c880500424b5c573428988ee14240048117075631d440291f483a7049420082a31f4e0ad441e850f0662074c64a831529020a2484f809f05fa2a12144c4010546074c32a828883a70eec45d92c903a60a6c96d450f824a20f415a8c3910fa2a12214c1270a122c8c214834f0ff2144c535850e8a272b94ad38ad48a1f286cadc8c3889f7449c0f08fd889eb3d747a48f6129aa3d8a279c41b007a20e2276ccd51689137664a8c7516122b9226acc2b05f63132268c97905f62682267cee1227e0ee48a24485806643ca232c08b118e19bc25d874288a7386470a86571c3910c681781df21150fce0ef8f4c8443007c01d887b06b20fca07fc0ff0f7203fc1b1846504410ebe24282e51715088606983630a3a386c06b844d05d613ac0ea835b01fe1a6c1108561053a0b142c3822d086201c2110c0ff024e034c1b1851d1c36035c22682eb118a23a40b4812306c21a6c19595d508a60884290836301a605a4091812706c21aec2b0832b08a61b82110c6370c1e171424240ff81ae03fc11e80d304420bac04b88968443088407f823d06c611b435b83af083a384a110c0d301fe08f41b0809701360b9c159801b09820882261c2e705d64a12260c13904a213342a144b7896e42da07fc36101fd12ee37c8896896f3ea40f0909281ff0d8c00f80d30a3a386c07f82eb0246049c462847d08ee12dc2f984bb006a231c03844bb88fa034c0b48b6f1eae527484044b788ee32046448ae705ca205c5b740ff86c6007c04580d30a3a386c07f44b5895612849af844089333684872448f83520c6a246cc0514fe17144f2448b89121cd223bc01b00c511d600d874688cb1ee404e8895003e386c28e844d05d601dc03844578d1618fc0314453839e20ba226c08b01ff1f2407f418b81d6153a08cc27f03160462112c2290e4e0892150c4cd05410c6e00d831a885b130c03693810bed10a69ce957f164510460158b5129990ff67248e4f0cae39321f6c133026e007a038c07121150ef662588a3189d0c0e181923e87770ce4b0443b3807623da023c0470696077c0f08f96875f488c9428ffe8157297405581e103b63aaa1d0cedf03c23bea1cfce431b9e078473742e19e463c1c17094d51e3d0e767c081e1203d0e661bd839903c23bec79f902522f627c48b2439b883622321ccd1392266448480994d51dbd0dee7ef8fd31f0e3a54a6a8fe286df3f3488a81e122a50bde17b82fd13190da67df86871f8d0d2e531804686270c4c1888abc867b03043b9885517bd0cee7ef8f8702fe3a52194cff5030a05e474c431da25a26fc88d42d98116080439891bd112d0b5e59b82c903be41b2164c62523021b648bd42c795da32b2161c02b23890afe8448eb1211a26fc7f842b78bb6173c00f42ad88da13aa0a7c1f529a607d44b4803b02660ab40a781df000e07fc045820301ed053e4b48785029e0a7c23381bb23ae39547178e651b3e36bc1dc80f914d90ab60a7829f08ce06ec8eb8e351b2a299c71b83b914d9053e3c2814f053e139c235846d093e1284436825b0076150a155c74f0609053e09984e70076053cb1182f305de07fc045820d01ed053e0a7800703ea00ec23381bb23ae0aac43d855a855707d40ef82aa829f07d401d813303fe022c43782030a5a053c07b42ab83ea00ec23381bb23ae21ec300429f833a224214cc3670062275c6ae88068523119c1cb425588ce4f74a77809c837706eca77825484f70d8ca92425588ce06ec04e93dc831f063c413422380f600920ddc49d092606ec4b481f529a60f920ddc1bb0446))))) (q (q (q (ReplayFast.packedGroup 6 0x52e0a586f91859052e005824925a64eba093c1150669048e250851d04062bd2089d18b011606ec27c40ff8cf6055207ec2fd08e503be0058c4681cf002c16040d781f23d4a069c46f1ea6560406491f920e9034600f803b007240a4041812f1d62010c0398f532b0203443dd887b2a09020645082170232424c81490751ea6032429c405381c23892007c505109a1cb491184888017002c00780ff024e0204aa9801d80361cf2007c00f0016052a007c00b01a6014c3b081270102516400581270102515c2a682050246034c0ff8237040611dc3708279001e044c073801d09ba324a00ec0d300a6049c0409457046e00742de80fd01de171406b40fd9cae14841c5883881af4ca444180d7230103be0058053024e0204a2b80d3073e38b411b801d0b7a07fc09180ef0136044c72b88c726524dd48ba40ef91d203f413c91051eee1b3c77d401d8016014c093808128ae034c101823703fe081409180ef107223a401e827906f60e643078b5d003a0e8414485c50d9e4412029c23d0016034c09380810026006c4798053022608fa029c23d01a6480408980528297034c1ae81b3047a006c1ae80d3029606ce84a816f877e42e20a5c12701020d54069835d171e048c43b841f08fa192c110411381021be40a581230df61bf427184e70136002c0698365046e03bc37085bd24021d8417581ff052e09e406383dd0225052e040800b01a60ba41ab40ef81020c9404080530df20b5c27184e70246002c06983650dc20cb4a89956700fe235472b814b05d60a5c077857d190d052e3b0822f11e6477a077c063052e2f8c2cd86b902de45f2029c0810246002c17381b3064a020400582e7055e025c04d836505e20bbc12381ff00a60acc2608ca301de36c426140538102002c173836505e2034c0ff82af1c5a0e7c03b88c505920f8c995805307be484c04082af00160c9c0a58550864f034c51b8fdb03c20d4a0a5c08101a62d740a580f08593020400580d300fe09e41bd855105920e82173c35b01fe0bba0d9c23701a606cc1b282131e6d08fe1fc853d0a5a064c2ea8e2d073e16620c9c193047e13aa172cf0303c23cd216bd45901010b2603683ae830f2a5c29f861f030e151209ec13d00710abe19391bd2c1208141b2414b8cca0b941578aa88017002c0a54243966e0b2431285430db20b5a09ed1330cae44ea005c00b064a090a005c0d3027a08dc1b282f5001504f609e8243824e0202110cc7b05ca2b7a09ec01b024e1cf401d836106c6034c28281270e721be41788695011607c4aa98123281a0d64449813d0c3a1c8c32884c112ce231c85694731ade0b946b4947b1acd04f609e841308ad035e29384768103034c17382fb0486020406b90948103090c17380d301021e1491e852d11fa0884643424385ce034c12182fb986a0bec64442e781a613f4197836301ae53bc3c2889505ea11dc2f9803905f62dbc61940d786c6034c06b82e70ab50cbe27e80d3065e0bec03e432f94ee0cba27eca3b09f9156e00f851d1c3611322a8c9ff132227621f9c3f31ea5151675b81df1d450fce1f98f568a87077c839453fa04e077c8404531893e066a293c5f31911064685f819089b341840ed8fd0891f52d458943bd883a007a18ec3bd08ed08fe701823e8327149c003419189121cca000c57b240e1d4c000934a827b14143c387348073423c2a18531201a00e489a820520a2123c76c80450322436c0bd813d063613640d0803b225a0c742bd88f71e4a47fc7b187b3005203e43b48073075a0ee40c944d9891e3b640c8813d063614c480690db02f600e489a8fc3036e00ac107821122223c9413394e7224a1eb49a287a122361574861413d8a62403486d817b008a00e489a820520a207d47e1853f225a1364792820d2222099c0ab87ad0f4204f226cc4d922364d148924191891e3b6401c9135040a4144298900d03223f0c2a2817703560c6c108813f1e4915162478ed903223f0c0158531201a44b40bf8c98863b123c76c8531201a100418e841b224914fe4958dec832306740c8448f807244d42478061007203043bb888b0cba018a298c039041644d2247c6712271064e348911a8073423c0c980390a6206740cf81a10312436c76c912d201a011424794f50f661da429f911b077255747b1453fa9de00e2298c543032200e2247c1f50071064e01c908f02e6064a1e5c01b0b6d064e2a18191863607d201ccfc3007244940c983cb1db201340b98e3b1c7a20b489681790306064480643cb82ee14c20c9c193211d066e27582eb0899064e7e181931db200ac892803904124034a7a87ad0f42066c1e58485883600f447b4193807201348928193225a06b441641938072123c86d8543224a3f0c89c853f120208340c99111201a09bc04480350bca1eb420d87a1090a446a29fcfc30aa600e4933879f0412080c80685fd20a1123e2a1912500723f0c0d4848f1ec600bc29f86550412080c80690510bfa58543cf934b225914fe7e18f63005e150c24791250a7e0eb41ed912d0aa615dc499453f835201fa298d08f0412403201cc039211d0f2ea3f911a833737b40a0912d268a446a0c8c3cb21b500e67928fc31c7638f40c88ed9006a00e40f5905124de1eec9038753224a14fc2988545201a066cafd83cb225a0f4486d85532236060c01991868a63) (ReplayFast.packedGroup 6 0xfcc069807302e6061c0a680810a560a140b840739d62010c814828d211200b41b3810d0332063c187908d01a201cc14c80d70192046483a40d39d6242240168367211a1d943b387491012034c4eb428da9de04320ccc10d033253bc8468ff100723ac4a6a908883330d64086c1691c36147484582c508ca161c086819902e6154403784a701d235cc14680e6821b007c1628f5308ca161c84584f3211205a401c83d701d201b41be801b096e560449f88cd02190df62c3801b233d066628e8e1b003e0b147a9846502d23e74015908b09e611e427087a50f4e1e04407837d0a7241d46aa806d01d20f240cc45398b0e14a42ef819a86fb3d4c8448039003612dcac088cd2475066601c8f9d0aae00ac8448e1b0a3a3d4c27087a50f4e1e04407837d0a72100447781988a7300e47ce8557005641e406b934d0c350666145819889c300e4b358f9c88cb00e400f82c5042e424484584f31f3a155c0b4802b061e0cac53e88690a8d0b16845801f09e61194074830f02d23fc42eb80e900da3d4c7ce802b003e00e4b36879f0f4a48ac3c080dd1aaa560483a85610d360b14a7a909088cb05a42eb80391f3a155c845801f09e642241d68465090b17d423b446580562c7a1eec4e10471035e06b907886db01f423284bd05cd0afe22880e880ff01fc0fa801b029e00ec15f83dd0a32231c38f82e6857f01fc0fa80ff00720364a7786571db6403ca6a911c80ff006c15f807f03de07ec01c8329211a3fc4814857b0b8e48c4788809d2b4a525a03fc2bf036a3ac48468ff1008a01fa15fc36d036a14fc01c801f0bea13cc15f436d86da00ec47b848508020afa1b6c03b1c0e382428c88c709d20db4951909d05cd0db6200841b057d0ca629c9090861f3ac42a1908c844b413c1dc904a82ff00845a9407f8a7e00e404c809d0b220c3c2ca8f9d0d2a08940bf8eb12052171c319807f257a484484983ad1e224f74431908910161eea112d4dd0f6a212419483ad0a8e422c28c845b212210cc112432999ce422a187d56b03ea3e342e3830f06520db495e8f010a9a0d7613080e6861f171c2bd94dd24621eb47808d97041a084442e8fbb1f8a195c425830f06b916567a981f51e8516460bc875529b9163e2bd8179294116061b184d1059656522bec517287d14fe00d83630a7e568a2bcd3f3072d154683c8eb103023e722a6c57b02f2057c7c687ad1b2e218a2a1c3b9211114fe18d81f88a73195c84645239d32401c1dc900a8647422419190a289ab0b9c8a5442987c62b1c074411b82361352190c2ab1775001619087f10ea61e0c0ab8523000a49621d4c4630a1210a427e41d183a20ea40a384e9144501d603a80e88a4f48748c843a3874603a2290c01b0375132e173807c844717cc111431d899603a202bcef101d1005e63785e8801b04d4006801700ae167a0dcc1b921e905d687a81752039002e005831c8323002c0c844658016119223ac00b08e9135600584d48a17002ca98422580160892163c00b058d13f6005939c86e3002c1b844dd80163e22268c00b1c61075e00581d68983002c37544bd801637ba247c00b091d118e00584628967002c317447d801634b2239c00b0e6511be00588c887f3002c86443f5801655da1eec00b2a310efe00594fa875f002c392431b80160c6a094c00b02510e860058c40873f002c69943998016310a1b5c00b14bd0d960058b7c86c7002c3a3436180162d3a1aec00b17010d6e0058aac86af002c5c24355801627d21a9c00b16d50d160058c2a8597002c165432f80163132193c00b18890c960058a1c85ef002c62542eb80161cfa173c00b0e890b5e0058d428593002c58a42c180162b5a157c00b13c10aa600583448513002c627427987ea45d211ec00b05ee134211bc81708ed088e17e8038824f0f8c074c477046e03a419a812682bb01ec04c8d01029702842cf4127829630b2074c0e9001608dc32a8125024e1d1c8e34127847a049462b812702ba052c67684bd04960bf4677414b81d2052c0928c5682bb08f41548222817301ec05c414b847a049c185814a81fb12cc8c840e995b2042c11b823d01fa049c074831102ba29cc3ab82a90b1e1fe4ad991fb114e2924b328b1918a5057611e81270622052e8dd8c5a824f052c60c40fd801608f411b814b0caa03f462b919102ba2154442894119360ce419a8cb706d637ba07ec23d029603f40938ced196a042415395f0824f08f40a5964d2c96326a07ec0e1047a08dc0a582cd04f20ad407e834f28fa049c65b40fd847a09e411b814b0caa0c4465b896d066a0bf42f980fd007232cc47289fc84f3353c11e814b196a0c440708127046d052e0a58237846e317a0a5c23d18ba316c0a58a65185a09e46298c5d029622ec30e85ed066909e69078c2c82972b64092814a849317c401c415d861a24a20a5d2d9014208f432a8c570d7e314c3c8845d049205740a5424986a2422c1518209263508fe2f982fd01fe00e20aec15d047908de62d823715b208f4adc8a1e846f08f40928236847b002c61f423798b6315c11b85c515b108de11e8c5708ee08fc524919121f2213c64d93371bd6028411b423f847e4ce405094c70a16314a11fc4bd047e28d41548148847f12f415a8149183108f6a2a8a1e846f31bc6294223854e29ca110c099044506ee005874700f9)) (q (ReplayFast.packedGroup 6 0x140409284eb0e2e12742368397044206ec17182270552003c2be851901d248545e98463037106ee114816301ce137470241b182d6150429a853d003e15cc2a485d10ba60adc0d892a30252141c99084eb05ce397a0d8c01f0ba617440b5809900f6150425981290a0e03ac156854e834f0eec00f853d0a8214d42f1816b0a92078c29a8541003e174c2e8852d08c200644b384ea82d7007c2e885d30a6a14b40dd4019803e14d429685d10ba600640dd809c8033007c0e782b70a82185c00a8019045208ac0b5828f03cd00662a0801f0ba2174c00c846929da13aa00cc1cf0a5a007c30b81b10a7a14d42a0860504c217442e982b7034e006423684eb0a0e140ca7041a781320b8c2f18003034e07740f1c50105ce39c20eec49509d64fcc6ee8e59072e2c442ae8e52839f007c2e885d30a6a14b430381bb88d636dc27541b1803e06c4303867b1e6d06c600f85d10ba652f42758541003e055413085d10ba60adc236846704420e5c0b595111baa36d470e8e0d0bb21574588419986a60d541b2835b05fe0d5a0c8c1b1039e37ec75a4189846653a47fb418786c606ca0b8c3b906561a04038414d803a06ca0a1c2e70365046653a915a81b3133c093409185f22d7a046c30b062e0d6a040cabb05f22aaa03fc329007101ce10985b880d30d3423b40658eba3b3a01bd0a10772429a014c01b037600dc039806912d210a403f856f00ca100422780e900520242032c01b011900a60348073006e25a414f831b0312046401c808100fe03642b7802902e6148c03283b916da1b6488f407fa47a00da014c119005201cc01b806912d210a418d818902e601fc09e4091823200e40148073006e01a44b4831b031205cc14f8ed31db63afc76b8edd1d0215541c986570db248ec04885a0811b01cc034803712d210a4014803b11ee179404692a30232146409e8062823301cc034803712d205c2014c06900e600dc4b484290ce600a42b5841d0c2900a60398069006e25a41078211040a0c6c0c48173053e00e417080291da63a9c75f8e991dae171c041804929be1eb46cb8809038e0b3440887af1dba3a0436c923b0bea2db2014c037005248f2089c08d068d020608c90d8805301cc102803700d225a418d8189042200e41708043041e1bdc14f852f0ade036408981190052020208cd0d529aa3fea089d04b29aa3fa2014c0830051020601b807300d225a418d80d9031205cc3d6876710be148caae8f48805300e42e380d90efa365c40481c7059a0b7c04090c504ba13d4061802901f20352040d4d50ec6275a01bc0730102082c01b8073010208143368113015e06ec28c87608227157c1da403780e6020403484290ce6055403480730102081401c80ab006e27cca6a8fbd03ba412a040c08100fa11d403484290a3201f2040c11300d201cc18d8173032a02047698e8d1db63a64019855d04060662040c073063606540d58173022601a41008203023202040a18fc5223a3c9c8c290dd201e444c015804304ce37240ab4143863605cc0d58195040604640408039040206f42e181431f7a36ec6df81e31e023ebc7bf8fbb06ce00b42aa87c3008615fca7a82670f5a1ec43d984210efa1f743b48f4301f255741d883b7057a1b042e0849082870c6c0b981950406046404080390aae00ac0a191c5063605cc0d58081007259b43d28781032a3d247fd80f903d2094c7fc95290ec5050e0158f1f029a3c1a08cd16f222e3efc80491271dd63c82089c1190226050c30b841d224d05c6089818682870464089817100d206440a181868333471473c414380d23b4c019855d00e60c6c0b981ab032a3afc74c91c5028639e43cf820d245609bc768419182e201a40398191085200ac18d81730356065486b91172012157402294e5251a430a0c8c119022605520c7c145228504660b8806900e600e4055834b03ba00ac825831b02e604640c7904f044a151c6648f4e831f017418d81730072155c1a58195238a27ca08cc31b02e600ac01c8557041204644f941719f8a05c40c78073015e06447e38519037506463418760831f01a47de8171007215547c68e8d00e600dc1dc85770cae0c6ca3281731efe151c4339217108e0da42e5846f0412081c611862d00ba03b418c895882e301a40898171030f0554214417181023efa0a6d4f5024715746e441199b9253d2089c06900e619fc33c8428821b235c173961b0321035e07b84ea80d3044c07494ef00e6043420d831b02e6035c01c80af040a07fc10184fb1daa3efc8048f2100d2236a089c52129de043420a8073007a0c6c06b85010232044c275846d09f2048c09b802482330434039801b00fa0e1418d8013023216ac24382ea8233145c08c410da9de043208cc51905d64a04243410d807a179404688f71072035c057801b021a146422d82652545043601e883901ae1d82068d319040a02ba039c07301a2035e20f823a81a70f9407440d181a210a4039855f01a601cc7048e0711b9034e03986752129034600d815500e5020620e86770c2d01ce845810d007638247038199031e0a3418780e9010201cc34a844d08a2113c109836c810304340cc818f051a0c3c074908b01020eca039c28d021a06640c7830f01d2422c0398081889e130403e4073a0523c440418eb1008604bc1469089021a06640c7908d11de) (q (ReplayFast.packedGroup 6 0x29c157405d89d6011e2808128805b0e6c1028005063605cc014801b03fe080c1008047005a3a4c7738e7d00660124055402d805a3f448af91631e6200ac2a991c4805b06f401681e51fba1f1c4df925b1fc62f7c28c82e7097a0bea016c02d008a51fc055879f00ba3cea055c55d28fe47143cf917700bb48aca6e4047a04a146413d4005863605cc0148593035606549a2868500c602ac0028de120023e146f2901b03b600ac7f5947f040608043d287a71e12405c3ee876900863d2c1a480f92aba0ae41d883b704d609a441d9248800b0c6c0b98195268a1a14055802902b2136418d8029268a1a140b9819501560564022802d000a083c106804700ba53943d687a11b2e032ca3f8f948197256405ec2cd026100160168367063606ac0ac8275008a04b403181950b2605cc07682670692055c3d687b10f660d046cb87dd0fe60b440028017063e0bb412380bd0c3a084432d805d10fe020c08781111dde1d640e380cb0b9a03e49c682ba817b08bc05092650179056618d81ab02e606f4102820102b20d140168340868b0114a7a81572202099c8a84159a2823f448788f6d04ce0d2407c81588683164c3d687a100c60c6c0b9947f03ca1f044408660815702ac7498ee71d3e080c102855d006639f48e28ef8858b126c25583a4854f1dd405e423186120b44b0480168363107c00f415d85a2005a0a5c2e10e5203a207ec65708ed038e949952a81bf0bb400b4067897e0ac48c8852710a6216c18492750eee4fec5e780df14dd005e50d834501fa005c07185090036019c0314149813201ec0a5941481fb03f400bc017182903f61a280e3024a2b5200bcc3907a603f400b8149081e018a0a4c15d02920f4c67d93d1160d05260a48c35004e018c0ae81b11a3905760ae80168363052461a802700c6005c1e9834514361314118898d160e038404e809b012e13343c683411a0a029c6b781b10c3a2ddc47a957d035204c20a4c017054e0f4c1ea80170e220b140508b07014e34141c6814887ab286c1bcc3791f050f4e00b8125186a4b6405082c59a02286a153c15d08ed005e1a282a7002e30d41628a1b1a3a56e40928b06858b0a9c69040178a12038c50d82a7194e34746909463160e37ac99b8d050142005c23b42a788ee0d141538c3c80af0a6402b42a7987219541758a1b0d861ba415a85bf2b7246741538125186a2a343138c311bd63052153c129063a146c14c81cf15f6135c57e415d82ba03f415382c486830e8c0e78b1c8463057411842c582ba30bc118c23115a90a9e010834481fb03f461a41518da214140a84231868a286c04e82fd058a01843cd8c3882bb1b4432a8a1b068204942398c350c3a12fc1f48855110a54d4130871104620d040928c3502ba286a125c3f707a101ce24480728383211493a92e482d70ee40694131823600a2083c5f108ed038e50d80e31869040604e838081fb30e42e28ad481c7006c07e4067854e0c441a7947d1a220c44153834f0ff247ec43c80a501421f4c09887ff0ee61ff493a87fb1042229c071947d2be2041c08284db09a6500c985810102d64bd421a84b900ce070404e8cf883831034204855506ce2f720b5c09d19f22b3c2068409018215542f38367006201ac3a887590f761fa43d381c1230e0c14ad281eb03ea3e320a4cd051a42194408ac3a3087d040608a94391a0a348467d81cf271103f625f82a701c6098403189412322092c0a480fd10a2214c42d83090616208493a8777020201841e983d502d60b1458387d11a0a0f5c67d809b012e206c2cf43d789de35921eac509025203f4185919110b61ddc18480e3054e1c6c0ae80bd1206028404f93cc87a70c24a3a89931a420bf40ae439381d255ec1c943d1874610ea1e7c33910ae2cc424f8cc081a3034484541b98372049a1e6c50309690f26251858a810302041ad43c7a7a6049a172c2e51e410eae1d5913a85af13b416b439d873a402216cc20505b10f162129094834f07540d3400182f200021e1c54500510efe34c86fe876b13bc99942358d3a08d21d9c8e903d507f601e81fc875b0eb422e4395875a0e521c8c3ad07210e9e1d685bc81d30f9c07443a587be03a21c9c3e101d10e2e1c580e8871b110c0744389889603a21c2c3cf01d10e0e1e880e886fb0e0c074436d87a603a21b4c3c701d10d5e1e280e886ab0f0c07443538b6603a21a5c5ab01d10d1e1c480e886770e34074432b87ae03a2194c3d501d10c661ed80e8862f0f34074430f87b203a217fc4c901d10b861d380e885bf0e9407442c7805e186a039c13500e50b1617e802883ef07dc3dd4225844a3bca15bc33b0dba061458b42ad893a58ca14fc45501d10a6622780e885170a2c073417f82fe0d82147cb372b2a4f3c28c86d922510a3626683a8850b0b9c1d793bc84cb3ec47fe9043027e3c6a12ec61f211900de1f180e9006e3aca12bc7d105cd094e20c9672847b0d2413382c6844b45b41dc915c83fb106c91941e99df60ee48b241e3894204820eec4312151073e22480e8801f073400741bb8c1e2ac42e28b9683634fec9778bce82d707f411e4019acbe095a007c541056e003c00f85d102d65444110846d0ba600640d385350a7a152427585070a021414a5e83bf05521352007c16b0132150429a853d003e15240d380190ba2174c15b852d0362) (ReplayFast.packedGroup 6 0xe141c181d7007e007c2b4841b295e00fc00f85e3001e019420d819106e6071c28385050a06064a0e3c39708ce15a407f870b071250147ff41bd8036116a032c521007e106c0de8065036f06dc00f4065837a019401f841b01fe0e141c1801b0422082c22d865105ce07167cc8ead20da3c3c7f6802b0086163a0dec0130836006c22d8309007a06ee094801b03421822032c06506120b4400b965f104a23ec01f841b01fe0c5c11882f109ce1bec0dd801f0456089caff803d05c603341ff41bb86120bc4274965f11f6106c0c880ff06aa027c00d845b088202cc058822104a206e65a583130a15019618482d1002e597c01f841b01fe0bc437d81b7003e006c108845b03a201ec19d8064836f15a41314191825200fc07f83850706064474b82b70d0e106c12b845a834302cc20d845a832304d40c88209040e04a48d1800d0441064601f80ff062e0d540b98383070a385c0c8828b033f38546da81851b1902460488360832b468c81941938c1e06ec277851110a220841da8407173a2fbc5d040ff803603fc04e845e820300f40804167807a02741c840ff883603c601e80b78722131c054c381010715b423d4075813e569201fc01b007e0d8c01f80f100c607d40fd809d069a42bca4b803f03ea07bc0fd809d217240dc78c8083215e5414a65845b0f7e3ae4211876b008602a40858128807f01ec0fa809d27ba15c401f838105fe48a409980b7299601d41b480ff0a36054417540b78a0203c40fa81fb013a4f742b8803f07020bfc12a813302ce115c05b80e90746278a0b3c2550ae200fc04e93dd070207ec0fa806301e2073c28c8501069a278ca02929681e307d42b8803f013a0e049ee8133070a0d5c0a98167095a0bac5cd91e7002a03c20b3c1f5029d011e2838046810f021c820415589ba41ea05bc00b01d2115c24383a30791021e0de82ed002e0b5416890c0810b021c75781f50036021c757808503d63a92042c063016e3b240b38ecb1d8a195c76380851d9a3afc3818e8b010e3abc6c88d93268a3b0c1c3879f0f4a055490b87eb080a100c937830501760b7416d8773107d059e7578195016e3b240428ecd1d7e1c0c0438eaf040a08447528e7705a20aac90240b7810e07e47574087800a3aba042ceaf1d7e067c76480851d4a021c18d81e11d1606841028ec701fa3b2a043c08503263a92042c19f1d923afc0db8e8b010a1eec9038086810b067c7648ebf03be02dc3d29205010902de0cf8ec9036e3a2c75f808790b239fa042ce771d7e3abc04282d102cd02163f5819f1d923afc0ef8d911b2607140428087060a1c0438280b7107d06de0cf8ec91d7e077c0fa8eae833f3abc2b386310ace3abc0cf8ea503da006c0be419f9d163abc75f81db03f106561078ec0832707ac7574167841a3b020acc461002d055675f81db0f521d7c0fc8ec90e06180a0a7c363215d04c600b810f9ba6037e08780de825b0c9417c8a2c82230894093410f88560b44167903c81ff2f4c078c46320f903b688290ff0cae441a055c0ab002d034618e84c70729032e26e80e728ea0aa487140af866a005a055c33711f5024e0e4801680bb086c00f40058636001402b801b05d601741dd819f0261017602e800500ae0d8c28c80ae80bb015c002831b0cfa0bac1dd805d035a04c202ec0570cfa0d8c30b841f2a86226400282eb077603fc18d8131023606a414791291ebe380488b4057800a015c02e80930ec2107420b93cb0325017618d80ab033e06840ce805c81571d8420e851280af001402b8093800a0c6c0cf81a1033a00ec43d805d805248f42b582430221015e3b0802d8036513a005c2df01d1001600282050116006c00582eb17a612ecb21400b801600a418d80050356024c00d8063022200b428d9611063900b618d80050356002c014805d03fe006c0aa839b005a07841bd400583fe0c6c02e800b036e006c09881d5240208140458201012602ac16c80630756080c0028bf723ee0342002c31b040a022c00d81ff00ba024c00580ab036e04c40ea92010b26018c002839b0be608dc98a8c77145a10b402b40ab836e04c40ea92010a320bac25d964308c603c2005c1bd040a006c031831b035a032c03080930766015c060876f0f8203b43bb888b0eda3bbc01a948b05b2080c9588201024a06a4280805d03fe036400580ab0826043c09682fd160a0a22096c32f192e10dc613411186e2324a087c1670a620a5a055d2b10a36484c055400b883a47dc00540eda93e04f2065c2050406024c1d992b10402049418d81a9035a017400d806303fe146406582ea81b331dc17e839881a30a2431383988197022c25d96430e6a0acc055c0d101e2294c172823d0739024e0458201040604dc049803500c9024e04582010406006c10280ab0c2e179401e81290a0e04840f1844d093612ac25e82e70196024c220845b046e45c2065c0d308be0892049c31b0356006c0558617005201741008203040a1f2404984bd087e0b9c002836f03c211f41a48fb88157022c1008203026e026c032c59f025101760458201040604dc01d859f025207fc100831b033a022c01d814f0406067c0d0805d09d2138c0cd82970bca02ac1cd85190532118c03240ab89d208e202ec08b007604dc2cf85e500521adc02e8413082a049c06c826d03720f1c036834906d6)))) (q (q (ReplayFast.packedGroup 6 0x17c1e089d880bf003404f82010612002c00d8063000e00fc1e0805f0ff21f8c55e833f01ce1374132405f86120d3c15a8ab880bb2acc4fd8b9d2c9a56e400b83391741011e0f5800c80170034ab3800d03f207fc103801b00c6027c0038047002e016c2b1858705a6001c006801b00c6081c0ff81f9008e005c02d8209007a027c00585b680b74c6452982d120ca418c32b9066801716340b6800b0936034409084730195011e04e800d000e000c0238207026a00f402d923305fe002c02f405b801a07e400d809f0ac60cd41758086808f003410382090036018c04f800700de01b404e8147066a13a421e8a0713f227ec96b8a04801b001c006845700b600fc00781f303620062006c00d02e60332006c00d008e089c003805d03e6115a02ec03f001e001c02d80471bae0404066834b06a6017417590ae819b0274003805b23e604041b688350123006c46b408d803651b2040c01b26f901962638128808f0034003805b007e003c023850706860cdc0328467013a040408f8229022a02042ee8ffe808f011c032c00700b600f404e9232808f0274003805b020252bc233803f001e04a4023939300ca02740e48219022a3ffc39083be8103011ca5786991ffd0036003805b007a003401f800f042606c4032c01f0033006c308400b8b0e002a006c00700b60274919846702020bfc01f807b001a04d400794af00ca05840b28163088e017414e8019123e1a5c25583a900e5019604e800700b652bc919810105fe003409a803f001e0194223805d053a1a6417786e102fe0ea2032c5871b72002a006c135000e016c01f800f00ca0204006809d088e161c0b2803d020201e491982ff0015019601f807b0a0e001c02d800f043e084c00f81b10522040408a80651ffd020609a807b013a00f4a57859f0d360252032c09d0a0e04d427394af007a0404aa7869901d60bfc180844680bf11fc0a3405d891224da02dc5690ac6115a003c0650a32001a00ac20f00b9001e07f8065070a0d541c18317007e001c00a82b702e61404145832c802b001c07a80ff00ca0a7c03181cf053214041c2835507060c5c01f812500b6003c1f6834d003e3ffc0e4821b042e162400b81b52bae00545a5808d01ce055202dc0ff062e0194092800701ea0a7c03181cf053214041c28355013e017c10381ff041602041e782ed00b6071c25782950371020609e8017010259140488b4b09ba023424c4081802e0204084848f0332514c17c8b9e81235914073405f81ea027c07f8065053e0e1402f808780c60b2c26880ec80bf027c07f8065024a073c30e820f040a017c4738d6f1211017e07f8355062e01942808299039e001c4f1829f0b12575c09280151696017c19a86f501ce137400b825904e20234043405f8b12575c8ef853700be2ec4048801680bf03341768130800f001c07f806508da128407a829f00c60e141aa8383007e049407b83ed069a007c110821d042e017a07bc4e708ce127c25080f501fe019414f8063070a0d541c18317013e054401e807b03fa07ac29980f7041a08441fe82f11826123a0a8c4e7093e562410381ff04160ff4178848e800f03d427380ff00ca0a7c0318385070600fc0cf8151040e07fc10583fd05e2001c0ae813c82a303fc01f8383070a0ada07ac0ff00ca0a6414f8501062e15e202dc05b052603d209bc553058d043e17c82488123097c087407f9fbe3f8c2ff8fe480e7168c094406580ca07cc0c980ff070a0194039821d08ea01a2039c03f0326106c03281cd01fe0e141aa8383062e01fc0da821704260244039856900d204dc39a8c1309d20f340de413780ca04dc0e580ff070600fc0c9838500fe52940e681b5012201cc19d802508da15a410b80690a0a106c38e836307123ffa039c13700e5024603280ff07060e1401f819300fe06d410b8151003607f42b482e700d101fe20d81bd0326054407f819100ca072401e8253002e0e141c480630342024403f41a181fe140c0a8841b00ca072401e9233039604dc1c18217085e194407b935309d5064e0f5806482a301940f580ff07060e1401f81a1036a0df400d845b00c60c5c0c88065039607241c58193002e04dc1aa81f3036e086405980b12132123c0468151169506de07f8385007e0c5c1c1819100ca072c0e4838b06fa064c0f98069026e006c0d0846706aa08b409483af0b45068607f837d0036116c01f8383070a064403281c90716064c09b8215042618240944193840a085c0da801b002e116c3288091099501960c9803f0836006c03280ff03420d1c0e2820f036d071622d80130c92193c328844705ce445406f869b295d068601f841b0326068403280ff070a0e0c0dd801b0416083c22d865103a20b9c80c81c522a63cb477186ad1f99074601f81f903770e5c00f41a1a92e271c333801e8327006c0c981a10251064e00980ff06aa106c0c9801b08b60ab4ab7809f070a0c5c0dd81d103fa0e2c0fc806302524cdc2d1828501ce137407641d1837603fc1aa803f0836064c00d845b08820fac0318191013e0e141c183730a9615a42b6834703a209ec09e91830e0607647f18f3f204a0b0c8bf41d197522e6436f8272837703fc0c9801b00c601941c28207037615a41b181c7a29e455432b9152837703fc20d81930036116c10381fd071606ea0c9c03f01fe) (q (ReplayFast.packedGroup 6 0x1e4c23b409788ee005c04b4095812a11da040c0170101021e23b8017010d00b600b802c82bb005ca414155a6aa11da0a8c9db08ed053e23b801729c50536a438476828f22e423b41438bde11da09fc5e708ed006600b8018827b005c6364133802e0e82091c017164d045600b8a7e821b005c510406980d211da07bc65b08ed03c62ce847681db005c4fc40e7802e279206fc01718c9036632f847681a3198423b40cf802e31a205ec01715b502c600b84771bd6048204ec01718d5018e00b847701ce088a02ac2ff08f100d638c892f0d862a82012c0f1002f005c04e401b8422003200bc00508ee006c8578063002e006c01280710076077404580bd08ae08747aa90a70b3a3c4c10b8ff329be1eb44048e131c22100425d887b24c242b491d90a0802f006c012801729de01c200bc01b004a0774012801b017a00dc01a84570c3a422c045821d01da092c00b80d9215235bc2f98ae6804b006c05e841f006e0094028804d01a202c48538fa321423c4c48a8ff30066048ca6f4025803602f420f8037006a034404580df004a522c20f80bd0036033c02a83a4819f107c05e801b058a11b406884a30986033a068c01b1ef6006c05e841f006e00d407b83dd1c2249da065d0bd212a1c0c85c4085856201ac04240bd813a034418d81ad017a032a068c09d0196006c054908a819711dc00d809d000a384c708810d1ef6077409985650196034408a410d813a04f42af810c827b027400d800506b201c209dc2050019016e18e83a48037006c04e40558caa016a00bc055002d04d632a845e8263195422c41218caa116a08fc2f3002d047632a8580823719540c341158b32005a086c65502f9040e32a81d281ff0b341c740f78caa243a07ac8d1002d03ce178801681db0b3448840e78caa185a06fc65506ed034632a88f2819b195449f40cb8caa239205bc65527e502c632a81f0813719549e240978caa576204ac6550a75021e32a932e80f3051c00b4077a672005a037d2c9002d01a632a865280c71954175405f866e005a027c333002d00be16682a880534bfc8994027a76a0bda00dc01b083a00142ad809b0836046c17a887b06620a0cac0832708ee08fc640401b8136001420e8029009e20cc00d8501004e0a642228525291606340d1805f01e600bc19c86f92866259c03b402f80c604942808515005d017e0268005093e017c2c4951105d208b2017d48b01e600bc12284531c32086c2f994271c15006e00d805f07ea006c002806900ee00747114069800a0074710405f893e017a00dc005083a1be4034801b00f101a637c84e309ce00a402788330136025c002841d07da093c174806f057e0e3403182e700d2427c85c821d042e16242f980550542509a037c005083a025c04d8029009e1a9417486f9049e20cc0c681a3052e006c03182e7075a01a4219909f217201542f99426809f00a404d8005083a104c1de8e1b0a3a01dc9c58ac90df2021c0a686f9000a069c01384450a4a522c028804d009e08b4329810312a62f4ca7f4029883a106c002802900de05a470d851d1f4201dc37c8087012a14640b74095836605c40a14087800a0afc14c814280df026c04b8005083a0fb4209806f0a0e015419b818b012a0d64236819b010d01be04d8005083a104c20d8359010e07543a5852b00de04a401384450a32194c034406f8df201bc24a849d1c1a17640b58e14810f107420d8005078609741dd8323010e0ee414c8078815b006c17540a9859a046a043c2bf07720a0c340825c80f30b9c141406f8a0a1be4275405f894a01da02dc31d029d015619b93cd0b3d011e16693ab058100be394948a801b0274005803d016e002c280800d008e00f400d809f000e0c740178125257a016c074839308ce53842b180550b0616da02dc2e129c100be0068047041a001c1d18439040613a4178800b063a0fec27280b1007a027c03c80e90ac6002c02380b3015a1404006820d007a006c04f853b0b6e122c146858280170034023820d0036027c000802f001614ec086400b800e00340238203041a002c19a80170036018c0fc805a805f002c00680470406083400d8063000e15a42b1805b015d002e00d82e7000300340238203041a002c00d809f000e00fc72f8e631fb644ac81091732296037c83491890f76481c3a9800104de45b487d828122ea06bc0178f7280bb3f6c810817922d901267ed90211e7204fc83440478092002c006801b013e0174023822f02520d0c2838563000e04742db82e71cbe160a02ec00d03f2001c00d806300920d8c0254049807a001c024843f022a0fc424b80a907210126092800b001a01240f5822e8093003404f830900ba01241b283c106b5012602e800d0402002c00d8063013e001c01f805f1fb23c0c7c08f910afe012493787bb0ea6057c130806f1faa166c16480a7073d01be1d38329000605ec037405d801a0804005809f000e00fc02e805f1fb23c0c7c08f910afe012493787bb0ea6057c13082a500df039c7d8405f8a02002c01e800d0036027c003805f0ac60e9c1ab80d10652000c0bb818100dd017e01f8007001a027c00582010a02006c031813b00be16740c18179063a0da4037cddd1ffa0a1c073405f8016001c006809f22d64074799817520c615fc024926f0f761d4c1ae815e80bb003404f830900ba) (ReplayFast.packedGroup 6 0x47ec93a93d10082448c0c180110066042c1c387a50f021f7415e80e1257e04a4082805b06ea036c94a4041835a047201bc019002200a410683050fd21f949039217004e0e1c89f831527a2032a013c8a503d621747c8402382f601c200cc0110052018c00c8023021e024c0fa8055004e00dc028838725260102013c011020e009c8ad851922c90156014801100c6041c1b9800d08161874410888102a901460088027020e3f8c28c8fd6808300a400880630032043ca9581bf0112055201bc011004e041c838851920c9008e0088027020e56c200cc029005a018c3c2800f0032152c02c809b00a2008c8508fa3214e00dc856809900664a2402087a72916203c039837e80a300a40318054804700a40138063004607e4ad240238052008c031800705f2024c3c2802d010202340718086804700a40318007012e009c30e814f0b9e159caa5806900a2023c01180110052055443f80771af251e45994023802200a40aa8889103a008c43f8eef004e142403b816f271e05d2047c651026101a600880290c3a009c03181cf02aa01a4057888117aa0542028c0110c3a041c1ba8155110220842054041808201442c78ff2811b009c85d85192155021e014802700c6021c28c90a1070e3e8a043c02900c642941c38faa81034e9c0134077824a009e013801080bf03d405984e900ee017c0ca80aa80eb0044277814880df164c08c8126805300a4197404f81d2001c06940298022021c0134011813a01bc02780110266018c00980bd01be13c4014406f809e037c2e280ce809f033c0868133024a0ad405e808f2b7204f2008c13305f2013c037812501ce048c15a80112b2901be09982f90a41013e0378133009e04540af80ec80df042c09982f900c6013c03a817e809f21f40994027804e321c08384750022013c882808100de018c01392832212220c87d80070119013e0138c8700de0ad423a8011004e43f4058912b23ee0be402740b1816205ca027c173009e43f2037c0ef004f01bc0628bdf10a22f54013406f816a4f4417b806317be213c77780c500de55a4065c0af192901be03780c5016a018c05780cb19a501be06280b508ea01bc06640cb97be214441084f7020e032a066cbdf10a2208427b8107192a032ea1287e0818b171405ac129019613dc05a933110aa2214428801108ea03140098028819704a427b80b5266221445ea81070dde054468687070d46141c998885308ea0fe4192817105fe497405b800722e10316083817b02c2577c36c9104816b2b9427b801305ee018c0b5802980be0522013c0270299004600884750052004415180ad17a60494045808f004202f2047c0632b8e02ba045c50917120432014c011010e11d2008c01102f600a400281b2805305ec165819d0506022c01d818c802300f4008808f016a0314016802923023f8c13c8007011a45941c387a7101e3ddc8b284710ab203c40f481a916ad031601e80cb007a004405a80cd01a20a8c85a90bd214a3eac01983870f3e1e943d38781101e07cc0cb90371eb2192c7fb855901ba036c0bc93e5018a55ca068c011019a02d401e90b5217a429475c91b31f5606140c78f58819b001c85740b5807a07d43c280ca811f00f416585e30a1e027c065408da4ba552c09a82fe802300f400885e301190046008803d011b032c03ec1ab0595004603e859300220be4099808701de2f7c42a888501a1021e284812502f9004604d85d10baa157c040809700260564079827d04b600440a9817b005a003a02dc3a3039e016a039c6a91ea901562b4814f001900f601e856100aa06ac3db83ca80ab040c01e8561010e1ae43db89730a3e0d7ca0283cb011a069417f801f128e022c02a850117a6133425783a302d9015635c803d0ac21edc04682ff079606944a38087003e022c1af8973020603341ab8072807b00f423a808700aa225402b811a80ab1ae401e84750596015485781a9022215b490c9405011d015609a800700a9023e85781eb21a2047a01ec50100261ae45e989fd08ce131c23c89470d361a5c34c80252316063401e84cd0296079a02cc567003100f6003803d031900ae7d58059003e07340498f192172155c84a8eb90056010c0478ff70466461c3cf922b0312056c0ab90bb0aea086c84f82cf061641dc29480cb2481023e02c81cd012642e42ab808b07da42542c38213213e0b3c83b852901960c1c04c830d06920c2c2cf908504fe2bca02cd09502f6078485c404d9f56073c02c808f024a02d410a821d009a3fdc85d8eb9046653d43d687a1030242d41c290a502c605040bd95b0830306040bd8dec80b3028400f85e300b20344044c2a71111016618e81cf03363cdc00380891c42388c2c980d30952049402c419b8112013409280b483331f4400e419386860522025c04b08ed043e0878476802f005c8f94191838211da09ac017026a11da098c477002e04c20c6c0170bc9048623b80170241062e1eb8476823b047423b411b823611da05cc0170171061e00b823683030a6c23b417f802e1232081c477002e040a0bec01709f905ee00b823a82eb005c13b4173802e30120b8c42708ed05be2418476819b033423b416d802e3ffa05bc477002e02da0b5cdf908ed05a64828476822f045c23b4165802e52ba04dc017013611da0b1c9bd08ed0586b0c847682bf))) (q (ReplayFast.packedGroup 6 0x4286885110420044427882b00fa04a4038819300ad00060008125000a003c00b4005802a001c005802d00ce0014057808f0ffa011c01d400f800e00040058005015e027c02395a48017001c00e80070002004c0158015010600840134007802a0004009800b000e0154043802100c5001e00a800b0002001c0308081014e0904010808c801700042848009000e01840028013015e1e8c02d4007800a002c04f800f002a005c000800500de00a4035803d0006001c28c80c10ee249d404780fb1dd201fc77e401780021424018800900a100560458000801f0494000400b8002049400a80050016003c000831d0036013c04d801f0126026400b8013017201ec08185010032570c017821904261c8406b401b803602b400b401b85c2005c0058013000a003c08180010a0202bc09280150032570c390815d0441005e005800500020c7428d80071d7242947d5804d0aba3c6402192e9002e0b1cada803d2109005e0198145035d00560108000801700540008017001642140108462802f002c00080ad2b4a0054ace80692b860cfc2314015800200845e9400b800a07d2000c4750002017c002801b002604840fa8017068e002c00a8079007a059200bc1210092005c105804a8093048402482050015012600b804b00ba0844024400180be00142b4814f0001017e002801b03f2004c0908005003607d47ed915d006644ac7308e5d22e201d402f81eb20d20e1c3cf87a52456485c3f5806517860b7416d88130eda21fc0428061040e02ec8d39020810b3bcc0938593040e03648108177208d006e0098121003500160098085000a05ec0c395b0810b05ec0c38121000a42a2014c0850051006600c80ff0051023e0c880288023062c008402180520084008408d80320b5a044c4810021021e9858028810705a40144081822e00a203fc0190d650026004801080fb051c0084079a3ee00a203bc375002101d6201801080e713bc008407180322382037c2b1005101a61a4802880cf0ad4014406580320c12031c0191989017e202801080b700646b64059803235da02bc0191549015600c8d7080a300645d64045803228b2020c019153100fe00c8c7680770d44014403580322cd2018c019157500b600c8b4280570064597402780322bca00ec0191689004e00681cf0252003400981cf1bd611d45e984632109004e013800d039e11d402b8011003200340e78013067a3222009c01d07460184027849b001a004c0e78d850022006401482a306120d3c400925b17be2a64035809f1751004e0148011001a073c23a802d003a00c424984b1062e0c3c009805703ea00ac01b832d17be01d4683884f10a2216c18480a100863bbc8e88803069e00ec0a180351eea0b1c7ef40358022006400681cf003a11d401d814306120e8c28180fd007e01fc7a3811301f213ac01a872b154900fe014801900220b1c2088f6f056a26a4357946a807745ec7f181371eed00c600681cf08ea015c00e83a3009e0184015c011001a073c19e8036803b009c00e803100ae0034195807d07461f446f5809900f6027c048809509ba031c71985a2803b00440818027001a0cac18c81cf0746140c05987d1003a3884443809b005642e401d848500f6017c0f780eb0b3e168c1e28585046900de00c8c888063009c00681cf0331009e00681cf0251003600c800d15ce1f44092801d225642bc013800500bd009e0148019015204b4644809f00ce2d7a011c01915cd006e23a90ae801b008c006801b000a07d200dc0110032422c70790a91eaa121401f90a106ce100c202803103de40bc1908011005204bc24284ff02120b7400d881f014a028c3ca950510c21eec072875080471e14006401b805213fc0848b7505ba2852006c023000a07e4014803700460014013800d0036082c00a804109d201e41869015228e415c7958fc923523d9a020c3d1087604040b38497010500de01180050276009a011c0190052009c085908b1f46008c01b90a91eaa21643d287eb060a0c3484b8015001900de01181f30a0606ec03280b6804f0064014801109fe009c84590a11f46008c1b3855d025600cc01b8041205e3d541c3879f0f4a1e9c90b87810fd6203c182830d02120b7498b80a3123a070c07283ef10c21e543cc95750ee60dfc2fb80dc8083008c0f94037803200a401390a11f4600cc09583670046422c85483ed01323d5442c879f0f4a1fac182830d0212425c98b8015123a030c1814027800a00dc0fc8011000a009c88b8fbf1e4200e4051813f03d641340fb81c2804f00140138fcf1e5e456c0518011027e07ac7b5936f20bd009e002804100320c143f487e5240e485c1c38026808300a41868109262e01040148fd7006604ac1b38005070e1e7c48e80e510c21e644428773242e03040f58061008a01bc93780f6808300a418680410402004401484050806028c084830d000a13fc022950505ba1eec903877f070e370c7a284df0fee00c43ce80d501ca2182022c029000a0264186804106ce3e447a8812b00660e1c3cf891d0186032481c8139002a48fa020c0051e563f248a380a3070e1e7c90b81eb2a0a415a01bc02901421f34014820d006e445c7df910d0622010476a8209201205dc0229527028101060148011041a44341888fbf222e0284030824d017e47dc86b876d0ee2) (q (ReplayFast.packedGroup 2 0x8a000c00302f6061c01c80010bee1db43b891fb24ea014c03488d30111000e022800500020094000806d000a0024005809f0a4a000c28c8ee900ee001a005c009000a0004003807727490026aa18004800f001c0028509006a002402c4007824a0016002800106f200da002c041000204d4006803f00e6) (ReplayFast.packedGroup 0 0x1140008005024a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36050 : (runProg 6 (evenMask 217) (s36050,get4 s36050 0) p36050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [18, 53] [40] 0 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6387 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h40 h64 h70 h76 h78 h80 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36050 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,Z7527,(R u1 Z3 1)⟩,⟨(R u87 Z1176 87),(R Z4948 u76 76),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1943,(R Z5496 u124 124),Z1943,Z1943⟩,⟨Z2757,(R Z6446 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3827,(R Z7648 u24 24),(R (R Z193 u72 72) u76 76)⟩,⟨Z1389,(R (R Z5034 u76 76) u126 126),Z1389,Z1389⟩,⟨(R u43 Z2213 43),(R (R (R Z5641 u26 26) u90 90) u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2883,(R (R Z6755 u74 74) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R Z590 u16 16),Z4268,Z7763,(R Z590 u16 16)⟩,⟨(R Z1541 u26 26),Z5263,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5734,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3167,(R Z7073 u94 94),Z3167,Z3167⟩⟩,⟨⟨Z1003,Z4528,(R Z7851 u64 64),Z1003⟩,⟨Z1756,Z5378,Z1756,Z1756⟩,⟨(R u113 Z2602 113),(R Z5867 u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3417,(R Z7405 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R (R Z7556 u40 40) u64 64),(R u65 Z30 65)⟩,⟨(R u87 Z1193 87),(R (R (R Z4983 u26 26) u76 76) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1990 u110 110),(R (R Z5593 u26 26) u90 90),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2790,(R (R Z6490 u24 24) u64 64),Z2790,Z2790⟩⟩,⟨⟨Z300,Z3861,(R (R Z7667 u24 24) u40 40),Z300⟩,⟨Z1412,(R (R (R Z5054 u76 76) u124 124) u126 126),Z1412,Z1412⟩,⟨(R u107 Z2234 107),Z5658,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2942,(R Z6805 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z776 u77 77),Z4365,(R (R Z7781 u64 64) u94 94),(R Z776 u77 77)⟩,⟨(R Z1594 u23 23),Z5284,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u49 Z2492 49),(R Z5752 u126 126),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3241,(R (R Z7139 u40 40) u94 94),Z3241,Z3241⟩⟩,⟨⟨Z1028,(R Z4582 u126 126),Z1028,Z1028⟩,⟨Z1807,Z5402,Z1807,Z1807⟩,⟨Z2650,Z6118,Z2650,Z2650⟩,⟨Z3489,(R Z7427 u24 24),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3722,Z7589,Z88⟩,⟨Z1242,(R (R Z4999 u76 76) u124 124),Z1242,Z1242⟩,⟨Z2048,(R (R Z5609 u26 26) u90 90),Z2048,Z2048⟩,⟨(R u87 Z2822 87),(R (R Z6597 u64 64) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R (R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24) u40 40),Z3885,Z7689,(R (R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24) u40 40)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5210,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u43 Z2250 43),Z5689,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3002 43),Z6840,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z906,(R (R Z4440 u26 26) u90 90),Z7799,Z906⟩,⟨Z1617,Z5309,Z1617,Z1617⟩,⟨(R u113 Z2517 113),(R (R Z5786 u124 124) u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7172 u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R Z1064 u23 23),Z4680,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1863 u40 40),(R (R Z5438 u26 26) u90 90),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2681,Z6318,Z2681,Z2681⟩,⟨Z3528,(R Z7456 u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3769,Z7614,Z141⟩,⟨Z1360,(R Z5016 u76 76),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5625 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z6671 u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4114 u76 76) u126 126),(R (R Z7740 u64 64) u94 94),(R u43 Z519 43)⟩,⟨Z1480,(R (R Z5242 u26 26) u90 90),Z1480,Z1480⟩,⟨(R u109 Z2319 109),(R Z5715 u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3076,(R Z6857 u40 40),Z3076,Z3076⟩⟩,⟨⟨(R u87 Z967 87),(R (R (R Z4464 u26 26) u90 90) u126 126),(R Z7826 u64 64),(R u87 Z967 87)⟩,⟨(R u80 Z1670 80),(R (R Z5351 u26 26) u90 90),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2550 113),(R (R Z5835 u124 124) u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3333,(R (R Z7260 u74 74) u94 94),Z3333,Z3333⟩⟩,⟨⟨Z1113,(R Z4927 u76 76),Z1113,Z1113⟩,⟨Z1885,Z5460,Z1885,Z1885⟩,⟨Z2731,Z6385,Z2731,Z2731⟩,⟨Z3591,Z7483,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R (R Z7533 u40 40) u94 94),(R u1 Z16 1)⟩,⟨(R u87 Z1180 87),(R (R (R Z4953 u26 26) u76 76) u90 90),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R (R Z1965 u6 6) u40 40),(R Z5501 u126 126),(R (R Z1965 u6 6) u40 40),(R (R Z1965 u6 6) u40 40)⟩,⟨Z2770,(R (R Z6460 u24 24) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3831,(R (R Z7653 u24 24) u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1393,(R (R Z5039 u76 76) u124 124),Z1393,Z1393⟩,⟨(R u43 Z2218 43),(R (R (R Z5645 u26 26) u90 90) u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2888,(R Z6781 u24 24),Z2888,Z2888⟩⟩,⟨⟨(R u45 Z634 45),Z4286,(R Z7768 u64 64),(R u45 Z634 45)⟩,⟨Z1572,Z5267,Z1572,Z1572⟩,⟨Z2435,Z5739,Z2435,Z2435⟩,⟨(R Z3180 u64 64),Z7091,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1016,(R Z4544 u124 124),Z1016,Z1016⟩,⟨Z1771,Z5384,Z1771,Z1771⟩,⟨(R u113 Z2612 113),(R (R Z5872 u124 124) u126 126),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3433,(R Z7411 u24 24),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3679,(R (R Z7569 u24 24) u94 94),(R u1 Z37 1)⟩,⟨(R u87 Z1197 87),(R (R (R Z4987 u26 26) u76 76) u90 90),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2020 u40 40),(R (R Z5597 u26 26) u90 90),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2801,Z6537,Z2801,Z2801⟩⟩,⟨⟨(R Z326 u23 23),Z3866,(R (R Z7674 u24 24) u40 40),(R Z326 u23 23)⟩,⟨Z1420,Z5196,Z1420,Z1420⟩,⟨(R u107 Z2238 107),Z5662,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2957,(R Z6812 u40 40),Z2957,Z2957⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4422 u26 26) u90 90),(R (R Z7785 u40 40) u94 94),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u87 Z1603 87),(R Z5290 u126 126),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2505 49),Z5761,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3248,(R (R Z7144 u64 64) u94 94),Z3248,Z3248⟩⟩,⟨⟨Z1032,Z4600,Z1032,Z1032⟩,⟨(R u107 Z1827 107),(R Z5410 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2661,(R Z6182 u74 74),Z2661,Z2661⟩,⟨Z3496,(R Z7432 u24 24),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R Z7597 u94 94),(R u1 Z100 1)⟩,⟨(R Z1275 u26 26),(R Z5003 u76 76),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2080,(R (R Z5613 u26 26) u90 90),Z2080,Z2080⟩,⟨(R u87 Z2829 87),Z6610,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4064 u76 76),(R Z7701 u94 94),(R u1 Z414 1)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5216,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u107 Z2270 107),(R Z5696 u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3018 43),Z6844,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z922,(R (R Z4446 u26 26) u90 90),(R Z7805 u40 40),Z922⟩,⟨Z1626,Z5317,Z1626,Z1626⟩,⟨(R u113 Z2521 113),(R Z5799 u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,(R (R Z7206 u74 74) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u87 Z1070 87),Z4696,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1869,(R (R Z5442 u26 26) u90 90),Z1869,Z1869⟩,⟨(R u49 Z2693 49),Z6332,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3553,(R Z7462 u40 40),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3794,(R (R Z7622 u40 40) u64 64),(R u8 Z154 8)⟩,⟨Z1366,(R Z5021 u76 76),Z1366,Z1366⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5629 u26 26) u90 90) u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2870,Z6682,Z2870,Z2870⟩⟩,⟨⟨(R u43 Z531 43),Z4193,Z7745,(R u43 Z531 43)⟩,⟨Z1507,(R (R Z5246 u26 26) u90 90),Z1507,Z1507⟩,⟨(R u109 Z2325 109),Z5720,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3108 45),(R Z6868 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z971,(R (R Z4468 u26 26) u90 90),(R Z7833 u40 40),Z971⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5361 u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2554 113),(R Z5845 u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3357,(R (R Z7271 u64 64) u74 74),Z3357,Z3357⟩⟩,⟨⟨Z1122,(R (R Z4934 u76 76) u124 124),Z1122,Z1122⟩,⟨Z1889,Z5475,Z1889,Z1889⟩,⟨Z2742,(R Z6402 u24 24),Z2742,Z2742⟩,⟨Z3601,(R Z7492 u94 94),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z7537 u94 94),(R u65 Z21 65)⟩,⟨(R u87 Z1184 87),(R Z4960 u76 76),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R (R Z1969 u6 6) u40 40),(R (R Z5506 u124 124) u126 126),(R (R Z1969 u6 6) u40 40),(R (R Z1969 u6 6) u40 40)⟩,⟨(R Z2781 u126 126),(R (R Z6470 u24 24) u40 40),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R (R Z7657 u24 24) u94 94),(R u65 Z233 65)⟩,⟨Z1399,(R Z5043 u76 76),Z1399,Z1399⟩,⟨(R u43 Z2225 43),(R (R Z5649 u26 26) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2898 49),Z6788,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z741,(R (R Z4317 u26 26) u90 90),(R Z7772 u94 94),Z741⟩,⟨Z1578,Z5271,Z1578,Z1578⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5744 u124 124),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3211,(R (R Z7109 u24 24) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z1020,(R Z4548 u126 126),Z1020,Z1020⟩,⟨Z1779,Z5389,Z1779,Z1779⟩,⟨Z2626,Z5989,Z2626,Z2626⟩,⟨Z3439,(R Z7417 u40 40),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R Z7573 u24 24),(R u1 Z44 1)⟩,⟨(R u87 Z1228 87),(R Z4991 u76 76),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2026,(R (R Z5601 u26 26) u90 90),Z2026,Z2026⟩,⟨(R Z2813 u23 23),(R Z6565 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u87 Z345 87),Z3875,(R Z7678 u24 24),(R u87 Z345 87)⟩,⟨Z1430,Z5200,Z1430,Z1430⟩,⟨Z2242,Z5671,Z2242,Z2242⟩,⟨(R Z2971 u26 26),(R (R Z6820 u24 24) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4426 u26 26) u90 90),(R Z7789 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1609 87),Z5297,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2509 113),Z5767,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3261,Z7154,Z3261,Z3261⟩⟩,⟨⟨Z1036,(R Z4616 u126 126),Z1036,Z1036⟩,⟨Z1841,(R Z5417 u126 126),Z1841,Z1841⟩,⟨Z2670,Z6296,Z2670,Z2670⟩,⟨Z3503,(R Z7447 u40 40),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R Z7601 u94 94),(R u65 Z117 65)⟩,⟨Z1292,(R Z5007 u76 76),Z1292,Z1292⟩,⟨Z2087,(R (R Z5617 u26 26) u90 90),Z2087,Z2087⟩,⟨(R u87 Z2833 87),(R Z6626 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z463,(R (R (R Z4072 u26 26) u76 76) u90 90),(R (R Z7722 u40 40) u64 64),Z463⟩,⟨Z1468,Z5221,Z1468,Z1468⟩,⟨(R u45 Z2300 45),(R (R Z5705 u124 124) u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3044 107),(R Z6848 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4450 u26 26) u90 90),Z7812,(R Z933 u90 90)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z5343 u26 26) u90 90),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R Z5815 u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3321,(R (R Z7221 u40 40) u74 74),Z3321,Z3321⟩⟩,⟨⟨Z1077,(R Z4716 u126 126),Z1077,Z1077⟩,⟨Z1876,(R Z5451 u124 124),Z1876,Z1876⟩,⟨(R u113 Z2712 113),(R Z6348 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3560,Z7470,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z161,Z3810,(R Z7629 u64 64),Z161⟩,⟨Z1371,(R Z5025 u76 76),Z1371,Z1371⟩,⟨Z2175,(R (R Z5633 u26 26) u90 90),Z2175,Z2175⟩,⟨Z2875,(R Z6700 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4203 u26 26) u90 90),Z7750,(R u107 Z557 107)⟩,⟨(R (R Z1516 u77 77) u94 94),(R Z5255 u124 124),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u45 Z2332 45),Z5724,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3117 45),(R Z6872 u40 40),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z986,Z4492,(R (R Z7839 u40 40) u64 64),Z986⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5368,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2558 113),(R Z5852 u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3394,(R (R Z7279 u40 40) u74 74),Z3394,Z3394⟩⟩,⟨⟨Z1128,(R Z4940 u76 76),Z1128,Z1128⟩,⟨(R u45 Z1904 45),Z5480,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2748,(R Z6414 u94 94),Z2748,Z2748⟩,⟨Z3609,(R (R Z7503 u24 24) u94 94),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R Z7545 u64 64),(R u65 Z25 65)⟩,⟨(R u87 Z1188 87),(R (R (R Z4979 u26 26) u76 76) u90 90),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1981,(R (R Z5589 u26 26) u90 90),Z1981,Z1981⟩,⟨(R Z2785 u126 126),(R Z6478 u24 24),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3854,(R Z7662 u24 24),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1408,(R (R Z5049 u76 76) u126 126),Z1408,Z1408⟩,⟨(R u107 Z2229 107),Z5653,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2924 113),(R Z6797 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z749 u16 16),Z4349,(R Z7777 u94 94),(R Z749 u16 16)⟩,⟨Z1585,Z5276,Z1585,Z1585⟩,⟨(R u80 Z2481 80),(R Z5748 u126 126),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3236 u64 64),(R (R Z7117 u24 24) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1024,Z4568,Z1024,Z1024⟩,⟨Z1784,(R Z5395 u126 126),Z1784,Z1784⟩,⟨Z2645,(R Z6006 u40 40),Z2645,Z2645⟩,⟨Z3464,(R Z7422 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R Z7582 u40 40),(R u65 Z65 65)⟩,⟨(R u87 Z1234 87),(R Z4995 u76 76),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2043,(R (R (R Z5605 u26 26) u90 90) u124 124),Z2043,Z2043⟩,⟨Z2818,(R Z6584 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),Z3881,(R (R Z7684 u24 24) u64 64),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40)⟩,⟨(R Z1434 u26 26),(R Z5205 u124 124),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2246 43),Z5682,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z6828 u24 24) u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4431 u26 26) u90 90),(R (R Z7793 u64 64) u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1613 87),(R Z5305 u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2513 113),(R Z5780 u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3299,(R (R Z7162 u40 40) u64 64),Z3299,Z3299⟩⟩,⟨⟨Z1040,(R Z4640 u124 124),Z1040,Z1040⟩,⟨Z1853,(R (R Z5434 u26 26) u90 90),Z1853,Z1853⟩,⟨Z2677,Z6312,Z2677,Z2677⟩,⟨Z3519,(R Z7452 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,Z7607,(R u65 Z127 65)⟩,⟨(R Z1302 u90 90),(R Z5011 u76 76),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2098 u72 72),(R (R Z5621 u26 26) u90 90),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6662 u40 40),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4092 u76 76),(R Z7736 u94 94),(R Z483 u26 26)⟩,⟨Z1473,(R (R Z5238 u26 26) u90 90),Z1473,Z1473⟩,⟨(R u45 Z2309 45),Z5709,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3067,(R Z6852 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R Z958 u23 23),(R (R (R Z4458 u26 26) u90 90) u124 124),(R Z7818 u40 40),(R Z958 u23 23)⟩,⟨Z1660,(R (R Z5347 u26 26) u90 90),Z1660,Z1660⟩,⟨(R u49 Z2530 49),(R Z5830 u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3325,(R (R (R Z7237 u24 24) u64 64) u74 74),Z3325,Z3325⟩⟩,⟨⟨Z1095,(R Z4921 u76 76),Z1095,Z1095⟩,⟨Z1881,Z5456,Z1881,Z1881⟩,⟨(R u113 Z2719 113),(R Z6366 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3581,(R Z7476 u40 40),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3818,(R (R Z7643 u24 24) u94 94),(R (R Z188 u72 72) u76 76)⟩,⟨Z1384,(R Z5029 u76 76),Z1384,Z1384⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R Z5637 u26 26) u90 90),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨Z2879,(R Z6739 u94 94),Z2879,Z2879⟩⟩,⟨⟨Z579,Z4236,(R Z7757 u40 40),Z579⟩,⟨Z1523,Z5259,Z1523,Z1523⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5729 u124 124),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3147 109),Z6878,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z993,Z4514,Z7844,Z993⟩,⟨Z1749,Z5372,Z1749,Z1749⟩,⟨(R u49 Z2578 49),(R Z5861 u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3401,(R (R Z7291 u64 64) u74 74),Z3401,Z3401⟩⟩,⟨⟨(R u70 Z1137 70),(R Z4944 u76 76),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 Z1924 109),(R Z5491 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2752,Z6430,Z2752,Z2752⟩,⟨Z3614,(R Z7513 u94 94),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R Z7530 u64 64),(R u1 Z5 1)⟩,⟨(R u87 Z1177 87),(R (R Z4949 u76 76) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1949,(R Z5497 u126 126),Z1949,Z1949⟩,⟨Z2759,(R Z6448 u64 64),Z2759,Z2759⟩⟩,⟨⟨(R u1 Z206 1),Z3828,(R Z7650 u24 24),(R u1 Z206 1)⟩,⟨Z1390,(R Z5035 u76 76),Z1390,Z1390⟩,⟨(R u43 Z2214 43),(R (R Z5642 u26 26) u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2884,(R (R Z6758 u40 40) u74 74),Z2884,Z2884⟩⟩,⟨⟨(R Z591 u16 16),Z4270,Z7764,(R Z591 u16 16)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5264,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5735 u124 124),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3176,(R Z7076 u40 40),Z3176,Z3176⟩⟩,⟨⟨Z1004,Z4532,(R Z7852 u64 64),Z1004⟩,⟨Z1768,(R Z5379 u124 124),Z1768,Z1768⟩,⟨(R u113 Z2603 113),(R Z5868 u126 126),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3418,Z7406,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R Z7560 u64 64),(R u65 Z32 65)⟩,⟨(R u87 Z1194 87),(R (R (R Z4984 u26 26) u76 76) u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1996,(R (R Z5594 u26 26) u90 90),Z1996,Z1996⟩,⟨Z2792,(R (R Z6492 u24 24) u64 64),Z2792,Z2792⟩⟩,⟨⟨(R u8 Z302 8),Z3862,(R Z7669 u24 24),(R u8 Z302 8)⟩,⟨Z1413,(R (R Z5055 u76 76) u124 124),Z1413,Z1413⟩,⟨(R u107 Z2235 107),Z5659,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2946,(R Z6806 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4366,(R (R Z7782 u40 40) u94 94),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1599,Z5285,Z1599,Z1599⟩,⟨(R u49 Z2495 49),Z5753,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3242,(R Z7140 u94 94),Z3242,Z3242⟩⟩,⟨⟨Z1029,(R Z4584 u126 126),Z1029,Z1029⟩,⟨(R u107 Z1815 107),(R Z5406 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2651,(R Z6134 u94 94),Z2651,Z2651⟩,⟨Z3491,(R (R Z7428 u24 24) u40 40),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R Z7591 u40 40),(R u1 Z89 1)⟩,⟨Z1245,(R (R Z5000 u76 76) u126 126),Z1245,Z1245⟩,⟨Z2076,(R (R Z5610 u26 26) u90 90),Z2076,Z2076⟩,⟨(R u87 Z2823 87),(R (R Z6598 u64 64) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z406,Z3886,Z7695,Z406⟩,⟨(R (R Z1461 u90 90) u124 124),Z5211,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2251 43),(R Z5690 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3005 43),Z6841,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4441 u26 26) u90 90),(R Z7802 u64 64),(R Z907 u26 26)⟩,⟨(R u87 Z1618 87),(R (R Z5310 u124 124) u126 126),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2518 113),(R Z5788 u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3314 u126 126),(R (R Z7193 u74 74) u94 94),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R Z1065 u23 23),(R Z4684 u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1864,(R (R Z5439 u26 26) u90 90),Z1864,Z1864⟩,⟨(R u49 Z2682 49),(R Z6325 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3530,(R Z7457 u94 94),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3773,(R Z7618 u40 40),(R u8 Z146 8)⟩,⟨Z1361,(R (R Z5018 u76 76) u124 124),Z1361,Z1361⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5626 u26 26) u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2867,(R (R Z6672 u40 40) u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4116 u76 76) u126 126),(R Z7742 u40 40),(R u43 Z522 43)⟩,⟨Z1489,(R (R Z5243 u26 26) u90 90),Z1489,Z1489⟩,⟨(R u109 Z2320 109),Z5716,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3077 u64 64),(R Z6862 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4465 u26 26) u90 90),Z7827,(R u87 Z968 87)⟩,⟨(R u80 Z1671 80),Z5353,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2551 113),Z5842,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3339,(R (R Z7261 u74 74) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1116 u6 6) u24 24),(R Z4928 u76 76),(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,⟨Z1886,(R Z5461 u124 124),Z1886,Z1886⟩,⟨Z2734,Z6386,Z2734,Z2734⟩,⟨Z3595,(R Z7485 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R Z7534 u94 94),(R u1 Z18 1)⟩,⟨(R u87 Z1181 87),(R Z4954 u76 76),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R (R Z1966 u6 6) u40 40),(R Z5503 u124 124),(R (R Z1966 u6 6) u40 40),(R (R Z1966 u6 6) u40 40)⟩,⟨Z2772,(R Z6462 u24 24),Z2772,Z2772⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3832,(R (R (R Z7654 u24 24) u40 40) u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1394,(R (R Z5040 u76 76) u126 126),Z1394,Z1394⟩,⟨(R u43 Z2222 43),(R (R Z5646 u26 26) u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2889,Z6783,Z2889,Z2889⟩⟩,⟨⟨Z724,Z4300,(R Z7769 u94 94),Z724⟩,⟨Z1573,Z5268,Z1573,Z1573⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5741 u126 126),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3181 u64 64),(R Z7098 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1017,(R Z4545 u126 126),Z1017,Z1017⟩,⟨Z1772,Z5385,Z1772,Z1772⟩,⟨(R u113 Z2613 113),Z5978,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3434,Z7413,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R Z7570 u24 24),(R u1 Z38 1)⟩,⟨(R u87 Z1198 87),(R (R (R (R Z4988 u26 26) u76 76) u90 90) u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2021 u40 40),(R (R Z5598 u26 26) u90 90),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2804,Z6538,Z2804,Z2804⟩⟩,⟨⟨(R u87 Z340 87),Z3868,(R (R Z7675 u24 24) u40 40),(R u87 Z340 87)⟩,⟨Z1421,Z5197,Z1421,Z1421⟩,⟨(R u107 Z2239 107),Z5664,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2958,Z6814,Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4423 u26 26) u90 90),(R (R (R Z7786 u40 40) u64 64) u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1605,Z5291,Z1605,Z1605⟩,⟨(R u113 Z2506 113),Z5763,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3252,(R Z7146 u40 40),Z3252,Z3252⟩⟩,⟨⟨Z1033,Z4604,Z1033,Z1033⟩,⟨(R u107 Z1828 107),Z5414,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2664,(R (R Z6186 u24 24) u74 74),Z2664,Z2664⟩,⟨Z3498,(R (R Z7433 u24 24) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3741,(R Z7598 u94 94),(R u1 Z101 1)⟩,⟨(R Z1276 u26 26),(R Z5004 u76 76),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2081,(R (R (R Z5614 u26 26) u90 90) u124 124),Z2081,Z2081⟩,⟨Z2830,Z6612,Z2830,Z2830⟩⟩,⟨⟨Z429,(R (R (R Z4069 u26 26) u76 76) u90 90),(R (R Z7704 u64 64) u94 94),Z429⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),Z5217,(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2273 107),(R Z5699 u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3037 107),Z6845,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4447 u26 26) u90 90),(R (R Z7807 u40 40) u64 64),(R Z930 u90 90)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5340 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2522,Z5802,Z2522,Z2522⟩,⟨Z3318,(R Z7211 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u87 Z1071 87),(R Z4700 u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1870,Z5448,Z1870,Z1870⟩,⟨(R u49 Z2694 49),Z6334,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3555,Z7464,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3795,Z7623,(R u8 Z158 8)⟩,⟨Z1367,(R Z5022 u76 76),Z1367,Z1367⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5630 u26 26) u90 90) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2871,Z6694,Z2871,Z2871⟩⟩,⟨⟨(R u107 Z551 107),Z4195,Z7746,(R u107 Z551 107)⟩,⟨Z1510,Z5247,Z1510,Z1510⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z5721,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u45 Z3111 45),(R Z6869 u40 40),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u87 Z979 87),Z4470,(R Z7834 u40 40),(R u87 Z979 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5363,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2555 113),(R Z5847 u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3388,(R (R Z7272 u40 40) u74 74),Z3388,Z3388⟩⟩,⟨⟨(R u70 Z1124 70),(R (R Z4935 u76 76) u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1890,Z5476,Z1890,Z1890⟩,⟨Z2743,(R Z6404 u24 24),Z2743,Z2743⟩,⟨Z3602,Z7497,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R (R Z7538 u64 64) u94 94),(R u65 Z22 65)⟩,⟨(R u87 Z1185 87),(R Z4961 u76 76),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u70 Z1973 70),(R Z5507 u124 124),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R Z2782 u126 126),(R (R Z6472 u24 24) u40 40),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z3843,(R (R Z7658 u24 24) u94 94),(R u65 Z239 65)⟩,⟨Z1400,(R (R Z5044 u76 76) u124 124),Z1400,Z1400⟩,⟨(R u107 Z2226 107),(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u49 Z2902 49),Z6789,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4319 u26 26) u90 90),(R Z7773 u94 94),(R Z746 u16 16)⟩,⟨Z1579,Z5273,Z1579,Z1579⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5745 u126 126),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3232 u64 64),(R (R Z7112 u24 24) u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1021,Z4550,Z1021,Z1021⟩,⟨Z1780,Z5392,Z1780,Z1780⟩,⟨Z2628,Z5991,Z2628,Z2628⟩,⟨Z3460,Z7418,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,(R Z7574 u24 24),(R u1 Z45 1)⟩,⟨(R u87 Z1229 87),(R Z4992 u76 76),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2032,(R (R Z5602 u26 26) u90 90),Z2032,Z2032⟩,⟨Z2815,(R Z6566 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u87 Z346 87),Z3877,(R Z7680 u24 24),(R u87 Z346 87)⟩,⟨Z1431,Z5201,Z1431,Z1431⟩,⟨(R u43 Z2243 43),Z5674,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2972 u26 26),(R (R Z6823 u24 24) u40 40),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4428 u26 26) u90 90),(R (R Z7790 u64 64) u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1610,(R Z5300 u124 124),Z1610,Z1610⟩,⟨(R u113 Z2510 113),(R Z5771 u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3262,(R Z7158 u40 40),Z3262,Z3262⟩⟩,⟨⟨Z1037,Z4620,Z1037,Z1037⟩,⟨Z1847,(R (R Z5431 u26 26) u90 90),Z1847,Z1847⟩,⟨Z2673,Z6298,Z2673,Z2673⟩,⟨Z3505,Z7448,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R Z7602 u94 94),(R u65 Z118 65)⟩,⟨Z1293,(R Z5008 u76 76),Z1293,Z1293⟩,⟨Z2089,(R (R Z5618 u26 26) u90 90),Z2089,Z2089⟩,⟨Z2834,(R Z6630 u40 40),Z2834,Z2834⟩⟩,⟨⟨Z474,(R Z4077 u76 76),(R Z7733 u94 94),Z474⟩,⟨Z1469,(R (R Z5235 u26 26) u90 90),Z1469,Z1469⟩,⟨(R u45 Z2301 45),(R Z5706 u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3045 107),(R Z6849 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4452 u26 26) u90 90),(R Z7814 u64 64),(R Z934 u90 90)⟩,⟨Z1656,(R (R Z5344 u26 26) u90 90),Z1656,Z1656⟩,⟨(R u49 Z2526 49),(R Z5816 u126 126),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3322,(R (R (R Z7229 u24 24) u74 74) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u87 Z1082 87),Z4720,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1877,(R Z5452 u126 126),Z1877,Z1877⟩,⟨(R u113 Z2713 113),Z6350,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3572,(R Z7473 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z165,Z3811,(R Z7632 u64 64),Z165⟩,⟨Z1381,(R (R Z5026 u76 76) u124 124),Z1381,Z1381⟩,⟨Z2176,(R (R Z5634 u26 26) u90 90),Z2176,Z2176⟩,⟨Z2876,(R Z6709 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4204 u26 26) u90 90),(R Z7753 u64 64),(R u107 Z558 107)⟩,⟨(R (R Z1517 u77 77) u94 94),(R Z5256 u126 126),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u45 Z2334 45),Z5725,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3121 45),(R (R Z6873 u40 40) u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z989,(R Z4504 u124 124),(R (R Z7841 u40 40) u64 64),Z989⟩,⟨Z1731,Z5369,Z1731,Z1731⟩,⟨Z2574,(R Z5854 u124 124),Z2574,Z2574⟩,⟨Z3395,(R (R (R Z7282 u40 40) u64 64) u74 74),Z3395,Z3395⟩⟩,⟨⟨(R u70 Z1131 70),(R Z4941 u76 76),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u45 Z1905 45),Z5483,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2749,Z6418,Z2749,Z2749⟩,⟨Z3610,(R (R Z7506 u24 24) u40 40),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,Z7548,(R u65 Z27 65)⟩,⟨(R u87 Z1189 87),(R (R (R Z4980 u26 26) u76 76) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u70 Z1982 70),(R (R Z5590 u26 26) u90 90),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2786 u126 126),(R Z6480 u24 24),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3858,(R Z7663 u24 24),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1409,(R Z5050 u76 76),Z1409,Z1409⟩,⟨(R u107 Z2230 107),Z5654,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),(R Z6800 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z755 80),Z4351,(R Z7778 u94 94),(R u80 Z755 80)⟩,⟨Z1588,Z5277,Z1588,Z1588⟩,⟨(R Z2482 u110 110),Z5749,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3237,(R Z7131 u40 40),Z3237,Z3237⟩⟩,⟨⟨Z1025,Z4572,Z1025,Z1025⟩,⟨(R u43 Z1789 43),Z5396,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2646,(R Z6007 u40 40),Z2646,Z2646⟩,⟨Z3465,(R Z7424 u24 24),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3716,Z7584,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1236 87),(R Z4996 u76 76),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2044,(R (R (R Z5606 u26 26) u90 90) u126 126),Z2044,Z2044⟩,⟨Z2819,(R Z6586 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R (R (R u8 (R Z376 u6 6) 8) u24 24) u40 40),Z3882,(R (R Z7686 u24 24) u64 64),(R (R (R u8 (R Z376 u6 6) 8) u24 24) u40 40)⟩,⟨(R Z1436 u26 26),(R Z5206 u126 126),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u43 Z2247 43),Z5683,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z6830 u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z883,(R (R Z4432 u26 26) u90 90),(R (R Z7795 u64 64) u94 94),Z883⟩,⟨Z1614,Z5306,Z1614,Z1614⟩,⟨(R u113 Z2514 113),(R Z5783 u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3310,Z7163,Z3310,Z3310⟩⟩,⟨⟨Z1041,(R Z4644 u126 126),Z1041,Z1041⟩,⟨(R Z1858 u40 40),(R (R Z5435 u26 26) u90 90),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z2678 u124 124),(R Z6313 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3521,(R Z7453 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,Z7608,(R u65 Z128 65)⟩,⟨(R Z1304 u90 90),(R Z5012 u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2099 u72 72),(R (R (R Z5622 u26 26) u90 90) u124 124),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R (R Z2863 u24 24) u40 40),(R Z6666 u40 40),(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4100 u76 76),(R Z7737 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1474,(R (R Z5239 u26 26) u90 90),Z1474,Z1474⟩,⟨(R u45 Z2310 45),Z5710,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3073 u64 64),(R Z6853 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),(R (R (R Z4459 u26 26) u90 90) u124 124),(R Z7819 u40 40),(R Z959 u23 23)⟩,⟨(R u80 Z1661 80),(R (R Z5348 u26 26) u90 90),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u49 Z2531 49),Z5831,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3326,(R (R Z7248 u74 74) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z1100,(R Z4922 u76 76),Z1100,Z1100⟩,⟨Z1882,Z5457,Z1882,Z1882⟩,⟨(R u113 Z2720 113),Z6370,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3582,(R (R Z7478 u40 40) u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3823,(R Z7644 u24 24),(R (R Z189 u72 72) u76 76)⟩,⟨Z1385,(R Z5031 u76 76),Z1385,Z1385⟩,⟨(R (R Z2204 u74 74) u110 110),(R (R Z5638 u26 26) u90 90),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2880,(R Z6742 u40 40),Z2880,Z2880⟩⟩,⟨⟨(R Z586 u16 16),Z4240,(R (R Z7758 u40 40) u64 64),(R Z586 u16 16)⟩,⟨Z1528,Z5260,Z1528,Z1528⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5730 u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3150 109),(R Z6880 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z997,Z4520,(R Z7845 u64 64),Z997⟩,⟨Z1753,Z5373,Z1753,Z1753⟩,⟨(R u49 Z2579 49),(R Z5862 u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3412,(R Z7399 u24 24),Z3412,Z3412⟩⟩,⟨⟨(R u70 Z1140 70),(R Z4945 u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1930 109),Z5493,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2754,Z6434,Z2754,Z2754⟩,⟨Z3615,(R Z7522 u94 94),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R Z7531 u94 94),(R u1 Z8 1)⟩,⟨(R u87 Z1178 87),(R (R Z4950 u76 76) u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1960,Z5499,Z1960,Z1960⟩,⟨Z2763,(R Z6454 u24 24),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z211 1),Z3829,(R (R Z7651 u24 24) u64 64),(R u1 Z211 1)⟩,⟨Z1391,(R Z5036 u76 76),Z1391,Z1391⟩,⟨(R u43 Z2216 43),(R (R Z5643 u26 26) u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2885,Z6779,Z2885,Z2885⟩⟩,⟨⟨(R u45 Z631 45),Z4280,(R Z7765 u64 64),(R u45 Z631 45)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5265 u124 124),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5736 u126 126),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3178,Z7078,Z3178,Z3178⟩⟩,⟨⟨Z1005,Z4538,Z1005,Z1005⟩,⟨Z1769,Z5381,Z1769,Z1769⟩,⟨(R u113 Z2604 113),(R Z5870 u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3420,Z7407,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R Z7563 u64 64),(R u65 Z34 65)⟩,⟨(R u87 Z1195 87),(R (R (R Z4985 u26 26) u76 76) u90 90),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2017 u40 40),(R (R (R Z5595 u26 26) u90 90) u124 124),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2793,(R Z6530 u64 64),Z2793,Z2793⟩⟩,⟨⟨(R u8 Z305 8),Z3863,(R (R Z7672 u24 24) u64 64),(R u8 Z305 8)⟩,⟨Z1418,(R (R Z5056 u76 76) u126 126),Z1418,Z1418⟩,⟨(R u107 Z2236 107),(R Z5660 u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2947,Z6808,Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4368,(R (R Z7783 u40 40) u94 94),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u87 Z1600 87),Z5288,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2496 49),(R Z5758 u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3244,(R Z7141 u94 94),Z3244,Z3244⟩⟩,⟨⟨Z1030,Z4588,Z1030,Z1030⟩,⟨(R u107 Z1818 107),Z5407,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2652,Z6138,Z2652,Z2652⟩,⟨Z3493,(R Z7429 u24 24),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,Z7593,(R u1 Z91 1)⟩,⟨(R Z1253 u72 72),(R Z5001 u76 76),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2077,(R (R Z5611 u26 26) u90 90),Z2077,Z2077⟩,⟨Z2827,(R (R Z6599 u64 64) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z408 1),(R Z4056 u76 76),(R Z7698 u94 94),(R u1 Z408 1)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),Z5213,(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u43 Z2252 43),(R Z5691 u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3007 43),(R Z6842 u40 40),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4444 u26 26) u90 90),(R Z7803 u40 40),(R Z908 u26 26)⟩,⟨Z1621,(R Z5312 u126 126),Z1621,Z1621⟩,⟨(R u113 Z2519 113),(R Z5793 u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3315 u124 124),(R (R Z7196 u40 40) u74 74),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z1067,(R Z4688 u126 126),Z1067,Z1067⟩,⟨Z1866,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1866,Z1866⟩,⟨(R u49 Z2687 49),(R Z6326 u40 40),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3531,(R Z7458 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3774,(R Z7619 u40 40),(R u8 Z148 8)⟩,⟨Z1362,(R (R Z5019 u76 76) u126 126),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5627 u26 26) u90 90),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2868,Z6674,Z2868,Z2868⟩⟩,⟨⟨(R u43 Z525 43),(R Z4120 u76 76),Z7743,(R u43 Z525 43)⟩,⟨Z1491,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1491,Z1491⟩,⟨(R u109 Z2322 109),Z5717,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3078 u64 64),(R Z6863 u40 40),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4466 u26 26) u90 90),(R Z7829 u64 64),(R u87 Z969 87)⟩,⟨(R Z1673 u94 94),Z5358,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2552 113),Z5843,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3351,(R (R (R Z7264 u64 64) u74 74) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R (R Z1118 u6 6) u24 24),(R Z4929 u76 76),(R (R Z1118 u6 6) u24 24),(R (R Z1118 u6 6) u24 24)⟩,⟨Z1887,(R Z5462 u126 126),Z1887,Z1887⟩,⟨Z2736,Z6387,Z2736,Z2736⟩,⟨Z3598,(R Z7487 u64 64),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R Z7535 u94 94),(R u65 Z19 65)⟩,⟨(R u87 Z1182 87),(R Z4955 u76 76),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R (R Z1967 u6 6) u40 40),(R Z5504 u126 126),(R (R Z1967 u6 6) u40 40),(R (R Z1967 u6 6) u40 40)⟩,⟨Z2773,(R Z6466 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3835,(R (R Z7655 u24 24) u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1395,(R Z5041 u76 76),Z1395,Z1395⟩,⟨(R u43 Z2223 43),(R (R (R Z5647 u26 26) u90 90) u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2890,(R Z6784 u94 94),Z2890,Z2890⟩⟩,⟨⟨Z736,(R Z4304 u124 124),(R (R Z7770 u40 40) u94 94),Z736⟩,⟨Z1575,Z5269,Z1575,Z1575⟩,⟨(R (R Z2457 u16 16) u40 40),Z5742,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3182 u64 64),Z7103,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1018,(R Z4546 u126 126),Z1018,Z1018⟩,⟨Z1773,(R Z5387 u124 124),Z1773,Z1773⟩,⟨(R u113 Z2616 113),(R Z5982 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3436,(R Z7414 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,(R Z7571 u24 24),(R u1 Z39 1)⟩,⟨(R u87 Z1199 87),(R (R (R (R Z4989 u26 26) u76 76) u90 90) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2022,(R (R Z5599 u26 26) u90 90),Z2022,Z2022⟩,⟨(R Z2809 u23 23),Z6552,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 Z342 87),Z3873,(R (R Z7676 u24 24) u40 40),(R u87 Z342 87)⟩,⟨Z1422,Z5198,Z1422,Z1422⟩,⟨(R u107 Z2240 107),Z5665,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2960,(R Z6817 u64 64),Z2960,Z2960⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4424 u26 26) u90 90),(R Z7787 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1606 87),Z5293,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2507 113),Z5764,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3258,(R Z7151 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z1034,Z4608,Z1034,Z1034⟩,⟨Z1837,(R (R Z5415 u124 124) u126 126),Z1837,Z1837⟩,⟨Z2666,(R (R Z6198 u74 74) u94 94),Z2666,Z2666⟩,⟨Z3500,(R Z7435 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R (R Z7599 u40 40) u94 94),(R u65 Z115 65)⟩,⟨(R Z1278 u26 26),(R Z5005 u76 76),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2083,(R (R (R Z5615 u26 26) u90 90) u126 126),Z2083,Z2083⟩,⟨(R u87 Z2831 87),Z6614,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4070 u26 26) u76 76) u90 90),Z7708,(R u65 Z446 65)⟩,⟨Z1466,(R Z5219 u124 124),Z1466,Z1466⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5700 u126 126),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u107 Z3041 107),Z6846,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4448 u26 26) u90 90),Z7808,(R Z931 u90 90)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z5341 u26 26) u90 90),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R Z5809 u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3319,(R (R Z7215 u24 24) u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u87 Z1072 87),(R Z4704 u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1874,Z5449,Z1874,Z1874⟩,⟨(R u49 Z2699 49),Z6342,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3557,(R Z7467 u64 64),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3799,(R Z7626 u64 64),(R u8 Z159 8)⟩,⟨Z1368,(R Z5023 u76 76),Z1368,Z1368⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5631 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2873,(R Z6697 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4201 u26 26) u90 90),(R Z7747 u64 64),(R u107 Z554 107)⟩,⟨(R (R Z1513 u77 77) u94 94),Z5248,(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u45 Z2330 45),(R Z5722 u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3113 45),(R Z6870 u40 40),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u87 Z980 87),Z4477,(R (R Z7836 u40 40) u64 64),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5365,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z5850 u124 124) u126 126),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3392,(R Z7274 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z1125,(R Z4936 u76 76),Z1125,Z1125⟩,⟨(R u45 Z1892 45),(R Z5478 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2745,Z6406,Z2745,Z2745⟩,⟨Z3606,(R Z7500 u64 64),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7540 u40 40),(R u65 Z23 65)⟩,⟨(R u87 Z1186 87),(R Z4962 u76 76),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u70 Z1976 70),(R (R Z5587 u26 26) u90 90),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2783,(R Z6474 u24 24),Z2783,Z2783⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3847,(R (R (R Z7659 u24 24) u64 64) u94 94),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1401,(R Z5046 u76 76),Z1401,Z1401⟩,⟨(R u107 Z2227 107),(R (R (R Z5651 u26 26) u90 90) u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2916,(R Z6792 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R Z747 u16 16),Z4324,(R (R Z7775 u64 64) u94 94),(R Z747 u16 16)⟩,⟨Z1582,(R Z5274 u124 124),Z1582,Z1582⟩,⟨(R u80 Z2479 80),Z5746,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3234 u64 64),(R Z7113 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1022,Z4556,Z1022,Z1022⟩,⟨Z1781,Z5393,Z1781,Z1781⟩,⟨Z2633,(R Z5994 u94 94),Z2633,Z2633⟩,⟨Z3462,Z7419,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3707,(R Z7576 u24 24),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z1231 87),(R Z4993 u76 76),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2035,(R (R Z5603 u26 26) u90 90),Z2035,Z2035⟩,⟨Z2816,(R Z6574 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R Z348 u72 72),Z3878,(R (R Z7681 u24 24) u64 64),(R Z348 u72 72)⟩,⟨Z1432,Z5203,Z1432,Z1432⟩,⟨(R u43 Z2244 43),(R Z5677 u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6824 u24 24),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4429 u26 26) u90 90),(R Z7791 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1611,(R Z5301 u126 126),Z1611,Z1611⟩,⟨(R u113 Z2511 113),(R Z5772 u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3263,(R Z7159 u40 40),Z3263,Z3263⟩⟩,⟨⟨Z1038,Z4632,Z1038,Z1038⟩,⟨Z1851,(R (R Z5432 u26 26) u90 90),Z1851,Z1851⟩,⟨(R Z2675 u124 124),(R Z6302 u24 24),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3506,Z7449,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R (R Z7604 u64 64) u94 94),(R u65 Z125 65)⟩,⟨Z1296,(R (R Z5009 u76 76) u124 124),Z1296,Z1296⟩,⟨Z2092,(R (R Z5619 u26 26) u90 90),Z2092,Z2092⟩,⟨Z2840,Z6638,Z2840,Z2840⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4079 u76 76),(R Z7734 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1471,(R (R Z5236 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u45 Z2306 45),(R Z5707 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3047 u124 124),(R (R Z6850 u40 40) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z936,(R (R Z4456 u26 26) u90 90),(R Z7816 u64 64),Z936⟩,⟨(R u80 Z1657 80),(R (R Z5345 u26 26) u90 90),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2528 49),Z5819,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3323,(R (R (R Z7232 u24 24) u40 40) u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u87 Z1083 87),(R (R Z4724 u124 124) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1879,Z5454,Z1879,Z1879⟩,⟨(R u113 Z2714 113),(R Z6354 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3575,(R Z7474 u40 40),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z177,Z3813,(R (R Z7634 u24 24) u94 94),Z177⟩,⟨Z1382,(R (R Z5027 u76 76) u126 126),Z1382,Z1382⟩,⟨Z2178,(R (R (R Z5635 u26 26) u90 90) u124 124),Z2178,Z2178⟩,⟨Z2877,Z6735,Z2877,Z2877⟩⟩,⟨⟨(R Z559 u76 76),Z4224,(R Z7754 u40 40),(R Z559 u76 76)⟩,⟨(R Z1518 u77 77),Z5257,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u45 Z2335 45),Z5727,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3143 109),Z6876,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z991,(R Z4506 u126 126),(R (R Z7842 u40 40) u64 64),Z991⟩,⟨Z1742,(R Z5370 u124 124),Z1742,Z1742⟩,⟨Z2575,(R Z5858 u126 126),Z2575,Z2575⟩,⟨Z3397,(R (R Z7286 u64 64) u74 74),Z3397,Z3397⟩⟩,⟨⟨(R u70 Z1133 70),(R Z4942 u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1913,(R Z5485 u124 124),Z1913,Z1913⟩,⟨Z2750,Z6422,Z2750,Z2750⟩,⟨Z3612,(R Z7507 u24 24),Z3612,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3658,(R Z7552 u40 40),(R u65 Z28 65)⟩,⟨(R u87 Z1190 87),(R (R (R Z4981 u26 26) u76 76) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u70 Z1985 70),(R (R Z5591 u26 26) u90 90),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2787,(R Z6482 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3859,(R Z7664 u24 24),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1410,(R (R Z5051 u76 76) u124 124),Z1410,Z1410⟩,⟨(R u107 Z2232 107),Z5655,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2934 113),Z6801,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z756 80),Z4356,(R Z7779 u94 94),(R u80 Z756 80)⟩,⟨Z1591,(R Z5282 u124 124),Z1591,Z1591⟩,⟨(R u49 Z2490 49),(R (R Z5750 u124 124) u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3238,Z7135,Z3238,Z3238⟩⟩,⟨⟨Z1026,Z4576,Z1026,Z1026⟩,⟨(R u43 Z1801 43),(R Z5400 u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2647,(R Z6008 u40 40),Z2647,Z2647⟩,⟨Z3467,(R (R Z7425 u24 24) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3718,(R Z7587 u64 64),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1238,(R Z4997 u76 76),Z1238,Z1238⟩,⟨Z2046,(R (R Z5607 u26 26) u90 90),Z2046,Z2046⟩,⟨(R u87 Z2820 87),(R Z6588 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24) u40 40),Z3883,(R (R Z7687 u24 24) u64 64),(R (R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24) u40 40)⟩,⟨(R Z1437 u26 26),Z5207,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2248 43),(R Z5684 u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z6833 u40 40),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4433 u26 26) u90 90),(R (R Z7796 u64 64) u94 94),(R Z904 u26 26)⟩,⟨(R u87 Z1615 87),(R Z5307 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2515 113),(R Z5784 u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7165,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z1042,Z4648,Z1042,Z1042⟩,⟨(R Z1859 u40 40),(R (R Z5436 u26 26) u90 90),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R Z2679 u124 124),(R Z6314 u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3522,(R Z7454 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R Z7611 u64 64),(R u65 Z130 65)⟩,⟨(R Z1305 u90 90),(R Z5013 u76 76),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2100 u72 72),(R (R (R Z5623 u26 26) u90 90) u126 126),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z6669 u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4108 u76 76),(R Z7738 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1475,(R (R Z5240 u26 26) u90 90),Z1475,Z1475⟩,⟨(R u45 Z2311 45),Z5713,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3074 u64 64),(R Z6854 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z960,(R (R (R Z4460 u26 26) u90 90) u124 124),(R (R Z7822 u40 40) u64 64),Z960⟩,⟨(R u80 Z1668 80),(R (R (R Z5349 u26 26) u90 90) u124 124),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2532 49),(R Z5833 u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3327,(R (R Z7258 u74 74) u94 94),Z3327,Z3327⟩⟩,⟨⟨Z1102,(R (R (R Z4924 u26 26) u76 76) u90 90),Z1102,Z1102⟩,⟨Z1883,Z5458,Z1883,Z1883⟩,⟨(R u113 Z2725 113),(R Z6378 u40 40),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3585,Z7479,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3825,(R (R Z7646 u24 24) u40 40),(R Z190 u72 72)⟩,⟨Z1387,(R Z5032 u76 76),Z1387,Z1387⟩,⟨(R (R Z2206 u74 74) u110 110),(R (R Z5639 u26 26) u90 90),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2881,Z6744,Z2881,Z2881⟩⟩,⟨⟨(R Z587 u16 16),(R Z4244 u124 124),Z7761,(R Z587 u16 16)⟩,⟨Z1534,Z5261,Z1534,Z1534⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5731,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3151 109),(R Z6883 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z998,Z4524,(R Z7848 u64 64),Z998⟩,⟨Z1754,Z5375,Z1754,Z1754⟩,⟨(R u49 Z2587 49),(R Z5864 u126 126),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3413,Z7401,Z3413,Z3413⟩⟩,⟨⟨(R Z1143 u94 94),(R Z4946 u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1931 109),Z5494,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2755,Z6438,Z2755,Z2755⟩,⟨Z3616,(R Z7525 u40 40),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z7532 u94 94),(R u1 Z9 1)⟩,⟨(R u87 Z1179 87),(R Z4951 u76 76),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1964 u40 40),(R Z5500 u124 124),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2764,(R (R Z6458 u24 24) u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z213 1),Z3830,(R (R Z7652 u24 24) u94 94),(R u1 Z213 1)⟩,⟨Z1392,(R Z5038 u76 76),Z1392,Z1392⟩,⟨(R u43 Z2217 43),(R (R (R Z5644 u26 26) u90 90) u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2886,Z6780,Z2886,Z2886⟩⟩,⟨⟨(R u45 Z633 45),Z4284,(R Z7767 u64 64),(R u45 Z633 45)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5266 u126 126),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5737,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3179 u64 64),(R Z7086 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1009,Z4540,Z1009,Z1009⟩,⟨Z1770,Z5382,Z1770,Z1770⟩,⟨(R u113 Z2605 113),(R Z5871 u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3432,(R Z7410 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R Z7568 u24 24),Z35⟩,⟨(R u87 Z1196 87),(R (R (R Z4986 u26 26) u76 76) u90 90),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2018 u40 40),(R (R (R Z5596 u26 26) u90 90) u126 126),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2795,(R Z6534 u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z309 8),Z3864,(R (R Z7673 u24 24) u40 40),(R u8 Z309 8)⟩,⟨Z1419,(R (R Z5195 u26 26) u90 90),Z1419,Z1419⟩,⟨(R u107 Z2237 107),(R Z5661 u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2949,(R Z6809 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4421 u26 26) u90 90),(R (R Z7784 u40 40) u94 94),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1602,(R Z5289 u124 124),Z1602,Z1602⟩,⟨(R u49 Z2499 49),(R Z5759 u126 126),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3246,(R Z7142 u94 94),Z3246,Z3246⟩⟩,⟨⟨Z1031,Z4592,Z1031,Z1031⟩,⟨(R u107 Z1819 107),(R Z5409 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2660,Z6154,Z2660,Z2660⟩,⟨Z3495,(R Z7430 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,(R Z7596 u64 64),(R u1 Z92 1)⟩,⟨Z1254,(R Z5002 u76 76),Z1254,Z1254⟩,⟨Z2078,(R (R Z5612 u26 26) u90 90),Z2078,Z2078⟩,⟨(R u87 Z2828 87),(R (R Z6600 u64 64) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4060 u76 76),(R Z7700 u94 94),(R u1 Z411 1)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),Z5214,(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2269 107),Z5694,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3009 43),Z6843,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z921,(R (R Z4445 u26 26) u90 90),(R Z7804 u40 40),Z921⟩,⟨Z1625,(R (R Z5314 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u113 Z2520 113),(R Z5794 u126 126),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7201 u64 64) u74 74),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z1068 u23 23),Z4692,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1867,(R (R (R Z5441 u26 26) u90 90) u126 126),Z1867,Z1867⟩,⟨(R u49 Z2688 49),(R Z6328 u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3533,(R (R Z7460 u64 64) u94 94),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3793,(R Z7620 u40 40),(R u8 Z152 8)⟩,⟨Z1365,(R Z5020 u76 76),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5628 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2869,Z6676,Z2869,Z2869⟩⟩,⟨⟨(R u43 Z530 43),Z4190,Z7744,(R u43 Z530 43)⟩,⟨Z1503,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1503,Z1503⟩,⟨(R u109 Z2323 109),Z5718,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,Z6865,Z3105,Z3105⟩⟩,⟨⟨Z970,(R (R Z4467 u26 26) u90 90),(R Z7832 u64 64),Z970⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5360 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),(R Z5844 u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3352,(R (R Z7266 u40 40) u74 74),Z3352,Z3352⟩⟩,⟨⟨(R (R Z1119 u6 6) u24 24),(R Z4932 u76 76),(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,⟨Z1888,Z5463,Z1888,Z1888⟩,⟨Z2737,Z6394,Z2737,Z2737⟩,⟨Z3599,(R Z7488 u64 64),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R Z7536 u94 94),(R u65 Z20 65)⟩,⟨(R u87 Z1183 87),(R Z4958 u76 76),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1968 u6 6),Z5505,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2779,(R (R Z6469 u24 24) u40 40),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z232 65),Z3840,(R (R Z7656 u24 24) u94 94),(R u65 Z232 65)⟩,⟨Z1397,(R Z5042 u76 76),Z1397,Z1397⟩,⟨(R u43 Z2224 43),(R (R (R Z5648 u26 26) u90 90) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2891,(R Z6787 u40 40),Z2891,Z2891⟩⟩,⟨⟨Z738,(R Z4308 u126 126),(R Z7771 u94 94),Z738⟩,⟨Z1576,Z5270,Z1576,Z1576⟩,⟨(R (R Z2458 u16 16) u64 64),Z5743,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3184 u64 64),(R Z7106 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1019,(R Z4547 u126 126),Z1019,Z1019⟩,⟨Z1774,(R Z5388 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2617 113),(R Z5984 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3437,Z7415,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,(R (R Z7572 u24 24) u40 40),(R u1 Z43 1)⟩,⟨(R u87 Z1200 87),(R (R (R Z4990 u26 26) u76 76) u90 90),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2025,(R (R Z5600 u26 26) u90 90),Z2025,Z2025⟩,⟨(R Z2810 u23 23),Z6554,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z343 87),Z3874,(R (R (R Z7677 u24 24) u40 40) u64 64),(R u87 Z343 87)⟩,⟨Z1423,Z5199,Z1423,Z1423⟩,⟨(R u107 Z2241 107),(R Z5669 u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2968 u26 26),(R Z6819 u24 24),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4425 u26 26) u90 90),(R Z7788 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1607 87),(R Z5296 u126 126),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2508 113),(R Z5765 u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3260,(R Z7152 u40 40),Z3260,Z3260⟩⟩,⟨⟨Z1035,(R Z4612 u124 124),Z1035,Z1035⟩,⟨Z1840,(R Z5416 u124 124),Z1840,Z1840⟩,⟨Z2667,(R Z6218 u74 74),Z2667,Z2667⟩,⟨Z3501,(R Z7444 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R Z7600 u94 94),(R u65 Z116 65)⟩,⟨(R Z1279 u26 26),(R Z5006 u76 76),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2086,(R (R Z5616 u26 26) u90 90),Z2086,Z2086⟩,⟨(R u87 Z2832 87),Z6618,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R (R Z4071 u26 26) u76 76) u90 90),(R Z7711 u64 64),(R (R Z455 u74 74) u77 77)⟩,⟨Z1467,(R Z5220 u126 126),Z1467,Z1467⟩,⟨(R u45 Z2299 45),Z5701,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3042 107),(R Z6847 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z932,(R (R Z4449 u26 26) u90 90),(R Z7811 u64 64),Z932⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5342 u26 26) u90 90),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z5814 u124 124) u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R Z7218 u74 74) u94 94),Z3320,Z3320⟩⟩,⟨⟨Z1076,(R Z4712 u124 124),Z1076,Z1076⟩,⟨Z1875,Z5450,Z1875,Z1875⟩,⟨(R u113 Z2708 113),(R Z6346 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3559,(R Z7468 u40 40),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3800,Z7627,(R u8 Z160 8)⟩,⟨Z1369,(R Z5024 u76 76),Z1369,Z1369⟩,⟨Z2155,(R (R Z5632 u26 26) u90 90),Z2155,Z2155⟩,⟨Z2874,(R Z6698 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4202 u26 26) u90 90),(R Z7748 u40 40),(R u107 Z556 107)⟩,⟨(R (R Z1515 u77 77) u94 94),Z5253,(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u45 Z2331 45),(R Z5723 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3115 45),(R Z6871 u40 40),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z982,Z4480,(R Z7838 u40 40),Z982⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5366,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2557 113),(R Z5851 u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3393,(R (R Z7277 u64 64) u74 74),Z3393,Z3393⟩⟩,⟨⟨(R u70 Z1127 70),(R (R (R Z4939 u26 26) u76 76) u90 90),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u45 Z1898 45),(R Z5479 u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2746,Z6410,Z2746,Z2746⟩,⟨Z3608,(R Z7502 u24 24),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z7542,(R u65 Z24 65)⟩,⟨(R u87 Z1187 87),(R Z4965 u76 76),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u70 Z1979 70),(R (R Z5588 u26 26) u90 90),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2784 u126 126),(R Z6476 u24 24),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3848,(R (R Z7661 u24 24) u40 40),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1407,(R (R Z5048 u76 76) u124 124),Z1407,Z1407⟩,⟨(R u107 Z2228 107),(R (R (R Z5652 u26 26) u90 90) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2921 113),(R Z6794 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4340,(R (R Z7776 u40 40) u94 94),(R Z748 u16 16)⟩,⟨Z1584,(R Z5275 u126 126),Z1584,Z1584⟩,⟨(R u80 Z2480 80),(R Z5747 u124 124),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3235 u64 64),(R Z7116 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1023,Z4560,Z1023,Z1023⟩,⟨Z1782,(R Z5394 u124 124),Z1782,Z1782⟩,⟨Z2639,(R Z6005 u40 40),Z2639,Z2639⟩,⟨Z3463,Z7420,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R (R Z7577 u24 24) u64 64),(R u65 Z64 65)⟩,⟨(R u87 Z1232 87),(R Z4994 u76 76),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2038,(R (R Z5604 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u87 Z2817 87),(R Z6582 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R (R u8 (R Z374 u6 6) 8) u16 16) u24 24),Z3880,(R Z7683 u24 24),(R (R (R u8 (R Z374 u6 6) 8) u16 16) u24 24)⟩,⟨Z1433,Z5204,Z1433,Z1433⟩,⟨(R u43 Z2245 43),(R Z5678 u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z6825 u24 24),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4430 u26 26) u90 90),(R Z7792 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1612 87),(R Z5304 u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2512 113),Z5773,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3298,(R Z7161 u40 40),Z3298,Z3298⟩⟩,⟨⟨Z1039,Z4636,Z1039,Z1039⟩,⟨Z1852,(R (R Z5433 u26 26) u90 90),Z1852,Z1852⟩,⟨(R Z2676 u124 124),(R Z6304 u24 24),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3517,Z7451,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R Z7606 u40 40),(R u65 Z126 65)⟩,⟨Z1299,(R (R Z5010 u76 76) u126 126),Z1299,Z1299⟩,⟨(R Z2097 u72 72),(R (R Z5620 u26 26) u90 90),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2841,(R Z6649 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z4088 u76 76),(R (R Z7735 u40 40) u94 94),(R (R Z482 u14 14) u26 26)⟩,⟨Z1472,(R (R Z5237 u26 26) u90 90),Z1472,Z1472⟩,⟨(R u45 Z2308 45),Z5708,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3061,(R Z6851 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R Z957 u23 23),(R (R (R Z4457 u26 26) u90 90) u124 124),(R Z7817 u64 64),(R Z957 u23 23)⟩,⟨(R u80 Z1659 80),(R (R Z5346 u26 26) u90 90),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2529 49),Z5828,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3324,(R (R Z7234 u24 24) u74 74),Z3324,Z3324⟩⟩,⟨⟨Z1093,(R Z4732 u126 126),Z1093,Z1093⟩,⟨Z1880,Z5455,Z1880,Z1880⟩,⟨(R u113 Z2718 113),Z6364,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3578,(R Z7475 u40 40),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z183,Z3817,(R (R Z7642 u24 24) u64 64),Z183⟩,⟨Z1383,(R Z5028 u76 76),Z1383,Z1383⟩,⟨(R Z2202 u110 110),(R (R (R Z5636 u26 26) u90 90) u126 126),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2878,Z6738,Z2878,Z2878⟩⟩,⟨⟨Z568,Z4232,(R Z7755 u40 40),Z568⟩,⟨Z1521,Z5258,Z1521,Z1521⟩,⟨(R u45 Z2337 45),Z5728,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3145 109),(R Z6877 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z992,(R Z4508 u126 126),Z7843,Z992⟩,⟨Z1748,(R Z5371 u126 126),Z1748,Z1748⟩,⟨(R u49 Z2576 49),(R (R Z5860 u124 124) u126 126),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3399,(R (R Z7289 u64 64) u74 74),Z3399,Z3399⟩⟩,⟨⟨Z1134,(R Z4943 u76 76),Z1134,Z1134⟩,⟨(R u109 Z1918 109),Z5489,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2751,(R Z6426 u40 40),Z2751,Z2751⟩,⟨Z3613,(R (R Z7511 u24 24) u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3665,(R Z7553 u40 40),(R u65 Z29 65)⟩,⟨(R u87 Z1191 87),(R (R (R Z4982 u26 26) u76 76) u90 90),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u70 Z1988 70),(R (R Z5592 u26 26) u90 90),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2789,(R Z6486 u24 24),Z2789,Z2789⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3860,(R (R Z7666 u24 24) u64 64),(R (R u70 Z296 70) u72 72)⟩,⟨Z1411,(R (R Z5052 u76 76) u126 126),Z1411,Z1411⟩,⟨(R u107 Z2233 107),Z5656,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2937 113),Z6802,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4360 u124 124),(R Z7780 u94 94),(R u80 Z758 80)⟩,⟨(R Z1593 u23 23),(R Z5283 u126 126),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u49 Z2491 49),(R Z5751 u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3239,(R Z7138 u94 94),Z3239,Z3239⟩⟩,⟨⟨Z1027,(R Z4580 u124 124),Z1027,Z1027⟩,⟨(R u43 Z1802 43),(R Z5401 u126 126),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2648,Z6014,Z2648,Z2648⟩,⟨Z3488,(R Z7426 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R Z7588 u94 94),(R u65 Z71 65)⟩,⟨Z1240,(R Z4998 u76 76),Z1240,Z1240⟩,⟨Z2047,(R (R Z5608 u26 26) u90 90),Z2047,Z2047⟩,⟨Z2821,(R Z6594 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z3884,(R Z7688 u94 94),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1444,(R (R Z5209 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u43 Z2249 43),(R Z5685 u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2999,(R Z6839 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4436 u26 26) u90 90),(R Z7797 u40 40),(R Z905 u26 26)⟩,⟨(R u87 Z1616 87),(R Z5308 u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2516 113),Z5785,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7169 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R Z1063 u23 23),Z4676,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1862 u40 40),(R (R Z5437 u26 26) u90 90),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R Z2680 u124 124),(R Z6315 u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3524,(R (R Z7455 u40 40) u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3767,(R Z7612 u40 40),Z139⟩,⟨Z1306,(R Z5014 u76 76),Z1306,Z1306⟩,⟨(R Z2101 u72 72),(R (R Z5624 u26 26) u90 90),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z6670 u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4112 u76 76) u124 124),(R Z7739 u94 94),Z512⟩,⟨Z1477,(R (R Z5241 u26 26) u90 90),Z1477,Z1477⟩,⟨(R u45 Z2312 45),(R Z5714 u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3075 u64 64),(R (R Z6855 u64 64) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z962 u23 23),(R (R (R Z4462 u26 26) u90 90) u126 126),Z7823,(R Z962 u23 23)⟩,⟨Z1669,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1669,Z1669⟩,⟨(R u113 Z2549 113),Z5834,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3328,(R (R (R Z7259 u40 40) u74 74) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z1104,(R Z4926 u76 76),Z1104,Z1104⟩,⟨Z1884,Z5459,Z1884,Z1884⟩,⟨(R u113 Z2726 113),Z6384,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3589,(R Z7482 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3826,(R Z7647 u24 24),(R (R Z192 u72 72) u76 76)⟩,⟨Z1388,(R (R Z5033 u76 76) u124 124),Z1388,Z1388⟩,⟨(R u43 Z2212 43),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2882,(R Z6754 u74 74),Z2882,Z2882⟩⟩,⟨⟨(R Z588 u16 16),(R Z4248 u126 126),(R Z7762 u64 64),(R Z588 u16 16)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5262,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5732,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3153 u126 126),Z7069,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z999,Z4526,(R Z7850 u64 64),Z999⟩,⟨Z1755,Z5377,Z1755,Z1755⟩,⟨(R u49 Z2588 49),(R (R Z5866 u124 124) u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3415,(R Z7402 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u87 Z1175 87),(R Z4947 u76 76),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1939,Z5495,Z1939,Z1939⟩,⟨Z2756,Z6442,Z2756,Z2756⟩,⟨Z3617,Z7526,Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36050 ok36050)
