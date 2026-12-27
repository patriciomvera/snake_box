import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s36574 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 6789203550022498926628) (lf 57349)) (node (lf 10994736873683535806474) (lf 1080977173353726030) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262138234951729288) (lf 8265006128515753967656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 6789041405042750504968) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001325701) (lf 3441023) (lf 1071960076816597034) (lf 92919001325701)) (node (lf 133603213631667) (lf 900819990696493110) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595533) (lf 7527136373262611120182) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114734831) (lf 103365099159564) (lf 17114734831) (lf 17114734831))) (node (node (lf 14295408787) (lf 1008895936929988632) (lf 1099008064067895404) (lf 14295408787)) (node (lf 105016045559987) (lf 7822194189957278826520) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023623) (lf 9371900858127027437632) (lf 2023623) (lf 2023623)) (node (lf 16577798329) (lf 101165002326036) (lf 16577798329) (lf 16577798329))) (node (node (lf 10551960982613777399830) (lf 927848737836482614) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197728441) (lf 6863008537417445982238) (lf 141300197728441) (lf 141300197728441)) (node (lf 2089183) (lf 1827004) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 114360350015526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3391829) (lf 936852087592583204) (lf 1335435)) (node (lf 1351139264859242508) (lf 1144046257687216240) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 59928551661581) (lf 7600878308063751618604) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 846770197561163784) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403045515) (lf 94567664214060) (lf 9002839868166017318962) (lf 10403045515)) (node (lf 7852040213) (lf 918839886764146752) (lf 7852040213) (lf 7852040213)) (node (lf 132506252353681) (lf 8265096208204882935862) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792662138960) (lf 140748897206284) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10671546503) (lf 900809546275553310) (lf 1153052360450097232) (lf 10671546503)) (node (lf 12685107373) (lf 7600896311467144855576) (lf 12685107373) (lf 12685107373)) (node (lf 1843417) (lf 8855446071655795523656) (lf 1843417) (lf 1843417)) (node (lf 2056315) (lf 6567806583544469602324) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 927843783054671907) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 7527136360068471586846) (lf 117111747322053) (lf 117111747322053)) (node (lf 843843) (lf 140752454975524) (lf 843843) (lf 843843)) (node (lf 3522841) (lf 104465550524466) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 6789167522324991524902) (lf 13221568645)) (node (lf 1564815) (lf 774706006990356510) (lf 1564815) (lf 1564815)) (node (lf 61028331806735) (lf 8855301941074556616748) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 1153025967338799112) (lf 16846250155) (lf 16846250155))) (node (node (lf 113809185431691) (lf 113259361976387) (lf 855787295641944120) (lf 113809185431691)) (node (lf 105015642742935) (lf 1144026465202847820) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632900) (lf 8855337977568157040698) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 107764756545548) (lf 16846332147) (lf 16846332147))) (node (node (lf 119307280490633) (lf 878304193193394216) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115691405471) (lf 9371846792941266337816) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810635) (lf 9372026976508780085344) (lf 1810635) (lf 1810635)) (node (lf 1711434936395595868) (lf 8707691946493453205524) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12282290311) (lf 918841539252813888) (lf 12282290311) (lf 12282290311)) (node (lf 13893181639) (lf 8265069173412979130398) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 1004407182856798264) (lf 1990851) (lf 1990851)) (node (lf 3195179) (lf 15839232108) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 8781713119864653971494) (lf 7305658333200028598407)) (node (lf 1581201) (lf 954855489643642920) (lf 1581201) (lf 1581201)) (node (lf 8781650092566125265038) (lf 9371873825534146887724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218402152620) (lf 140747420631052) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114908697059465) (lf 774702701744513048) (lf 9003074058645175894072) (lf 114908697059465)) (node (lf 4362543129) (lf 7600770210677578252312) (lf 4362543129) (lf 4362543129)) (node (lf 679959) (lf 7600959383852160712768) (lf 679959) (lf 679959)) (node (lf 8523800679) (lf 1153002877996924942) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579283) (lf 954857689941966892) (lf 10671579283) (lf 10671579283)) (node (lf 140200551833759) (lf 7084306415907579953182) (lf 140200551833759) (lf 140200551833759)) (node (lf 794717) (lf 14161182740) (lf 794717) (lf 794717)) (node (lf 9445881521099197104318) (lf 93469494558756) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12416524455) (lf 1008916280780783688) (lf 12416524455) (lf 12416524455)) (node (lf 114912455614661) (lf 8855211866882985787432) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 140752455188542) (lf 15638241477) (lf 15638241477)) (node (lf 3506491) (lf 130857722298476) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3539273) (lf 8560090981101837107236) (lf 548883)) (node (lf 102815948431499) (lf 1008922875703066708) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302231115) (lf 7822338313941447966760) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 101164197019656) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110511187435657) (lf 10939924547) (lf 8707800044979138199594) (lf 110511187435657)) (node (lf 1089971177395601554) (lf 1008906381753581622) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353743) (lf 8855301946572114755638) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773452495) (lf 140748494503948) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295408773) (lf 1144003925751349272) (lf 9003056047545201262654) (lf 14295408773)) (node (lf 103916399648923) (lf 6863008534118911098904) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 7600977402648716738632) (lf 1777753) (lf 1777753)) (node (lf 16443580633) (lf 129752305074196) (lf 16443580633) (lf 16443580633))) (node (node (lf 87421577519247) (lf 1008906383028650038) (lf 87421577519247) (lf 87421577519247)) (node (lf 1597507) (lf 7822239229252087496734) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 14161674320) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326217) (lf 97867943788586) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 1098981674178215972) (lf 7158066364012550996100)) (node (lf 12684992677) (lf 774702708455473176) (lf 12684992677) (lf 12684992677)) (node (lf 130306155323595) (lf 9371765739143089799212) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145129) (lf 7010591485112017682440) (lf 16175145129) (lf 16175145129))) (node (node (lf 909820593553129611) (lf 100065222352950) (lf 1062952878098710578) (lf 909820593553129611)) (node (lf 1499191) (lf 1080969473349779520) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906933904) (lf 9371954895824997842998) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419363561) (lf 1062947375842476044) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1253401) (lf 927848736225869854) (lf 1153055660864077932) (lf 1253401)) (node (lf 35738356244535) (lf 9371783742546483036184) (lf 35738356244535) (lf 35738356244535)) (node (lf 1777817) (lf 8265096220299510841420) (lf 1777817) (lf 1777817)) (node (lf 1007675) (lf 9002776801278559600660) (lf 1007675) (lf 1007675))) (node (node (lf 3020234789) (lf 954870335869190202) (lf 3020234789) (lf 3020234789)) (node (lf 117111478853765) (lf 9371810767442782191646) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 116011094655026) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 17181327410) (lf 3490079) (lf 3490079)))) (node (node (node (lf 882795696851320965) (lf 3309923) (lf 8781415882289246978086) (lf 882795696851320965)) (node (lf 16040419471) (lf 900806796556959774) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465358) (lf 7822320301741961707564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194667) (lf 9003074032256896827400) (lf 7584194667) (lf 7584194667))) (node (node (lf 10671497359) (lf 116561319952468) (lf 140750106329144) (lf 10671497359)) (node (lf 9076653869361651925142) (lf 1144027564714475598) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771093) (lf 9371864826031473524794) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 130854501072908) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972878684850667668) (lf 1008913530189774888) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140200686117047) (lf 7822347312344609701912) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056415) (lf 950360685572194312) (lf 2056415) (lf 2056415)) (node (lf 69826975227967) (lf 1062952876085444628) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1384489) (lf 954870336271843392) (lf 1384489) (lf 1384489)) (node (lf 13893165191) (lf 8855392005370522796062) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 1062965522885083192) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 127556100358206) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740061028098481635332) (lf 3187075) (lf 8707664936990316838954) (lf 9740061028098481635332)) (node (lf 11611218065) (lf 819749699845537836) (lf 11611218065) (lf 11611218065)) (node (lf 53331750412365) (lf 8855446056262632734764) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994217999302828) (lf 11945787404) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3422724115) (lf 819744752580083736) (lf 1044939579771912254) (lf 3422724115)) (node (lf 106115288719513) (lf 6862945483724127797272) (lf 106115288719513) (lf 106115288719513)) (node (lf 974871) (lf 9371846814931498893376) (lf 974871) (lf 974871)) (node (lf 2023655) (lf 846766899428884494) (lf 2023655) (lf 2023655))) (node (node (lf 12550627467) (lf 1080958476085461027) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028280) (lf 8855193846986918133790) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305045) (lf 950363984912433172) (lf 15101305045) (lf 15101305045)) (node (lf 17249067233) (lf 104464611000356) (lf 17249067233) (lf 17249067233))) (node (node (lf 12416524453) (lf 1144024269602144328) (lf 12416524453) (lf 12416524453)) (node (lf 114912455614601) (lf 7822239234749645635624) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 1062965524495695952) (lf 15906676901) (lf 15906676901)) (node (lf 3408193) (lf 6567788577942053109796) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 846777896021721124) (lf 1204357)) (node (lf 15771984011) (lf 1144030864524427348) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 8855392010868080934952) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 127552476479496) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379454313395251101828) (lf 107212585435160) (lf 1153051258388316202) (lf 7379454313395251101828)) (node (lf 3825623061) (lf 900822189719748666) (lf 3825623061) (lf 3825623061)) (node (lf 132505178579145) (lf 8265042165009354391606) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 1098969576328445964) (lf 1974385) (lf 1974385))) (node (node (lf 3691192343) (lf 774708756708950046) (lf 1153051259730493502) (lf 3691192343)) (node (lf 138001260109995) (lf 7600878297068635340824) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 9371864833728054919240) (lf 6510288969) (lf 6510288969)) (node (lf 17248755897) (lf 6789140490831622602772) (lf 17248755897) (lf 17248755897))) (node (node (lf 999903581552459918) (lf 1080971125167358006) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1614019) (lf 7084387480700872769566) (lf 1614019) (lf 1614019)) (node (lf 141302345441489) (lf 15973638254) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293453) (lf 107763548586026) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 8707745998485074772004) (lf 4630585349)) (node (lf 1062952877763674276) (lf 900803498022076440) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960629957) (lf 8264979109117012951084) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742763) (lf 9002839845076273135624) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797121270128132100) (lf 107214867136570) (lf 9002866889763781591090) (lf 9887797121270128132100)) (node (lf 105015777091763) (lf 954873081829687368) (lf 105015777091763) (lf 105015777091763)) (node (lf 942163) (lf 7600923351756606799930) (lf 942163) (lf 942163)) (node (lf 16175177961) (lf 882806686598234124) (lf 16175177961) (lf 16175177961))) (node (node (lf 10330573028832560988180) (lf 1008913529518686238) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823350956087) (lf 7822284261949826400280) (lf 69823350956087) (lf 69823350956087)) (node (lf 680011) (lf 9372026965513663807564) (lf 680011) (lf 680011)) (node (lf 17114816699) (lf 7010564470111323176980) (lf 17114816699) (lf 17114816699))) (node (node (lf 8412490009117514285188) (lf 1080966176089964602) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7822338331541218279556) (lf 8265042151815214858270) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 1004407182454145074) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 127555697705016) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 8707691956389057855526) (lf 9597689991)) (node (lf 1071961176328683662) (lf 1008893187614048286) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912858300559) (lf 7600977387255553949740) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722466349) (lf 9932275724) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124955787) (lf 131951059927075) (lf 8707746009480191049784) (lf 113810124955787)) (node (lf 1515577) (lf 1080987065535823968) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 9371873833230728282170) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852564565) (lf 140750642249740) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 878301994438541356) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 8265096191712208519192) (lf 12819325111) (lf 12819325111)) (node (lf 1728667) (lf 116010422517772) (lf 1728667) (lf 1728667)) (node (lf 14093884494345342271550) (lf 8707745989688981749780) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 31338833174537) (lf 1080971125838446656) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120437257) (lf 6715389554328785485864) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 104466221785150) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 17181425726) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205152083657170948) (lf 3416479) (lf 7231952432688632627242) (lf 9740205152083657170948)) (node (lf 16174817449) (lf 918828891647868972) (lf 16174817449) (lf 16174817449)) (node (lf 62128917192783) (lf 7379535399074901999670) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 13959299084) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013756563) (lf 878304192119652376) (lf 140750240579646) (lf 12013756563)) (node (lf 12416639129) (lf 8855193843688383250456) (lf 12416639129) (lf 12416639129)) (node (lf 2023641) (lf 8855355995265201438784) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 8707691943194918322190) (lf 17114783975) (lf 17114783975))) (node (node (lf 14765211796) (lf 1144008874291871788) (lf 14765211796) (lf 14765211796)) (node (lf 21475369016) (lf 7084324430306089467934) (lf 21475369016) (lf 21475369016)) (node (lf 1810645) (lf 140752454844436) (lf 1810645) (lf 1810645)) (node (lf 17248952513) (lf 129753378816036) (lf 17248952513) (lf 17248952513))) (node (node (lf 128105521160357) (lf 1008918477656555596) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906181) (lf 7084387486198430908456) (lf 128107668906181) (lf 128107668906181)) (node (lf 9003074085041038983332) (lf 140753864646772) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522881) (lf 8707610890496253411364) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 8781478931584518651940) (lf 1204359)) (node (lf 59926403964965) (lf 1080987063388209219) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 6863008545114027376684) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 846766899026231304) (lf 16175145191) (lf 16175145191))) (node (node (lf 1006739467) (lf 92368640958504) (lf 7231952437086679138354) (lf 1006739467)) (node (lf 7852154901) (lf 1008908580776837178) (lf 7852154901) (lf 7852154901)) (node (lf 132505178579089) (lf 7822338321638029361206) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722695761) (lf 855777391849848844) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893319) (lf 837759151492251678) (lf 1153051260133146692) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 9371765728147973521432) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368585) (lf 9371873840927309676616) (lf 14564368585) (lf 14564368585)) (node (lf 1153056760913395896) (lf 8707601874500905631764) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 319523) (lf 878307492936286266) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 8264979101420431556638) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564909264) (lf 950357388916310052) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326223) (lf 134151828045866) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 8781713118765142343716) (lf 4630683653)) (node (lf 1958059) (lf 1008889889079164952) (lf 1958059) (lf 1958059)) (node (lf 1062970472298815690) (lf 7527136367765052981292) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906726091) (lf 936852085713534984) (lf 15906726091) (lf 15906726091))) (node (node (lf 1215988393071165446) (lf 109960827043907) (lf 1153035865762168882) (lf 1215988393071165446)) (node (lf 105015777091751) (lf 927853683088670796) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 9371810782835944980538) (lf 1990867) (lf 1990867)) (node (lf 16175145169) (lf 1071957873766367244) (lf 16175145169) (lf 16175145169))) (node (node (lf 84122774184073) (lf 1144021518340046878) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705567) (lf 7527172385566955733016) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007643) (lf 9372026966613175435342) (lf 1007643) (lf 1007643)) (node (lf 1711434936395595868) (lf 1153019371074240532) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 88859811120682653817520134) (lf 1144021520219095098) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 8265060166213724373022) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1098994319501459506) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 12752224318) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134610055) (lf 3375473) (lf 882808892198256678) (lf 10134610055)) (node (lf 1974445) (lf 837761899331797032) (lf 1974445) (lf 1974445)) (node (lf 131405532684431) (lf 9371864818334892130348) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307900154029) (lf 103364025286668) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13892706439) (lf 139647641436227) (lf 8707908139066776682552) (lf 13892706439)) (node (lf 35737953558569) (lf 6346391613663047041048) (lf 35737953558569) (lf 35737953558569)) (node (lf 974937) (lf 8855446063959214129210) (lf 974937) (lf 974937)) (node (lf 16443547861) (lf 1099008059235991564) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302683) (lf 878307491996762156) (lf 1302683) (lf 1302683)) (node (lf 17114325179) (lf 9371954879332323426328) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956932425629850) (lf 129756532932620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358887615) (lf 9003074038853966594068) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 57728185999397) (lf 927851485340483656) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877828) (lf 7527046293573482151976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 129757338894444) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 130855843250256) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110511187370119) (lf 3539325) (lf 1153022671085568042) (lf 110511187370119)) (node (lf 1466419) (lf 1080958478233501740) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 8264979114614571089974) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 16375513100) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1677893637) (lf 918841536568459288) (lf 1044949475376562256) (lf 1677893637)) (node (lf 1531963) (lf 7084324427007554584600) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 8855365002464456196160) (lf 1728663) (lf 1728663)) (node (lf 16577896681) (lf 1153051256509267982) (lf 16577896681) (lf 16577896681))) (node (node (lf 14765490324) (lf 864791194952532022) (lf 14765490324) (lf 14765490324)) (node (lf 12953575609) (lf 7822194193255813709854) (lf 12953575609) (lf 12953575609)) (node (lf 1040479) (lf 14161362986) (lf 1040479) (lf 1040479)) (node (lf 3252619) (lf 93469628776486) (lf 3252619) (lf 3252619))) (node (node (lf 15637749897) (lf 1080976073842098252) (lf 15637749897) (lf 15637749897)) (node (lf 128107668906121) (lf 8264979106917989695528) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 801715503818178568) (lf 16040927463) (lf 16040927463)) (node (lf 3227973) (lf 7010528450110397169700) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3424585) (lf 846774597486788644) (lf 90119)) (node (lf 10994736881380117200906) (lf 1144027565989544014) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443769480) (lf 8855301938875533361192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 8707529810309797806088) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187370117) (lf 3473791) (lf 140750106214442) (lf 110511187370117)) (node (lf 133602945163411) (lf 918834389206007862) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858316945) (lf 7600923349557583544374) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194319) (lf 855774093314916364) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268876933) (lf 1008913529116033048) (lf 140753461805166) (lf 10268876933)) (node (lf 105016045559979) (lf 8264916047727113371672) (lf 105016045559979) (lf 105016045559979)) (node (lf 1630359) (lf 8855446067257749012544) (lf 1630359) (lf 1630359)) (node (lf 17248985321) (lf 12617678868) (lf 17248985321) (lf 17248985321))) (node (node (lf 10551960982613777399822) (lf 954863187500105782) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17248559293) (lf 7084369466302363254814) (lf 17248559293) (lf 17248559293)) (node (lf 1826975) (lf 14161526846) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 127554489745446) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3424597) (lf 1044938478649671716) (lf 1597579)) (node (lf 12684992683) (lf 1144046259834699888) (lf 12684992683) (lf 12684992683)) (node (lf 100344827939109294114947140) (lf 7822239236948668891180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241449) (lf 6789203534629336137736) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624270987) (lf 107213927612460) (lf 1153022671622438962) (lf 13624270987)) (node (lf 1387172460663029796) (lf 927847086018904128) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 8855446076609906966728) (lf 8855392018564662329398) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1657386792527921232) (lf 828760191729549324) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12282224791) (lf 900827138461597726) (lf 1153055658985029712) (lf 12282224791)) (node (lf 12953559213) (lf 7822257240352062128152) (lf 12953559213) (lf 12953559213)) (node (lf 15101272217) (lf 9371954905720602493000) (lf 15101272217) (lf 15101272217)) (node (lf 1040507) (lf 6789167512429386874900) (lf 1040507) (lf 1040507))) (node (node (lf 1400995) (lf 927843783054745658) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 7600923336363444011038) (lf 125907840344261) (lf 125907840344261)) (node (lf 876611) (lf 140751649685542) (lf 876611) (lf 876611)) (node (lf 3359007) (lf 114361155321906) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 846770199574429734) (lf 11074183301)) (node (lf 1958079) (lf 819742003264143390) (lf 1958079) (lf 1958079)) (node (lf 43435743043599) (lf 9371810775139363586092) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 7674728314962298044424) (lf 15772246187) (lf 15772246187))) (node (node (lf 87420906365063) (lf 116557896908835) (lf 882808893406216248) (lf 87420906365063)) (node (lf 135802505322663) (lf 954876380364570702) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762089264516544363790356) (lf 9371846811632964010042) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 114361826410508) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007049) (lf 864783498371137576) (lf 119309428007049) (lf 119309428007049)) (node (lf 140200686117051) (lf 7822338305145354944536) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056413) (lf 950340894362599432) (lf 2056413) (lf 2056413)) (node (lf 208914994790492) (lf 9002839851673342902292) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 15503646887) (lf 927847087293972544) (lf 15503646887) (lf 15503646887)) (node (lf 15503794375) (lf 8855364983772758523934) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 950367285863284792) (lf 1990819) (lf 1990819)) (node (lf 3244331) (lf 15973449838) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3506545) (lf 1153051258119880742) (lf 1122313)) (node (lf 1974465) (lf 1008898685172187176) (lf 1974465) (lf 1974465)) (node (lf 8781650092016033906830) (lf 8265096202707324796972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855504637150434525356) (lf 11006148620) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14026940559) (lf 774708756306296856) (lf 1153051259327840312) (lf 14026940559)) (node (lf 3825541145) (lf 8855148807692109463576) (lf 3825541145) (lf 3825541145)) (node (lf 778263) (lf 7822320312737077985344) (lf 778263) (lf 778263)) (node (lf 8523800631) (lf 90169483231246) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579275) (lf 954870334929666092) (lf 10671579275) (lf 10671579275)) (node (lf 17114325151) (lf 7379454321087469649950) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 950349691261059092) (lf 6241820749) (lf 6241820749)) (node (lf 9445881518900173848766) (lf 97867541135396) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11342766217) (lf 1080973869248479267) (lf 11342766217) (lf 11342766217)) (node (lf 128106595147973) (lf 9371720700947792756776) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 950373883738456132) (lf 15638241445) (lf 15638241445)) (node (lf 3522875) (lf 134156257230956) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 8707664933691781955620) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 1008922871206674499) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291179273090748661770) (lf 8855355982071061905448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908841) (lf 12617580552) (lf 1908841) (lf 1908841))) (node (node (lf 110512261243017) (lf 107214866432035) (lf 1153035865225297962) (lf 110512261243017)) (node (lf 1089973376418857106) (lf 1080963975791640630) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573265) (lf 9371810780636921724982) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718439) (lf 801731996492808204) (lf 17114718439) (lf 17114718439))) (node (node (lf 954846693886673028) (lf 1144021517937393688) (lf 1153049060707205182) (lf 954846693886673028)) (node (lf 138001394393267) (lf 7084369463003828371480) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288981) (lf 7822338331533634011208) (lf 6510288981) (lf 6510288981)) (node (lf 16443580601) (lf 134150351650836) (lf 16443580601) (lf 16443580601))) (node (node (lf 105014031999119) (lf 1008906378532118582) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 8264961087021922041886) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 15570985064) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178765) (lf 101166478721066) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3424599) (lf 140750106165284) (lf 1089541)) (node (lf 15906218149) (lf 819738704729260056) (lf 15906218149) (lf 15906218149)) (node (lf 130305886871749) (lf 7084387488397454164012) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638012073) (lf 7674674271766769500168) (lf 15638012073) (lf 15638012073))) (node (node (lf 1206988890263601156) (lf 107214598701110) (lf 1071960077353467954) (lf 1206988890263601156)) (node (lf 31339772796967) (lf 1144019868133081152) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609772716176) (lf 9372026953419035902006) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194345) (lf 1098976173398310924) (lf 16175194345) (lf 16175194345))) (node (node (lf 31337759285257) (lf 954852741804097566) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356244511) (lf 7379562404179991855128) (lf 35738356244511) (lf 35738356244511)) (node (lf 761931) (lf 8855392030659290234956) (lf 761931) (lf 761931)) (node (lf 8523833403) (lf 1153014973027663892) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274378863047984037892) (lf 1008908582051905594) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 7527172388865490616350) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 122608164421682) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 12617973816) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 6789203551122010554406) (lf 1006706695)) (node (lf 12819161231) (lf 918821195066474526) (lf 12819161231) (lf 12819161231)) (node (lf 100949364644900102929432590) (lf 8265042159511796252716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194661) (lf 9529573388) (lf 7584194661) (lf 7584194661))) (node (node (lf 113810124972175) (lf 123156242235488) (lf 8707718987882426777656) (lf 113810124972175)) (node (lf 9076626847213796245654) (lf 1008922874427998292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 7822347331036307374138) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 17181409292) (lf 2007157) (lf 2007157))) (node (node (lf 7969822186296669536392) (lf 1080971124227833896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575583) (lf 8265069170114444247064) (lf 12953575583) (lf 12953575583)) (node (lf 1826971) (lf 140751649439752) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529118) (lf 1098981673104474132) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 31338833174565) (lf 1008911880586788928) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486430125394151096454) (lf 9371900839435329765406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 1071979319209607224) (lf 7315726437) (lf 7315726437)) (node (lf 3227955) (lf 129755123646526) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9740205152082650513412) (lf 3219847) (lf 9002812842170206535722) (lf 9740205152082650513412)) (node (lf 16174653609) (lf 837764098355052588) (lf 16174653609) (lf 16174653609)) (node (lf 62127843434573) (lf 9371954890327439704108) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 12348489740) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 878301993096364056) (lf 1062953978281427006) (lf 10403094675)) (node (lf 12953526455) (lf 7084306412609045069848) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038938879508502) (lf 7600977398250670227520) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023607) (lf 8707610878401625505806) (lf 2023607) (lf 2023607))) (node (node (lf 12684845205) (lf 1080958476085649452) (lf 12684845205) (lf 12684845205)) (node (lf 175926223028280) (lf 9371702681051725103134) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305037) (lf 950367283447365652) (lf 15101305037) (lf 15101305037)) (node (lf 17249067201) (lf 107763145932836) (lf 17249067201) (lf 17249067201))) (node (node (lf 11342749833) (lf 927853686511222860) (lf 11342749833) (lf 11342749833)) (node (lf 128106595147913) (lf 8264961092519480180776) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 140752455336016) (lf 16443547845) (lf 16443547845)) (node (lf 3440961) (lf 6789149506826970382372) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 7010591500505180471332) (lf 1335429)) (node (lf 8633913990596238000266) (lf 1144030866671910996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893197963) (lf 9371900844932887904296) (lf 13893197963) (lf 13893197963)) (node (lf 13282128667113555558440) (lf 129751499767816) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793297612932) (lf 89620802043934) (lf 1153055656434892842) (lf 7379454317793297612932)) (node (lf 7852204083) (lf 918836588229263418) (lf 7852204083) (lf 7852204083)) (node (lf 114912724066449) (lf 8855337975369133785142) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946281) (lf 801734195516096524) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691241495) (lf 878296495940796446) (lf 1153055657777070142) (lf 3691241495)) (node (lf 7010609527555859234970) (lf 7822239225953552613400) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510288921) (lf 7822347338732888768584) (lf 6510288921) (lf 6510288921)) (node (lf 15638143161) (lf 846766899831537684) (lf 15638143161) (lf 15638143161))) (node (node (lf 999903581552427150) (lf 1144014371850010678) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1630403) (lf 7379535385880762466334) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191888) (lf 16376389748) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211535) (lf 114360618450986) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 8560226089090658467876) (lf 1409392645)) (node (lf 1400999) (lf 918817896531591192) (lf 1400999) (lf 1400999)) (node (lf 8707854109071898132676) (lf 8855274919476792344620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960491) (lf 1153022668803866632) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 105564056191040) (lf 1153025970157371442) (lf 1171471)) (node (lf 101717107957927) (lf 1008916277358231624) (lf 101717107957927) (lf 101717107957927)) (node (lf 679955) (lf 7822284280641524072506) (lf 679955) (lf 679955)) (node (lf 17248952557) (lf 936849882931986444) (lf 17248952557) (lf 17248952557))) (node (node (lf 84628054252196339615170568) (lf 1080953531370700830) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823350956063) (lf 8265006119719660945432) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007699) (lf 8265096221399022469198) (lf 1007699) (lf 1007699)) (node (lf 16846315707) (lf 7674647256766074994708) (lf 16846315707) (lf 16846315707))) (node (node (lf 1026913085091496068) (lf 1080966172667043898) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412634141899923931268) (lf 8855337962174994251806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 950367285460631602) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 129754720993336) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3342701) (lf 9002839861568947552294) (lf 10134560903)) (node (lf 1417385) (lf 1080950781652107294) (lf 1417385) (lf 1417385)) (node (lf 131405666967751) (lf 7822338316140471222316) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693645) (lf 747678904554258444) (lf 7315693645) (lf 7315693645))) (node (node (lf 13892706443) (lf 131951059927107) (lf 1153029269094957112) (lf 13892706443)) (node (lf 4362543159) (lf 1144037460319125600) (lf 4362543159) (lf 4362543159)) (node (lf 9002984002601856041108) (lf 8265096210403906191418) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958565) (lf 1098992666072973324) (lf 958565) (lf 958565))) (node (node (lf 2080595987) (lf 837764099630121004) (lf 2080595987) (lf 2080595987)) (node (lf 105015911309471) (lf 8855392002071987912728) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056395) (lf 116010825220108) (lf 2056395) (lf 2056395)) (node (lf 115457101795695841518534718) (lf 1153029266679037972) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57728185999399) (lf 1144019869408149568) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 6862963506918730334248) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 116011228954686) (lf 7852630117) (lf 7852630117)) (node (lf 3506485) (lf 129755526299716) (lf 3506485) (lf 3506485)))) (node (node (node (lf 84122371432583) (lf 3441021) (lf 8560118005998136262698) (lf 84122371432583)) (node (lf 16174620817) (lf 927836090902626348) (lf 16174620817) (lf 16174620817)) (node (lf 53331750395977) (lf 7527109351664846848054) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666995278) (lf 15570108428) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7748434236364146507923) (lf 864780748853870616) (lf 936856487249707076) (lf 7748434236364146507923)) (node (lf 12953526425) (lf 9371702677753190219800) (lf 12953526425) (lf 12953526425)) (node (lf 1777815) (lf 9371864829330008408128) (lf 1777815) (lf 1777815)) (node (lf 17114783927) (lf 1153022669206519822) (lf 17114783927) (lf 17114783927))) (node (node (lf 120958896783508) (lf 1144021519279570988) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115691421881) (lf 7379472335485979164702) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810637) (lf 11006533668) (lf 1810637) (lf 1810637)) (node (lf 17248821441) (lf 130852890460196) (lf 17248821441) (lf 17248821441))) (node (node (lf 128104447385737) (lf 1008918479804039244) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 7379535391378320605224) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 140753864745076) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 6567806592340562624548) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 9002839860469435924516) (lf 1335431)) (node (lf 59926403964941) (lf 1080987068958376032) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 7084369473998944649260) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 8707601867903835865096) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885787659) (lf 107213659177000) (lf 7674674294856513683506) (lf 2885787659)) (node (lf 3825508373) (lf 1080966174814896186) (lf 3825508373) (lf 3825508373)) (node (lf 132506252353737) (lf 8855355989767643299894) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992464) (lf 936842186350477324) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282175639) (lf 878304192522305566) (lf 9003056057440805912656) (lf 12282175639)) (node (lf 9224218816401005428890) (lf 7084387477402337886232) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777877) (lf 8265096218100487585864) (lf 1777877) (lf 1777877)) (node (lf 1108019664322756792) (lf 9002749779680795328532) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 352291) (lf 900822190994817082) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 8855274911780210950174) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 950360687451242532) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 17181261866) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 9003074047650059616292) (lf 4630814725)) (node (lf 1564839) (lf 1080947483117223960) (lf 1564839) (lf 1564839)) (node (lf 1062970472097464516) (lf 7600923344060025405484) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726059) (lf 1044938476770623496) (lf 15906726059) (lf 15906726059))) (node (node (lf 1216014781350232070) (lf 109964250185800) (lf 9003074055346641010738) (lf 1216014781350232070)) (node (lf 101717107859607) (lf 954875280852942924) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 7600959380553625829434) (lf 1728659) (lf 1728659)) (node (lf 17248952529) (lf 1098979471933243404) (lf 17248952529) (lf 17248952529))) (node (node (lf 101715094462613) (lf 774711505823563816) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823216672799) (lf 7600959361861928157208) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584825608356753915930) (lf 8855446078252865290324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 208915397509228) (lf 846777894947979284) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10847144912192639614982) (lf 900825489529700416) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302198343) (lf 8855355976573503766558) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 140751649783858) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 13154877508) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3408241) (lf 9002866883166711824422) (lf 13355835527)) (node (lf 1581225) (lf 864783497096069160) (lf 1581225) (lf 1581225)) (node (lf 8781650092566125297862) (lf 7822347323339725979692) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823949) (lf 882786895388639244) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892837519) (lf 139651064135806) (lf 9003056044246666379320) (lf 13892837519)) (node (lf 35737953558553) (lf 7084261376612771282968) (lf 35737953558553) (lf 35737953558553)) (node (lf 729111) (lf 9371954898024021098554) (lf 729111) (lf 729111)) (node (lf 134706416615636) (lf 140753326931980) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1269907) (lf 918828892922937388) (lf 1269907) (lf 1269907)) (node (lf 140200551866527) (lf 9372026936926361485336) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810525) (lf 134154579509260) (lf 1810525) (lf 1810525)) (node (lf 140204310388927) (lf 1153051256911921172) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 57727112224777) (lf 927851487487967304) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 7600833269868454576168) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6778560549) (lf 134154580099188) (lf 6778560549) (lf 6778560549)) (node (lf 3506487) (lf 134154378182736) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110512261111943) (lf 3359103) (lf 936852087995236394) (lf 110512261111943)) (node (lf 3959873587) (lf 1144008873016803372) (lf 3959873587) (lf 3959873587)) (node (lf 12396716465226540220488) (lf 8855274924974350483510) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192058063) (lf 2097164) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5704458261) (lf 927848735823216664) (lf 1062963873886077008) (lf 5704458261)) (node (lf 34638576115755) (lf 7379472332187444281368) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827015) (lf 9371873836529263165504) (lf 1827015) (lf 1827015)) (node (lf 16577896633) (lf 90169885884436) (lf 16577896633) (lf 16577896633))) (node (node (lf 1302559) (lf 878307492667850806) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 8264916051025648255006) (lf 141300197744825) (lf 141300197744825)) (node (lf 778271) (lf 14161428530) (lf 778271) (lf 778271)) (node (lf 3293443) (lf 101166210285606) (lf 3293443) (lf 3293443))) (node (node (lf 128105521160329) (lf 1144026468625399884) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 9371783751342576058408) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 828737101985054728) (lf 16577798375) (lf 16577798375)) (node (lf 3293509) (lf 8781415881189735350308) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 548871) (lf 3457353) (lf 7010564478907416199204) (lf 548871)) (node (lf 12550774955) (lf 1144027568137027662) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443753096) (lf 9371810772940340330536) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 1153002877594271752) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261111941) (lf 3506559) (lf 8707718980185845383210) (lf 110512261111941)) (node (lf 837769598262853778) (lf 927841588460765238) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085573321) (lf 7822284278442500816950) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485263) (lf 1071946878649925644) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14295441557) (lf 1080953530968047640) (lf 140753864458356) (lf 14295441557)) (node (lf 138001528627387) (lf 8855211858086892765208) (lf 138001528627387) (lf 138001528627387)) (node (lf 2023575) (lf 9371954901322555981888) (lf 2023575) (lf 2023575)) (node (lf 17248985305) (lf 104463537258516) (lf 17248985305) (lf 17248985305))) (node (node (lf 10551960982613777367054) (lf 954870335600754742) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17248559289) (lf 7379517371482252951582) (lf 17248559289) (lf 17248559289)) (node (lf 1843297) (lf 14966833214) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 129753513033766) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3473749) (lf 1062952877159186468) (lf 1335443)) (node (lf 103915460059301) (lf 711652313672171544) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947084) (lf 8264961094718503436332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108474212521) (lf 8560090965708674318344) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476885643) (lf 100065222246435) (lf 855787295239290930) (lf 11476885643)) (node (lf 1387172460663029780) (lf 954868683783176256) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 8855378520966094717072) (lf 9371900852629469298742) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192107241) (lf 882803388063301644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159239) (lf 918823944785068062) (lf 1153051262549065832) (lf 12282159239)) (node (lf 105565801365676) (lf 8264979098121896673304) (lf 105565801365676) (lf 105565801365676)) (node (lf 1777865) (lf 9372026963314640552008) (lf 1777865) (lf 1777865)) (node (lf 1007731) (lf 846770198366470164) (lf 1007731) (lf 1007731))) (node (node (lf 1466531) (lf 927848738104918074) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 7822284265248361283614) (lf 112713432342661) (lf 112713432342661)) (node (lf 942147) (lf 140752455024682) (lf 942147) (lf 942147)) (node (lf 3408159) (lf 129754318340146) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 7231889380094826070054) (lf 13221666949)) (node (lf 1958031) (lf 837756401773658142) (lf 1958031) (lf 1958031)) (node (lf 100949364644900102929465414) (lf 7527172396562072010796) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 8560226073697495678984) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956871) (lf 116559172468820) (lf 1062952878501363768) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 1008919575893114958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 7822338323837052616762) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 127555966140428) (lf 16577880243) (lf 16577880243))) (node (node (lf 828746454143238280) (lf 918841537642201128) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575607) (lf 8855355973274968883224) (lf 12953575607) (lf 12953575607)) (node (lf 1810587) (lf 14161084424) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 1153022669609173012) (lf 2089087) (lf 2089087))) (node (node (lf 127005875298439) (lf 927848738507571264) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490512007) (lf 9371873817837565493278) (lf 13490512007) (lf 13490512007)) (node (lf 1597603) (lf 1044951124375568440) (lf 1597603) (lf 1597603)) (node (lf 3326251) (lf 16376103028) (lf 3326251) (lf 3326251)))) (node (node (node (lf 22541666164743) (lf 3252619) (lf 6789203553321033809962) (lf 22541666164743)) (node (lf 1974417) (lf 1080956279210246184) (lf 1974417) (lf 1974417)) (node (lf 1712209) (lf 8855392013067104190508) (lf 1712209) (lf 1712209)) (node (lf 1080994218401956012) (lf 11140382732) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14026940553) (lf 774702703288090648) (lf 1153052358839484472) (lf 14026940553)) (node (lf 35737953443865) (lf 6346436649659320827928) (lf 35737953443865) (lf 35737953443865)) (node (lf 974919) (lf 8265042170506912530496) (lf 974919) (lf 974919)) (node (lf 2023667) (lf 129751902421006) (lf 2023667) (lf 2023667))) (node (node (lf 12550660251) (lf 1008900885470511148) (lf 12550660251) (lf 12550660251)) (node (lf 9371810785588751548574) (lf 7822176178857304195102) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 761941) (lf 950350790772703252) (lf 761941) (lf 761941)) (node (lf 9408965512754617893054) (lf 101166076067876) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15637749927) (lf 1080973869248479299) (lf 15637749927) (lf 15637749927)) (node (lf 110514274869385) (lf 6863008542915004121128) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 1062965523690389572) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 17181802604) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 9002812838871671652388) (lf 1106053)) (node (lf 12550758539) (lf 1008922877850550356) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 7822347321140702724136) (lf 13893214411) (lf 13893214411)) (node (lf 62129453998121) (lf 104462731952136) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 6198790635083801870468) (lf 89620399390744) (lf 8781713122063677227050) (lf 6198790635083801870468)) (node (lf 8929061901273685835922) (lf 1144014370574942262) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595473) (lf 7527172402059630149686) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718415) (lf 828753594659684364) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237015) (lf 756694358199435294) (lf 8781713133058793504830) (lf 1237015)) (node (lf 103916399583387) (lf 7379517368183718068248) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385289) (lf 8265060189303468556360) (lf 5973385289) (lf 5973385289)) (node (lf 16443449529) (lf 17181081620) (lf 16443449529) (lf 16443449529))) (node (node (lf 999886538786652302) (lf 1008913531129298998) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 8855256897381701435422) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 15839420524) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195149) (lf 12617859114) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3490135) (lf 8707718976887310499876) (lf 872488965)) (node (lf 15906349229) (lf 837753103238774808) (lf 15906349229) (lf 15906349229)) (node (lf 130306155323589) (lf 7379535393577343860780) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 8707691939896383438856) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1207006482449645572) (lf 102265521307706) (lf 1098981675117740082) (lf 1207006482449645572)) (node (lf 34638307680295) (lf 918844284810657864) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 7379562422871689527354) (lf 696403) (lf 696403)) (node (lf 17248952559) (lf 140749434142732) (lf 17248952559) (lf 17248952559))) (node (node (lf 10330428896601853558792) (lf 954870333990141982) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823350956091) (lf 7527136356769936703512) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007709) (lf 9371900864724097204300) (lf 1007709) (lf 1007709)) (node (lf 17114816755) (lf 6789203541226405904404) (lf 17114816755) (lf 17114816755))) (node (node (lf 774711505958748292) (lf 1008913531397734458) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 117111747289221) (lf 7600959365160463040542) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 855781791305809970) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 104465953177656) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 8560090982201348735014) (lf 2617319431)) (node (lf 16040386703) (lf 927828394321231902) (lf 16040386703) (lf 16040386703)) (node (lf 114912858300615) (lf 8855337969871575646252) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194637) (lf 828740400519954444) (lf 7584194637) (lf 7584194637))) (node (node (lf 13892722831) (lf 123154966773827) (lf 1153025970560024632) (lf 13892722831)) (node (lf 9076653869361651826838) (lf 1080980468466057300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 8265069188806141919290) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679253) (lf 1062953972912341004) (lf 7852679253) (lf 7852679253))) (node (node (lf 972878684850667656) (lf 1144021519011135528) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114341567) (lf 8855364980474223640600) (lf 17114341567) (lf 17114341567)) (node (lf 1728715) (lf 116008409006092) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 140750106034196) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 22542605918217) (lf 1008913531800387648) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 8855446048566051340318) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 1098994319904112696) (lf 7852597349) (lf 7852597349)) (node (lf 3375413) (lf 130854635290686) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869319544422404) (lf 3375485) (lf 1153019372550635562) (lf 79791760605869319544422404)) (node (lf 16174653585) (lf 864785696119324716) (lf 16174653585) (lf 16174653585)) (node (lf 53331750412361) (lf 9372026947921477763116) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856929871) (lf 1540108) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013707411) (lf 837753097467224088) (lf 1071961177536184382) (lf 12013707411)) (node (lf 101717107875993) (lf 7822176175558769311768) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777875) (lf 7822338327135587500096) (lf 1777875) (lf 1777875)) (node (lf 17114783987) (lf 6789167509130851991566) (lf 17114783987) (lf 17114783987))) (node (node (lf 14832607381) (lf 1080971124496269356) (lf 14832607381) (lf 14832607381)) (node (lf 21475369022) (lf 6715389548831227346974) (lf 21475369022) (lf 21475369022)) (node (lf 1843421) (lf 1044951121959649300) (lf 1843421) (lf 1843421)) (node (lf 141304358904001) (lf 114360215797796) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15637749925) (lf 954875282128011340) (lf 15637749925) (lf 15637749925)) (node (lf 128107132035269) (lf 8855256902879259574312) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 1099008065611399276) (lf 16443547813) (lf 16443547813)) (node (lf 3473729) (lf 846768000416923684) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 7674674287159932289060) (lf 1597573)) (node (lf 1417261) (lf 1080987063388209187) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 8855446054063609479208) (lf 15772246155) (lf 15772246155)) (node (lf 13282160193960348811304) (lf 17180983304) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7379454317793767399558) (lf 86871082819614) (lf 846777896961245234) (lf 7379454317793767399558)) (node (lf 3422855189) (lf 927843787484020794) (lf 3422855189) (lf 3422855189)) (node (lf 132506252353741) (lf 9371846809433940754486) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946257) (lf 828755793682972684) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893331) (lf 819744752982736926) (lf 1153035866970128452) (lf 10268893331)) (node (lf 9224227824150620029098) (lf 8264961083723387158552) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973286937) (lf 8265069196502723313736) (lf 5973286937) (lf 5973286937)) (node (lf 1153056760913527000) (lf 7010501419716539875348) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 8191210140077751713934) (lf 1144021519950659638) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 7527109338470707314718) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 2097363) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244303) (lf 127554758180906) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 1153035864822644772) (lf 2483134469)) (node (lf 1564843) (lf 927825095786348568) (lf 1564843) (lf 1564843)) (node (lf 990906280989769924) (lf 9371783753541599313964) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040960235) (lf 855787292420718600) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789794827) (lf 105562780491840) (lf 8707746006181656166450) (lf 43432789794827)) (node (lf 101717107957911) (lf 1080973871396290632) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 8265006138411358617658) (lf 1745107) (lf 1745107)) (node (lf 16175177937) (lf 1044936275599491084) (lf 16175177937) (lf 16175177937))) (node (node (lf 10330573028832560988168) (lf 1080971123556745246) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638576148511) (lf 8855301930079440338968) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007691) (lf 8855392031758801862734) (lf 1007691) (lf 1007691)) (node (lf 16846250171) (lf 8707664924895688933396) (lf 16846250171) (lf 16846250171))) (node (node (lf 1026915284114751620) (lf 1080971125435793466) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 9371846796239801221150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 1044951123972915250) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 134152767569976) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3211631) (lf 1153022670817132582) (lf 11208302727)) (node (lf 1581229) (lf 1144001176435408926) (lf 1581229) (lf 1581229)) (node (lf 114912858267791) (lf 8265060173910305767468) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315497005) (lf 801722100888010764) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671480967) (lf 131954482741360) (lf 8560226100085774745656) (lf 10671480967)) (node (lf 3825655849) (lf 1144046256412147824) (lf 3825655849) (lf 3825655849)) (node (lf 9003002017000365523092) (lf 8855392020763685584954) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958549) (lf 140751447654412) (lf 958549) (lf 958549))) (node (node (lf 2080595979) (lf 878304193461829676) (lf 2080595979) (lf 2080595979)) (node (lf 140200551866551) (lf 9371900836136794882072) (lf 140200551866551) (lf 140200551866551)) (node (lf 1663131) (lf 116011630624780) (lf 1663131) (lf 1663131)) (node (lf 141304358985967) (lf 1153035863748902932) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 57727112241161) (lf 1144021520621748288) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 7084324435803647606824) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 129754989428819) (lf 7315693637) (lf 7315693637)) (node (lf 3522869) (lf 127557308317776) (lf 3522869) (lf 3522869)))) (node (node (node (lf 110510650499207) (lf 3473789) (lf 8707691958588081111082) (lf 110510650499207)) (node (lf 16174817425) (lf 954857688666898476) (lf 16174817425) (lf 16174817425)) (node (lf 62127843418185) (lf 7600896327959819272246) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 15838576652) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220629) (lf 878307490654584856) (lf 1044942878306795588) (lf 1220629)) (node (lf 12416524441) (lf 6715389545532692463640) (lf 12416524441) (lf 12416524441)) (node (lf 1728711) (lf 7822347334334842257472) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 140750105985038) (lf 16577781943) (lf 16577781943))) (node (node (lf 14765490330) (lf 837769597188259894) (lf 14765490330) (lf 14765490330)) (node (lf 12953575613) (lf 7527046288075924013086) (lf 12953575613) (lf 12953575613)) (node (lf 794719) (lf 14161313828) (lf 794719) (lf 794719)) (node (lf 1157564758318907584) (lf 134151425392676) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 12416524425) (lf 1080976068271767587) (lf 12416524425) (lf 12416524425)) (node (lf 128107668971721) (lf 7527109343968265453608) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 666607512983797768) (lf 7047274535) (lf 7047274535)) (node (lf 3178821) (lf 6789167521225479897124) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1153022670682914852) (lf 1597575)) (node (lf 59926403915789) (lf 1144037461594194016) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 7379517379178834346028) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257833) (lf 6567788562548890320904) (lf 15638257833) (lf 15638257833))) (node (node (lf 5033271307) (lf 94567664025635) (lf 8560118010396182773810) (lf 5033271307)) (node (lf 7852204069) (lf 1144016569598197818) (lf 7852204069) (lf 7852204069)) (node (lf 123709085524113) (lf 9371864823832450269238) (lf 123709085524113) (lf 123709085524113)) (node (lf 1657386792662171752) (lf 1071950177184858124) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10671546515) (lf 864780749256523806) (lf 1153049061915164752) (lf 10671546515)) (node (lf 9224227823600260169882) (lf 7379535382582227583000) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368537) (lf 8855392028460266979400) (lf 14564368537) (lf 14564368537)) (node (lf 1153056760108089528) (lf 1153011674492731412) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 417827) (lf 900827140340645946) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 9371783745845017919518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 1098994318561935396) (lf 876645) (lf 876645)) (node (lf 3408153) (lf 101167015591986) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 1153051257985663012) (lf 10000343173)) (node (lf 1368207) (lf 1143997877900525592) (lf 1368207) (lf 1368207)) (node (lf 1062970472298815684) (lf 7822284272944942678060) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16846282987) (lf 140750105935880) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365067) (lf 112159850332227) (lf 1153051258925187122) (lf 87420906365067)) (node (lf 135802102669479) (lf 1008918476381487180) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 7822320309438543102010) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 140749836845068) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 101715094462601) (lf 878296496611885096) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691405495) (lf 8265042148516679974936) (lf 106115691405495) (lf 106115691405495)) (node (lf 1827037) (lf 9371954912317672259668) (lf 1827037) (lf 1827037)) (node (lf 208915397509212) (lf 7010591491709087449108) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 12282306727) (lf 900827140743299136) (lf 12282306727) (lf 12282306727)) (node (lf 6912811079) (lf 9371864810638310735902) (lf 6912811079) (lf 6912811079)) (node (lf 1925315) (lf 140752455090226) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 13960183888) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3441009) (lf 8560226090190170095654) (lf 11208417415)) (node (lf 1384593) (lf 918826692624613416) (lf 1384593) (lf 1384593)) (node (lf 8191291231262545068174) (lf 8265069181109560524844) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307497500845) (lf 1062930883167813644) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7600770206283894702214) (lf 734173610880778264) (lf 1153049060304551992) (lf 7600770206283894702214)) (node (lf 31339772715033) (lf 7379409281792660979736) (lf 31339772715033) (lf 31339772715033)) (node (lf 680007) (lf 9372026955618059157562) (lf 680007) (lf 680007)) (node (lf 2023543) (lf 1099009158747635724) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 918841537910636588) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 6346436652957855711262) (lf 12819292319) (lf 12819292319)) (node (lf 6510321749) (lf 17181597708) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106334) (lf 1153055654958497812) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57728185999369) (lf 954873085252239432) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527523827993837576) (lf 7822194198753371848744) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906709733) (lf 1098994320306765886) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 129757942218856) (lf 3359035) (lf 3359035)))) (node (node (node (lf 84122371432581) (lf 3383707) (lf 1044938479052324906) (lf 84122371432581)) (node (lf 92487031319406406267060242) (lf 837769595913191478) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 114912858317001) (lf 9371783759039157452854) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194343) (lf 801730896981164044) (lf 16175194343) (lf 16175194343))) (node (node (lf 5704425477) (lf 954852741401444376) (lf 140751448539216) (lf 5704425477)) (node (lf 11585104751532957909018) (lf 7527046284777389129752) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023647) (lf 8265096213702441074752) (lf 2023647) (lf 2023647)) (node (lf 17249001705) (lf 93468420816916) (lf 17249001705) (lf 17249001705))) (node (node (lf 34636696870927) (lf 918841538581725238) (lf 34636696870927) (lf 34636696870927)) (node (lf 17248559295) (lf 8855211861385427648542) (lf 17248559295) (lf 17248559295)) (node (lf 1843423) (lf 1540179) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 12617826342) (lf 3350935) (lf 3350935))) (node (node (lf 8560118005452542083208) (lf 954876383787122766) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7969930299079227113608) (lf 7527136365566029725736) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 103363219914760) (lf 15638257863) (lf 15638257863)) (node (lf 3342661) (lf 9002776810074652622884) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548875) (lf 3490121) (lf 7674647265562168016932) (lf 548875)) (node (lf 11611234443) (lf 1008922871206674467) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 8265042157312772997160) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 93467615510536) (lf 15503777959) (lf 15503777959))) (node (node (lf 92919001391241) (lf 3539327) (lf 7674728333653995716650) (lf 92919001391241)) (node (lf 1089973376620322978) (lf 954863186225037366) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858284177) (lf 8265006136212335362102) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114718443) (lf 1098968476816801804) (lf 17114718443) (lf 17114718443))) (node (node (lf 117108257235077) (lf 1080971123154092056) (lf 1153035866567475262) (lf 117108257235077)) (node (lf 103916399648939) (lf 9371720692151699734552) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002143725928598) (lf 9372026958916594040896) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248985273) (lf 114359142055956) (lf 17248985273) (lf 17248985273))) (node (node (lf 86441664369572064459407374) (lf 1008906378532012067) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1153027620231151800) (lf 7527091324072197799966) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738600517712) (lf 14161576004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 17181229094) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3490133) (lf 1071960076413943844) (lf 1597587)) (node (lf 130304812884139) (lf 756688309945958424) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912724082885) (lf 8855256905078282829868) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145161) (lf 8707664918298619166728) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624500363) (lf 100066498052150) (lf 1044938479589195826) (lf 13624500363)) (node (lf 1387172460662915092) (lf 1008911879311720512) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 8855446076609906966672) (lf 8855446061760190873654) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194349) (lf 1044932977064558604) (lf 16175194349) (lf 16175194349))) (node (node (lf 6715326495144419672198) (lf 918841536971112478) (lf 1153052362329145452) (lf 6715326495144419672198)) (node (lf 1564735) (lf 8855274908481676066840) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 7822347340931912024140) (lf 14564270233) (lf 14564270233)) (node (lf 1007723) (lf 7231889370199221420052) (lf 1007723) (lf 1007723))) (node (node (lf 1351717) (lf 954865386523361338) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 8855301933377975222302) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 950360688390766642) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 134152364916786) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3228003) (lf 7674611237864660615206) (lf 13221798021)) (node (lf 16040419495) (lf 864777999537930270) (lf 16040419495) (lf 16040419495)) (node (lf 100948774286038799349235726) (lf 7600959372857044434988) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 8707908112678497615880) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431687) (lf 116557896908867) (lf 1098981675520393272) (lf 113809185431687)) (node (lf 9076653869361651925158) (lf 1080977169931173966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726246480931749908) (lf 8265060181606887161914) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16846315699) (lf 129754989428748) (lf 16846315699) (lf 16846315699))) (node (node (lf 972861642219094152) (lf 954870334661230632) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691372703) (lf 9371864807339775852568) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827027) (lf 950357387037261832) (lf 1827027) (lf 1827027)) (node (lf 69827243728959) (lf 855787293226024980) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 8486322021408760414342) (lf 954868685058244672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503843527) (lf 8265096195010743402526) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 1062950674377629752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 2097340) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 846774597889441834) (lf 40134926082057)) (node (lf 12953428137) (lf 1144006673993547816) (lf 12953428137) (lf 12953428137)) (node (lf 44535523156041) (lf 9371900847131911159852) (lf 44535523156041) (lf 44535523156041)) (node (lf 1067481769849749676) (lf 11408850956) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114358941237384) (lf 878296495538143256) (lf 1153055657374416952) (lf 114358941237384)) (node (lf 106115288719529) (lf 6715371531134182948888) (lf 106115288719529) (lf 106115288719529)) (node (lf 581655) (lf 8855337980866691924032) (lf 581655) (lf 581655)) (node (lf 2089207) (lf 6789140487533087719438) (lf 2089207) (lf 2089207))) (node (node (lf 12550627475) (lf 1008913530458210348) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 8264898036627138740254) (lf 1581121) (lf 1581121)) (node (lf 761933) (lf 950360686377500692) (lf 761933) (lf 761933)) (node (lf 17249067249) (lf 12617809956) (lf 17249067249) (lf 17249067249))) (node (node (lf 128104447402121) (lf 1080973874818842696) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 7084369471799921393704) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 140751649931332) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 17181868148) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1153019372147982372) (lf 1138821)) (node (lf 15772115115) (lf 1080980471888609364) (lf 15772115115) (lf 15772115115)) (node (lf 15772262603) (lf 8265096200508301541416) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040712) (lf 114358336749576) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7379382255801213173892) (lf 83572547936280) (lf 9003074050948594499626) (lf 7379382255801213173892)) (node (lf 3825623077) (lf 864793392700719162) (lf 3825623077) (lf 3825623077)) (node (lf 123709085556937) (lf 7600959378354602573878) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762366017742) (lf 103365233393676) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080579607) (lf 878294296917508126) (lf 9003074061943710777406) (lf 2080579607)) (node (lf 138001394393259) (lf 7527091320773662916632) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973385241) (lf 8855355999663247949896) (lf 5973385241) (lf 5973385241)) (node (lf 17248886969) (lf 6567779561946705330196) (lf 17248886969) (lf 17248886969))) (node (node (lf 999903581552459926) (lf 1080963977066709046) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 9371765731446508404766) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 15839518828) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244301) (lf 104465013653546) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1153025969217847332) (lf 1409359877)) (node (lf 130304812884133) (lf 864774701003046936) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960662733) (lf 7822257251347178405932) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976939) (lf 8781478916191355863048) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270128132100) (lf 102264245608506) (lf 140750106279986) (lf 9887797121270128132100)) (node (lf 93696104730989123407855638) (lf 927851484065415240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680003) (lf 7527136375461634375738) (lf 680003) (lf 680003)) (node (lf 141303419347177) (lf 103366441500684) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330573011789929414664) (lf 1008895937332641822) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356211743) (lf 7600923333064909127704) (lf 35738356211743) (lf 35738356211743)) (node (lf 761883) (lf 8855446073854818779212) (lf 761883) (lf 761883)) (node (lf 17114816747) (lf 846774596413046804) (lf 17114816747) (lf 17114816747))) (node (node (lf 1026915284316102818) (lf 1080966172666970147) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8412670172896167502018) (lf 7822320294045380313118) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 950363986925699122) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 114361557975096) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617368583) (lf 3309929) (lf 7674674288259443916838) (lf 2617368583)) (node (lf 16040583311) (lf 954849992085504030) (lf 16040583311) (lf 16040583311)) (node (lf 131405666967755) (lf 9371846803936382615596) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584194605) (lf 103363622584332) (lf 7584194605) (lf 7584194605))) (node (node (lf 10671480971) (lf 123158389719136) (lf 8560172056890246201400) (lf 10671480971)) (node (lf 9076653868811560468630) (lf 1144030863249358932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 8855364999165921312826) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 958579) (lf 1098986069003108364) (lf 958579) (lf 958579))) (node (node (lf 972878684850651272) (lf 819749701120606252) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 140200686117023) (lf 9371873814539030609944) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056403) (lf 1728524) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 1153025968144105492) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57727112241189) (lf 1080969474624847936) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 9372026940224896368670) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 140752455139384) (lf 7047258181) (lf 7047258181)) (node (lf 3391797) (lf 134153170223166) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205152083657170950) (lf 3391869) (lf 846777896424374314) (lf 9740205152083657170950)) (node (lf 12953395345) (lf 900814493138354220) (lf 12953395345) (lf 12953395345)) (node (lf 62127843434569) (lf 7084387493895012302902) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856897103) (lf 13153894412) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013723795) (lf 837759151089598488) (lf 1098982775300456510) (lf 12013723795)) (node (lf 12416639145) (lf 8264898033328603856920) (lf 12416639145) (lf 12416639145)) (node (lf 1777863) (lf 8265060184905422045248) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 846770197963816974) (lf 16577880247) (lf 16577880247))) (node (node (lf 12617728148) (lf 1144008871808172067) (lf 12617728148) (lf 12617728148)) (node (lf 175926223028280) (lf 6862963501421172195358) (lf 175926223028280) (lf 175926223028280)) (node (lf 14832804045) (lf 1062965520469164052) (lf 14832804045) (lf 14832804045)) (node (lf 17248952545) (lf 127554355527716) (lf 17248952545) (lf 17248952545))) (node (node (lf 101716168319113) (lf 954875284275494988) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 9371765736944066543656) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 140753327775852) (lf 15369543845) (lf 15369543845)) (node (lf 3506497) (lf 7674593222366639472676) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 8707691955289546227748) (lf 1138823)) (node (lf 24741897609229) (lf 1080987066810892384) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 9372026945722454507560) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282160193960214593576) (lf 6567779555349635563528) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7379454317793767399556) (lf 107212988088350) (lf 7010591508201761865778) (lf 7379454317793767399556)) (node (lf 7852154917) (lf 954865385248292922) (lf 7852154917) (lf 7852154917)) (node (lf 123709085556881) (lf 7600977392753112088630) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913489) (lf 103365501861900) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671562903) (lf 878301993499017246) (lf 9003074065242245660740) (lf 10671562903)) (node (lf 9224227824150620029082) (lf 8855256894083166552088) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272277) (lf 8855365006862502707272) (lf 15101272277) (lf 15101272277)) (node (lf 1153056760913526968) (lf 7674584206371291693076) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 303139) (lf 864793393975787578) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 7822257243650597011486) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942040) (lf 2097375) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293455) (lf 129753781469226) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 8707908128071660404772) (lf 4630618117)) (node (lf 1400975) (lf 954846693550620696) (lf 1400975) (lf 1400975)) (node (lf 1062963875027697860) (lf 7379562415175108132908) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846266603) (lf 882808890184990728) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789794823) (lf 107215269789760) (lf 8707800049377184710706) (lf 43432789794823)) (node (lf 135802102669491) (lf 1144024266179592264) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728707) (lf 8855301948771138011194) (lf 1728707) (lf 1728707)) (node (lf 17248952553) (lf 1062950674377408524) (lf 17248952553) (lf 17248952553))) (node (node (lf 10330573028832560971784) (lf 1144003926154002462) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823216705591) (lf 9371810764144247308312) (lf 69823216705591) (lf 69823216705591)) (node (lf 614427) (lf 9371900865823608832078) (lf 614427) (lf 614427)) (node (lf 1144052310303654074) (lf 9002812830075578630164) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10847144904496058220550) (lf 1144016570873266234) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412670172895966150788) (lf 7822338308443889827870) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 1062965522482430002) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 17181376568) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3342703) (lf 855787294433984550) (lf 13355786375)) (node (lf 1417361) (lf 774711504548495400) (lf 1417361) (lf 1417361)) (node (lf 131405666967695) (lf 8855355984270085161004) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016382146554406048989228) (lf 828743699054886924) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113810124955783) (lf 139648916652158) (lf 1153035866164822072) (lf 113810124955783)) (node (lf 3825655833) (lf 6198817661073102192664) (lf 3825655833) (lf 3825655833)) (node (lf 729159) (lf 9371900854828492554298) (lf 729159) (lf 729159)) (node (lf 16443662549) (lf 1071986461069115404) (lf 16443662549) (lf 16443662549))) (node (node (lf 3959676955) (lf 864785697394393132) (lf 3959676955) (lf 3959676955)) (node (lf 12819325087) (lf 8855446045267516456984) (lf 12819325087) (lf 12819325087)) (node (lf 2056347) (lf 116012436029452) (lf 2056347) (lf 2056347)) (node (lf 141304358985919) (lf 1153049057888632852) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 31338833158153) (lf 918844288233209928) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745161) (lf 7379472340983537303592) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 129756533588076) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 129756331606096) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92919001325703) (lf 3506557) (lf 9002839863767970807850) (lf 92919001325703)) (node (lf 1080969475229286544) (lf 1008900884195442732) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 62128917192781) (lf 7822257256844736544822) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 15972810764) (lf 16175194347) (lf 16175194347))) (node (node (lf 5704425491) (lf 900827138058944536) (lf 1062957276816310340) (lf 5704425491)) (node (lf 864792845495894168) (lf 6862963498122637312024) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023635) (lf 8265069192104676802624) (lf 2023635) (lf 2023635)) (node (lf 17249001717) (lf 1153035863346249742) (lf 17249001717) (lf 17249001717))) (node (node (lf 120958896783508) (lf 878304194132918326) (lf 120958896783508) (lf 120958896783508)) (node (lf 141300197744829) (lf 7600833264370896437278) (lf 141300197744829) (lf 141300197744829)) (node (lf 778319) (lf 14161330214) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 17181212708) (lf 3162371) (lf 3162371))) (node (node (lf 15637881001) (lf 1080976068271767619) (lf 15637881001) (lf 15637881001)) (node (lf 128107132035209) (lf 7822257249148155150376) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 9126903816) (lf 7449927719) (lf 7449927719)) (node (lf 3195205) (lf 846770199440212004) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 855787294299766820) (lf 1204363)) (node (lf 1351139264859291684) (lf 1144037463741677664) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 59928820162573) (lf 7527091331768779194412) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145189) (lf 6789167505832317108232) (lf 16175145189) (lf 16175145189))) (node (node (lf 2885804043) (lf 94568939913260) (lf 8707691962986127622194) (lf 2885804043)) (node (lf 7852204053) (lf 900825488254632000) (lf 7852204053) (lf 7852204053)) (node (lf 132505178546321) (lf 7822347328837284118582) (lf 132505178546321) (lf 132505178546321)) (node (lf 1657386792662171728) (lf 1098971775351734284) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12282159251) (lf 878307491057238046) (lf 1153051260938453072) (lf 12282159251)) (node (lf 12953559227) (lf 7527109335172172431384) (lf 12953559227) (lf 12953559227)) (node (lf 15101272265) (lf 9371900862525073948744) (lf 15101272265) (lf 15101272265)) (node (lf 1153055660596461752) (lf 6789149498030877360148) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1351843) (lf 918841538850160698) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 7379562407478526738462) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 140751649669156) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 12617924658) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 1153055656032239652) (lf 11074084997)) (node (lf 1958055) (lf 756691608480841758) (lf 1958055) (lf 1958055)) (node (lf 1695823) (lf 8265006130714777223212) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 9002866866674037407752) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 112163273441356) (lf 1153055656971763762) (lf 9731956875)) (node (lf 100617327796375) (lf 1080976070419546188) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 8265042167208377647162) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 104466221613068) (lf 7852679219) (lf 7852679219))) (node (node (lf 101715094446217) (lf 837761900606865448) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575611) (lf 8855337958876459368472) (lf 12953575611) (lf 12953575611)) (node (lf 1810643) (lf 9372026969911710318676) (lf 1810643) (lf 1810643)) (node (lf 208915397443676) (lf 7674674278363839266836) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 100616656707719) (lf 918839888039215168) (lf 100616656707719) (lf 100616656707719)) (node (lf 6912860231) (lf 7822347315643144585246) (lf 6912860231) (lf 6912860231)) (node (lf 1925283) (lf 116011094704184) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 15570796648) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 8707800042780114944038) (lf 13356032135)) (node (lf 1974441) (lf 927833891879370792) (lf 1974441) (lf 1974441)) (node (lf 8781650092566125297806) (lf 8855364991469339918380) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152652) (lf 1098959680723648524) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731956873) (lf 878288798956634136) (lf 8781713129760258621496) (lf 9731956873)) (node (lf 4362543145) (lf 7526983234382605828120) (lf 4362543145) (lf 4362543145)) (node (lf 974931) (lf 7527172407557188288576) (lf 974931) (lf 974931)) (node (lf 8523800691) (lf 140753863868428) (lf 8523800691) (lf 8523800691))) (node (node (lf 1532059) (lf 927848737165393964) (lf 1532059) (lf 1532059)) (node (lf 17114325175) (lf 6862945487022662680606) (lf 17114325175) (lf 17114325175)) (node (lf 6510321741) (lf 17181696012) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099733975230) (lf 91270471270436) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11342766245) (lf 1008916278633300040) (lf 11342766245) (lf 11342766245)) (node (lf 99135754527527676485877768) (lf 8264916056523206393896) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 140751649882174) (lf 16443580645) (lf 16443580645)) (node (lf 3391803) (lf 17181769832) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110510650499205) (lf 3408255) (lf 1062952877561839658) (lf 110510650499205)) (node (lf 102816619585683) (lf 864791193677463606) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573325) (lf 7379562420672666271798) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735759) (lf 828752495148040204) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268876947) (lf 954870333587488792) (lf 140753059151976) (lf 10268876947)) (node (lf 11585104751532957843482) (lf 7600833261072361553944) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826967) (lf 8855392024062220468288) (lf 1826967) (lf 1826967)) (node (lf 17249001657) (lf 97866467393556) (lf 17249001657) (lf 17249001657))) (node (node (lf 10551960965571011592206) (lf 927841589735833654) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559225) (lf 9371720695450234617886) (lf 12953559225) (lf 12953559225)) (node (lf 1827023) (lf 1728700) (lf 1827023) (lf 1827023)) (node (lf 3514795) (lf 104464745218086) (lf 3514795) (lf 3514795))) (node (node (lf 1400875) (lf 1008919579315667022) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 7822284270745919422504) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 1098953083653816328) (lf 15638257831) (lf 15638257831)) (node (lf 3375433) (lf 1153014974101405732) (lf 3375433) (lf 3375433)))))))
set_option maxRecDepth 524288 in
private def p36574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd6c8fa51f98a5248543658707029247dc08b8be30a6647e2901c5090a162f7c2be856d0b2e1da49015247a42a2f5425686cb107244dc5ef857d0ada14842cb8769064a2f8c0af91f710ee21044139245098a1364287922b15ca0c9c19991f516b9491607a8170a487456c39e524190e221ba91fc0fb244948b628784ad0aba48b291ec57b0656055c0c05215a42a0c7c5e987290aca12b4365923f0a1214a491e5215863e2f4c3948565095a1b2c2c1857d16ba2f7c90a850b247b48f4572523f8aca0c7c5e984ad0d9648ec5ef850b24722d7490a8ae5245b03ec9165239a4762f7c28587290aca12b491f8ae505e6045c0a480f5247148fe28587290aca12b491ec0fb247148ee2b687730b2d48e62629237904e210443b873c900321c440052358e7a48ce8ad9136a46314a4179921c9047219c411522f895a142c916c4c50c2e44da915c5790e4648a68fb874d244f21bc438887ea44b1314098882110e21e72911c5790e4647dc43788710f4a21fc910c18109d21d3290fc3590ebd0d0e39886e70b021dac1a1875ea43b045c0a4515ba2b621ba90dc6e70b0218642e3872f0cea1d7290ac2f30a521b2c18f8bd324362f8c3739214a4371ca428584ad0ac215ec19c873d10de21dc438884110fe209c3a684c50dc603d45e892178236052290ac31f17a61ca40ab84bd0af616043b5871d0bbe1b6c396875f064e0d245e8827b05fa1f7c43887a5226514ce2b08b5d0a521b2c49d893d17aa48349098bd102361bac90a921710e2208443791f70e861cf45f185330e421ca42c08bd306aa0b2416687650ebe0c2436186030ece2f843268bd90ae648645ee850b098a03d40a45219896a1b6431f85c6a42f2f54906857b0a521e9441c91370b162f7426d8511096a06045eb8333020a2f8c0a591f10b020f9428352158ac214e439e886f10e220e489b8bdd020a0522909c5610d96483e197920f24230b4c1b5520f8af61f9c3f4887d10e21e8c43791390a721cf2906c57b0a520b441788bd1065e0dac3f387e90fde21f443888410f4621bc41f9139226e14bc29c8bdd096a04142b8920b89a24826365873ca40f21043d4520584f63e72901d1f717c548061b591ff8f4647f643e87e6a3f7046c37982c8a3f31da45ef51f78e461cf28fac1172281105620a85588cd315f433451f38a361c620d5c03b035547c628c8571099d47be2b783a1099d47b63b7876917c22f8c33887230e9d454e20991528f6b01ac303c7b510d21e0a302c6070c0a141a8f5c73123d31bcc3af51b58342181c8da51e78b7616fc078828aa3cb177433151e3814a15628f0c5bb0cc1477e282814aa3bb0e0c19251db8a521b9c38d4853834a214a8ecc63323a9475e02c8506a3ab027c10051d38dd61494315871aa3a3042c8e7c57102e9473621e87aca39706943618288a393069436382888ff720d43fd51c7834a16b414451c583c2071a8e1c3c50051470604d80b0a37f0e2c25f839ca37b146428351bb8bbe18b28dcc3e30c5946de352862ca36b017c0e35165808a459238fc6c3050d1c5e38b84f10e3d46ce31a866082cf05a40b380288f1b21ac3c651b18f861de48c047778eee002a897c19f225d1e86218842b0ab11e0609a87810f4146be2a984388367067c2f181b2a35b067c0d943b787220eda8d5c05f0a0d1efe3df88690fe946a62f681af833e06ba429c0ed23111df63be8852a34f21a43da47b9833e011c2f781b2873f174c1c5803708421b541cf47798ef21ee222cc39300b6116430083caa34b197c8d1c6370c7215628d0c16d0ab107162e38029038a171c01486f5233f049416641b5833e17b436181b500220a223e0c86b0f8146763598660a337067c0da5199887a1e2a8cbc391008e17bc1d951958722011c2f783b4a327067c2f181ae887b21a43df4437887a150421b519180320f14085852708051e4641a8790a31f14648c6c57109a1462e3c787f990ca1fe28c4c6c30515461e0cf81aca30b067c02385ef03611ebe43287aea307190c0538212908f1de442385a68cd315a428b85948ccb19942d58668a303066c02781b6a2ff21f43d1517d834a056c0af828aa2f701342fa81b6a2f3029c2ac517781461562402c861100945d62be851f093a16528b9c0c322a945c62be84b50a2e141a8b7c57d0a4245b63b78596a2d715f423f840d08b945560ac818c87e315fc8aa43e387e20f8c28351698c7e1a3a8b3c7350e66171a202c16300510ffe20284ef07fd45961c884cb0bd60eda8b1c19f0bde06d231fc63f0c7a15628b0c15b02ba00a28afc5270299185e41c861590e220822cdc6170b3618528aec1630151456e43888389037104c23144e38a7214dc27484e709c61d343bfc671110a11143bf881aa2b313a4271874ca2af15fc1e0840d08fa11728aac3c108c1454e1e0857d090a11728a8c7310ec1453e2be848f0ad6164a8a6c5810de61cc43b282490631452e39886c7051545263d1887d0f35451e1788529029945163a6814f8f5221044424145829e13cc0a2481d861a029410943158fee21ac40e4313862a155c18951438be618cc339514182ca063a89fc2d3065209ec157513d8a0213c40458400a27709ec1525139865e44ca89bc5750a1615742c5513582b2063a899c113030144c62898586a25f010c0da512d81da0a22895c1970355) (ReplayFast.packedGroup 6 0x11c41b5927d0b194ac6420883ea53f4a8c94f471f8dce160438f92ad8b024a8c2a1859717be15842ba873117a6153c29986e70e320b441b392ad17a20ca41b587ef108220fc2c591370a262f74957cae5020a1342956c5330dce1c5449d893d064a44141af86d5254e2f728f2c6350d4a4792955c0ed05094a9e25a85810ebe1d8c2a1872f0e5a17e426685e10b8d45268a48130a54714a457286e709e6146c5ee852117be44dc41b887d0f464a8c95392a986c62d72953c10f247a4a961ac8bd2a54716043af873117a644d45ae92a1821e48f294fc6e70a661c5452b85810b2e166424e84970a8615a42508bd717b219943ae8bdd17c219341cc85f90c5a178488c529d8b020d8c3408762812f0f142834095812a003404b529b8e620c9290dc61f243546de2fc85dd236d4a6626d858aa52f09e494ac2f106be47ea949c23f05994a4613d90aea51f1b5c36c928d8d0e1a2c2e3528b82be05da909c0fb098947e617083708e3f1a043ae4533a3f22f8c2c0853317be14843b492148a6747e45f186e70b0214cc36585750e3e0c9c9098b5d25162f54195832f17a62f4439891eb0eca1d9c335868d17c22f6c2b084710b1a20dc41c887d10e22054437873d1f7a1d0c29a864d088a2f6452b83bb09262f5a945d21316ba1c7c19391f917c614cc3b58343070e2f4c175833517a1484e38f832723f22f8c373858124262f543b5875f0ec6155c1228190a4271c7c2998fc706ce0c9c8fc8be30b0214cc38387671f560b4c1708bd115ca048c8a3827701be064a38fd1f917c614cc9098b5d1f7224ec1b0835b17a21c7c5e952898e521cf2943c27b2149484e8fc8be324262f541a1853317a624ec7dc834917a21c7e13d871f1f3d484e943872917a647e45f185331f72484c1aa8bd0a50f1b2c2b092858e7a4a0e43788710fd20db2936c5290291496616b82aea47f15e492c522390fa20da910c57924410d1e2c183470246063a8fcd23f17a6488c5ee85650d961cac8fc873ca4b3162c41b887d24431e8c43d9220a4a701cc919c07d22c147e6365922317ba47e45ea923b24662f7a90bc529242d47e62b291f710de21c441c91f9226e2f7a911d23f17a61b2c28d857124da2f54196925517be15f492c859502a205645ae9253244549562bc9254a4db48fc5e985710a3612d439585790a661b2c49d893d24762f7c2b0873d10de21c441c922915ca49ac08282f302ba056c0a484cf028a04640208028a2e704848b9526982c602f40c6523fa47e2f549368b5d24d22f74365925b23f22f7a912c50f095a4892940d13724ff0dac93ec83f24f721043f752798a4a189c38e523fa4d22f742b2923b17be142c9368b5d095a1b2c93c82d105e62b94087923ea47715f4290923aa4f349a45ee856502be12b429986cb0a1649e43b8913717c220e43918871104221bc262873901ea19340b9857317b149e62999277867e0e1a93ac723226e499c939c83724e321f443d526f8af21b8c198874ca4db49a45ee85650d9649b42c19141024604740b281910a66472c11b8312a4db0d4c1a08bd124ae2f52934c57102be49a2935c10502e549a62998174a4cf15e4371833b0e99499610785c6a4c70d4c0919140a4470ccc91152598afa146c92c923b17a949662be851b0a66165c0b98707020a2b941708faaa4a314bc39e45338d9614cc2c184ff0afa160427e8b5d17be2f8c2b0872324b61cf45ea886d10fa1f7418f8bd302ae0ce492682fd17a209e41758345059148a6289858a8a6714cc5ee851b0ae248a45ae857b24a22f5492c8bd105a60cbc9098bdf0b2e1da45f187230dc649863a6925f90f621f492ec7e706d549662998bdd24a20c940af922916ba15c436b851b0d9624ec49e86eb24ba2f8c398835524b21d9292ecbd524b62f7c2ca859724ba21ec43e886d23ee494e2b3925317b149765ea83330af647b45ed848b14ad496e199857b24ab15848fb922b10de136443888390b1549469148b5d0af614cc5ee85710a361b2c49d893d063e48ec5e98bdf0e52055c2b0924d17a249445f183390e7a21bc436887110fa1e9441c887f105e1d3c3a6866b09d2136426f81870b0e14ec059844108ca101c22f8bdaa4a30bac37586d70a361dac1a4871d0ebe1d8c2fc8557243149360ab87290af6044c13d833505fa1f7c43887a5030148a62998bdd0ae21b5c28d86cb127605649288505022e04740918ae505122f4416b9255249a2f5418f923b17a62f7c13d922924b62f8c19b90b30702425a92dc6d7127624f43b5876324b31a2c90c524d82b20d9c92683250322495c5f187310eca092418e52578dc60cc491552558ace15845ec8bdf0b2a494e24b8a56a4a314cc5ee851b0d9644d49148bdf2476493e1ab8324a4530c9c2ba8561249a2f5418f8347069e2f4c5e88be30e521b8c914524d864e0d9c192835b06a62f8c5e886e3245514ce2b28532a497040c07f8028a3f315942be856d0a4216542cb876917c647e419383310666491e5e88b5d2407048c89a51f98ed22f8c8fb88771082209c437887110fe15e4256922b23da13645ed84c1090a11fc5eb839917b114ce25686cb248e21c4410886f2406131407a80fb15ca14a48fc853317be49262be92158ada165a299d24710e221bc25688210d96485490184c501ea03ec57291f923ee14cc1928d9717c6)) (q (ReplayFast.packedGroup 6 0x499614f812e97bb15cc0ba4bd382b20d1a2c3c51108f2161a572c2e106d524ee25c85588f530d4418b831905024992299c5ff0c5906b65ea84cd17c624ec5ae83330f522f4496c8ae5021e06b428d8bdd226e20dc43e87a3247a2f4c1a885330daa3f3a0d6c93b16ba47d45ea84cd17c60ccc3d48bd10dd616140d685330e364b7635b8774a5b712ec25a810aa5b324ec5ae8bd5099a2f8c19987a917a206b490b80f5020a2f7495cc55d0daa48ba5f0c03d00e645840ba493b8b0624ec49ec12306ba44d249dcbd5035a13345f18bd1066224ec57282db25723eb43958be09277160c0d6893b127a14a408b8149029a455407f810300a24b460678028a3eb06b42998fe723ea2f4437587190a361b545ee51f5a5b22d748fa923b17be13349688be2a5b347d40d68159068e2f4496c8ae505ae3eda96cd1f502b20d1c5e881ad0a6624ec29481170e32052496986e5020a2f4c8968bdd04f61b5485f51f5a3ea2f7c90ac57d0a4248528facbd50a6606b42668be31f6e4b6457282db17a21bac38c851b17ba44dc41b887d0f4647d45ae8333021e48f47e8835117a547d62668be3035a3edc96c8ae505b62f441ae91f4a5b306b429985290e321bac1698bd0a5af1bac38c52d58e46499a24ac56b092a164a969c58325a54a9e39192a722654b4e1a09140a5331f9c3f7887d10821e8c41f9299030148a6914810f108606043d5c7f30f554b3e7d58fc5053a3d9a957c56b092e16525f0c35717a52f6e070814c835b13345f185790a6606b41758bd10dc648ec5ef92cf0ee20dec5f087230ac24abc41b887d10f6499c3a58b5d0ce2160c0ac819101b62f6a968c33b0f514b3e0d682f315ca48ec5ef851305d62f4408882d10a663f9c6ca85610daa4abc5ee883b0a3615c4268886701ea1e7c09852cd855e1f6643387d8a59704c4964c83b258f219c3cf51ed8dd21b942e347a9899a2f8c2bc853323da499c43d888510fa210441b87a9255e14bc89952c58a424b0e2b69246a4430dac39581570fce21f491052bf8e564ad4953c14f24cd4836900818097af21c4437873e835b2f542668be317ae2d7419981ad0e2248345ef857d0ada1dfe3bf8594a41b13345f1833305a215e49068ae5021e144c1b592238fce1fbc43e88410f4620fc0c0852f0b1547b62668be30af214cc29c852d2266488c95741ad97aa2f5c5ae84cd17c60ccc7e891ed0a663f9c49d82b11f520a6414b8f0d1eee010c0d651ed85ee2f542668be305a20bc45e88bd98e464a4a5ebcbd5099a2f8c2c192c3257e4a9c5ef856d0b2a2f5c89a812317a20cc43bf4bd7864e1dfe52b84650ede2f842668be30af2122c8ba849717b62f5c5ec91ed077610243bf52c38b060b442668be30af213cc284851b0a4244d45ee8bdf064e157493f858aa5270cc494951fda3fa21ea953c58317aa4b0c57292a7226a048c17b52a78a260b442668be30a660c9c1ab8bd30e560dac3f387eb0fde21f4433884110f61e7c41f915902624abc953855f17b14b0e5ea858305a2045c178913517a20c9c1b584cd17c614cc3f387ef10fa210443d883f24de14b495752398b0648e295fcbd505a213345f191f5064e0d5c5e9872b25720d745e852b9899a2f8c949d25f24dd47d62c191f5226948e61ab9140a3eb3f44091833117a144c62c1871f86ae47d2266c5330dce1c7c5ea876b06862f4c2668bd924721c6427784f30a52146c290852515ca2f745ef8bd70aba4afc2ba92b925262d740ab810f0302488c89852bf8b02119423c846d17c22f6c206867f08b54a4e95c8b5d0b020c9c19a876325262f4295cc581257d48e638f8bd506862f4c3b586e70b0214cc16882f305d62b945e892390e2a13cc28d852117ba2f7c07d92b916ba4afe1a7875f0aae063a95cc111257148e629984cd17b21c7c5ea82f315ca1c4c95382eb17a20444168834317a648ec91c8bdf16ba4ae619a92bea54f03d407d92b8a4731c7c5ea834317a61dac37385810a6624ec49e834f254e2f7436a9238a58316041a79134a447488c3d152bf8a2615d40ab91490301133638f8bd524762f7c2af876b0dce1604299893b127a0d34266875f0ec62f5c3458525257a188438a52bd8e5e1cb42e352bb89721cb436444cd8e3e2f543b586e70b0214cc1a6875f0ec6150c2a7866b0d021a345f08bdb0c9a11d42bb84090776111440a887d101a108c1cb839917ba146c266527b8f5249ec1b652b9a53e2f7295bc5810e620d6c3b2529f896a15bc268522d8daa48b2923c4b509a11c7e38f876917be1d9c373929f248d4a961d084cca48f4a9492352af8aea44dc2c58bdd0a12144c25a8571255d4aa62b98483081a10d2952d2a5064e0d7c5e892b310fa1e8c95492b5822648f2959c7e706d9491e5f085810eca1c843988bd3248e15842ba8fcd06da1fa43f78871108221bc41f873f0d2a1632956c5dd0cc14a7e38f876917be1d9c5f0868d17b611c494f866b0e3e1da45ef85750ac2163441f884110c61fbc3b38be10dce14cc1b886a10c161c6c29482e115c9491e1958329248d4a7e38f876917be15d42b085810eb24a7c57285130b1620fc42087ef05a20dc2951c4b509994a7e1788bd1253e47d49068b5ca53f0d9c5e9832506523ee238fc6e70b0214cc951871905a24ab43af875d0e3e4a7c5ef8be10ac215d4193868d17b6) (q (ReplayFast.packedGroup 6 0x29b20cac5830329077661f81ad03ba30dc03382dd18820b8c7db85130aea1d9c62185610b162f7a3bfc5831279162e289810d09d2043c52b8b7109870c9c1efc58322690b7603385130aea11e4306858f1076219c401879f07be139c171813483bb06b44ab852503ba189c24f84c30e3a140437586e908060fec60d8075230a0b740e3901d21ba073c82a44c3893e189c2928c3f0a2615d40d6876718861584391858b107220ec438886710de1e7c2618c3d096a15c417193512415130e61f81ad05c612b428985750ac2162c41c8871106e21f4391852509862dc40ac877f18361bac9a39212898712b428985750b1620e44388821106e21f4292810f09864d6c60d80630dd60ffc38d83970d9613020eec525187e06b40ee883f187a0b8c25a8c410a2615d42b0858b1076219c3cf935123de30e4332864d21c520fe28981ad226e20ec433879f05c603ec615933d02611346087936883bb310461f81ad03ba30f4171877510f6144c2ba85610b1620e441d887110ce203c3cf85610ae212d42928513026a4d4403184d123e247bc381936083bb06b40ee8b71187e310498d87752406306c16e8faf092630e433287a38c9a3eca261c6e306761e8a0eecc41187e1dd42c081dd08ca11c423b8c3b18720f0420685730872116c21a85e70d0a19820eec10f035a0774171935a83bb44dc41d88670f3e3104289936b098606b489b883f1082218c62084931872193461581dd0d45130e0d69137107e2104431883910e220842ae84ad0a2630ac09581dd09861a8c1cb86470c9a10dc61c536b835a043c60d82dd26d303ec098487b821e04445b8920318351dfe43d85830dc61d34193877ea6cb15cc0b8534b987e15841688af90a2615d40d6858b1076219c3cf82f70dd630ac61e8571269630dc033812d026a03d40878b7126af05640b8534b987e2be428985610aea162c41d88670f3e20e4438880f26ae4d945368571096a0b44289935109a247bc8f8870718720e5c1d4936900c60f9409a810d021e4d2c28353698dae127c313857112ae25649b18403187613ec1e283c3081211a48b092190846191c35e5365987e29b46208571096a144c2b085750b1620ec433879f107221c440782d126a213448f791f126ca1c1c61c866507de4d9e23b864d223d4d464ab895901ea04240808131021a043c5b8858322e64d429b2c571096a158426891ef23e21c2c9b0cc39072e4d8c23b9360a6bf4d8c61d84030802124c1cb935f18714d8e1e0848708051dee238877b019a30ea98dc47126361dea9b0cc3b26bf19342048422a6bb0064085535b8a264d5489b5359881a10e29abc51b187a2be41688c2b05ed4d563c08842a6a7189c38a5351a4d200a2615c5130aea44dc07d8837107621f4433887b0f3e04c4274810f16e229b490192631856310a9a7c0c9262b05941ab81918b060642901c58106c2480a615d3151855484e4109212a62b1cac98f874d1836048c98a534d8ae204240b8534b8b062dc25efc13517be1e7a9a4c57f0782141a9a3c6cb0e354d1614f82a12021487e2c086e7243d4d0e1dd84090ce20f7c98c8444a4d3160c934534187d6141a99fc57d0ad6123c2ca533d8222306a99dc7691885217642e8802902721dc4208812a673209c43b44958afa1252400c801101d4cde3738767266b160490fc731243d030e05e80c300514cce08b84cca66315d42c5532f8af6043c0c0532da58e04d2995c86710054ca6964812ca64f1e7c43387eb06d54c9626c9260a647045c0448146a643119c62a486590fa15e443d874c8f9721943e5531f8e5615e419b86e30e9948fe91f84db09b2451298ec6eb05e21c7298dc0cb187547a62c1836123d14c6640a87fea62f12b426153158b060c9c0648192a6274c0c1b8531187760f7a42ec86710b94c3e16c836ea61b1b9c38c477b88ee11e42388c39186e455c61d400b801620d43bd52298af648a2985c10f026144ce2bd833b226547ae2c091eaa613140c0a348279082209a40ac87d102904de01e808c825b04dc26d812c8e3f15f438f53078e2a4aec90d53058fae1f9a981c13126034b1c3f552a5896a4a9297fc4b523dd4bf642187f106e1217e430885ea5f713cc2828718a41b15ec90652f98656043c97bc36b23fe48f297ad2410fd145361aa8165229a4bc2979c339228b15e48a252618af24982978c583024605940ca52ef8a06140416452ed881a156252bc5750ac21c8c52b47a38f4621ec0c085390e990b1e3388fc2858b0b1428282c6a28b45140c052eb820a046c28e8148a5d3150c2a28316a4c7160c93151eb86aa47aa973d1fd06d94b96044915ea5c745840b852e180fa01cc01452df8b0605640c69173017a03849258146a31f12d48c747df90e21f7a96cc4ad073213023ebc87d0fad49ae2b8926aa54f1a1c9395253a4a60512414c87d105213aa939c6ed0de2171a8c6c32f24024ad28a0c4b523192f8e29c926697bf219c41d858a8fe31fcc3f84bd591062066430881896bb15ec19d92a694af1d34939858a8eff03240c844cd8b060d6c8a041ad835a2f7c91d8bd5099a2f8c52b8b5d06661dfa5e8c6eb0236451c90b850707ee040c02b809094af295c5e881ad17be47d62be893c94af13345f181ad17be48ec5ea83310eff47d42b685210afa1dfa3d4d1670f5106b60d6826114ad) (ReplayFast.packedGroup 6 0x31c01453d381ea30f42ae850b27a64dae9b584c4a7af15cc954840d27ab0ed42f38438a7a71b5461e53c9832a4d7e06780d5005103160628c37187e30f42ae850b26be30e423983990b1220e430a93c8a6db1204206936ca7a30bd49e7c08702894f3608b92691856492a9e5c6e70eb94f2636a84c0a78f0a0436453c58dc64d0a9e1c6230b8d4f0629482f5029521462f783b6818b077461f80c510a202245364f819faa3e040e78f6ca72b14140a64c3b903220f24acc1170299139e273844692af11a49554851987a1574285885112ae4e5430a883912b211942c44959987207742938c3d0aba142c3138403078230ec234858892af255c24f8a6c92af077429381470a064f02428c1dd12ae256424885730a4e4d7c31380ff0206100c1ff88510052458427a84fb07860e8c20881750ab2459c19253c18c4e100a9dfc33502ae474a9afc57327551dee08c877a818b30f461f80c514d94b7e1e084a68b17045c96f40c58b1631040ee80890a4e1574285895712b2162441c880f0c2a4e540628147028a30e433285030c9a4d7c385870f0daa44a29cac0f527290316249857301894ef62808462a77720644418750a7730ce499753b78d8e24f29dad3390e714ece2bc81110dc6202c442874aa76315b48b753af8d06116a9d6c44517aa1d2a9d5c17102f2057c19253a98ada05d29d3c505031d4e9624d856d0a3e16529d1c12306ba063a9d0c12318354e7e99583daa73b01140b8539b8aca03ec9ca53998dd61c729cbc5190db20e9c95153958daa13129c9c0b303294c6e0ab931aa7230144047538f86c64e36398875ea717220408884ea812f016404b538986ba467a9c3c5350e954e1629c874ca707083418c5133a2fe49c45f1cbe322654e06379835f0ebd464628b9190a6ff05940ca537d807a023a9bdc3c108b907760ee8a6ca6f3104421a53778776111a9bac5e50e354dce2f28660a6e3103c2ac45998a421dbc2cc517b824a45ea9b7c52122a9164e290876f0b254db6341845e8c2f185c26052e38ae64b8a9b5c61510724cc29b0c399262e108c4088824a6b72f543a75351a62e185441c858890030f644008422a69715b49715347823a00a29a1c7230e994a969528400a67f182c38d533d8bd60eca99dc40d08b54c8e05983bb08954c762b68594a6371cac19a9144a5e7102422352f18ba244aa95dc5890c2e1312079c11d01e5002e00585a6a55f17841d9519f837a0b320dfc1bf233d458e0239162a557102422252a58a021c6a94cc71b072e182c1ec52358a6a1cfa917d2a3244701141d9521b819220fa90cc1bd0589485e2148558a42719c422241dd84ba0772905c3c107f547c63658738a3df00f402084cea3bb04948eac0570a0d47161d592a2a32315a42c9517b823e00a25e8c51b0e060fcc951487d88d619342118445102a2032438c64d084521ae1788bd090d31b5c90c48678ac248d2430c5752445215e2ba929890a300348c848498ece486a422c55d245d2106169913a8357176c0d5483583324752419c22d23b91fce0d091c48b1f07548bd41838af6060a13ec5750b1d06760ce827c836f06640db41bb833206ea100c19b0401080e0cd820287370e2c1cd439d87160e72223c577088d131625684c4898312b426044c7895a131a2c6c5750b191d362bc874c830f15ec0c3417f8af605fa0c2c57b03091d3e2bc874e8e9715e43a547538af21d4a225c577089511162bb8444889315dc22447e38fe61f8a3eac7f30fa914ee420853a9017210440548079082201a417c86b105d1fde43587f69023218440847c990c21f22275c86709d51f4643387d0905721c4415480f90e2203a3e7c8710f9d1f1e43887c6905b21f441647dd90fa1f723f2c7e510ad20c63f288508ffb1f943fe4797906a1e5a3c3c8350f0d1dde43487768b4f21242d3482f908a169a29dc8330a7520b6417853a905720c429d44eb905613aa405c82d09d5102e405840aa3b31cac0ab92f2837306640dc45878aea161a8e9c113030315ec0c051898a2616262ba8588a30714642b792a4a2e705648b6c117031d1d462bc8750a27315ec89c51558afa4aba8a8c5292639453e2939322a2970bc490b5147834a4aaa89ac4b523e144b60cd91d898870bbc8e94c2b8b0645ca60dc58322a92f7e0d2918896e316048a8481b8afe206a57cc1a522950ebe1c883ae876b0e441da46c989721b2240ec1a3103903ce25d80f28363067c0d841c78342071a2cbc57d0b2d16562be85948b2715f42c944d5896a1352267c4b5099d134e25a84d2882f0e5420b43b187220ec21d9c391076511762bf845c8b3315f42cc43cb87260f2a109c1a30425117e2bf845e88b715fc22d44618afe1182231c57f08c51d962c087648ebb16043ae47618b021d82145c1a505150a360d2828c851306941444285834a0a12143c1a5050d24f60d2912c90f7046c8a341938b06064a0c6c5830319063e2c1818e8ebf16043af47638b021d8a437c51f267d20fe1a992f090431bb495d48038346460a3cfc51f229d1dee014924b022a051a062c08901ce02fc062924b26ca15548b083a50869162e3bd8c4083bb07742b6857d0a4245b457c81ad188229b4290856d0afa165c99d85790afa165423292af22ea122c61c8c3718761454033860d26850b7629286270e3507769a58af903ba)))) (q (q (ReplayFast.packedGroup 6 0x802a74c62f0cad450e2209142a9cf00f40484a6d8dc629b2a72c51119c5538e2b093f8a9c30ccc198832d1701537e391923ea9bb081c0544b9186760cdc5c854d3809a534aa6dc3351971536602681b8a9af18cc10054d5809e534e2fb81b6a9a3163413e852b09ae111aa06c50b2819533e30894cd90621ef206ec05101b947368e68200a997148c2cb54c98a521c72a63c29b2051531629285290125462e01b839b231602b284dc0352255401e1a594709e7f148c8aa4f33877611b4223483f81b620fa78bcf171e7e405414a909a9e2f3c5c799829b200d3c5e14782911e2d402ea62829b0522402aa62d017052a427a86bc47708e211e468450359e1a3ddc14d8fb68cf73d5481a829b21ad196e33d83c708b50eae2b7840d0902196c1d58432a9870fcc2f0804107694a9629292a4a983140c1f58146a97f17742f2871481d714442368588814303ac0508028a97b144413e54bb88e219c49dd874b09b213942c48c3b08894eee441888510324ac422284d70b11484e33892130dc64eea95dc51d00fa041c0a350a1820a41362b88170a04349fc998500d8a2211e443246238c461c6a765c105099d389642f883c9c2338447c181cd1edd387671281db039e3872712d04d039a3892763cecb20553b0e81082171d853a06763900d1d2e0864740500d84364032763cec7204a085c83f50698a164aea765cecb042e420a806c21d1fed3c7e14c8f1ea0030a5c7ae4ff3851e3dda796cfad051e3da2749c1eb230d39f67498e7d0432085c7544e7da016086c73e4e93a0d23fcc10e8e929e1f3cb479b900d053e3c3a79bc29d05363cda796d0a11e5a0a8480054b98bd206baa5bca3b08ee28caa5ac165062608dc0c854b38ec21d8c37892bca963157c2c454af8abe11dc2c454ad81ae034401454ab8086011c26754a98ae24a8aa0bd4172661529e2b88172884b109441c54a58ae248daa51c15f02e94b4629a8444824351fca4983df02b20644084812125a152862a185450631115e1e084570805527e25492ff094d52762098028a5ff146497f41798ae204240bc549b82b205d2061d47f01854ede18c93b7062552668b091ce8187030c202d47f032606440908404a92f49cc3b15495877e002aa49c57126ad05be0b7854502f1524695e92a78ebe4a9c3b0548f8a264cc2a46c15926c9522e2388864a91305940c8548789e6140c2005485964e11dc2388b1f16424aa451654839f3e3c0c14a8f66a9031b8c52b536b8aba4daa079c16101e551fe08e83dea8fb05640b9547b8c2251e603594778f0e213aa3ac4090891489607d9224a8e7154c3b0534782424d1a909c47508120eec909547181920642a37c0c9032551b62a28543069e4e9ca35c34f0ebd51a632687290e7d519e06d8190a8cb018c1fe541d81f65072a31c4170ab151861a68762a8bf056c0b9523782be0c7c0b9453b8a7621da912c5652449448e91b84c48fa713143e982a4a173448c85c82972069517628785650daa4e6ca2dc82310e64a22a2cc6550e7d515e3e9913aa8ab127c1ff535d801a4d72a29c04328a317b48cd544f801e007c085542da85a04c28a4c10f22924cba2fec52d26610fd62b184c487cf0fd41f385068bf717f42fd8506a89b15742624425901e1092a25c27b1511512623e8434a88f44148578297205550dea1b8fc4a88b1b8c432c8650b11510e0888130a88303b4085543f87324c5aa1ed33923ed50ee362893ca8731b0c49e474190e61d02a0ec565283950de7cf82971ecd081610283188fa7209c3e954358a3e165a966d31f0dc60cdc9668880a8670cbc089943190c20daaa17c08b05da046c8af513582be0c5a1d4c3a9021244d293cc2eb0dd649e2432c865106d50b6963883b226d50ae292862707f5507608886d5283950a692087a4a84f003c04754258a424b5e17592d6a6c314349b05423a4821cf2205c8470815508606d8462a83f1bcca09541d85ae4892a0dc0fb28330b5c0985417a26620daa0ac3950ab1504e3408762a8234fe460c52798ee249e2a07c0f502ed50362ae8588a8170b8c71954098daa4a22a03c34d0d1a1d8aa02c5f92579500e17594018ebe1d8c9d593ff8e3a1cbc39685f90bbe171a9fed2bd0eb92f8e17181ac8fb71f6c3ec920711022f8a9fcc15706721cac91f53b98c6a171a9d5c76b26194c6e2d387fb07350c5e3988316988318ac38e420f841e0c6261ec5730ab11ece1a492bd0ebd1a260ab93b88d0b1ff43d941dd8d121a142e340c583ba031408293aa82c7058c068818c98731c1c0a24c378796141a536c113263503169fc8c39187a4eac07a80c50ada1b542b18a6d098e0e649fe8c3694db077406285230ada16549ff864d1882128453653ff904621cc3a153ab818a15b49d553fd818a45d453653fb8e5220b29fcc0c503ba148c8aa8a6ca7ef044c96a84eb8dc613ac44044e789ce05fa9fac3c901b245aa3f1c2fd0fc621e29f9c76926194fc6208843aa7df4ac499853ed823202429f5c7310ec94fa60de81fca7cf046c0a653e58782116a9f0c119028d03160ee80c5020a4f829f1c877256216329f0c0c50ae24eaa9e0c07702324f029efc08902894f76204882c8d931b9436453db89e214140a353d98a0a05229e9c3bb255530fe294862905ea1c72062cc3f27a603129a8c55d0a1611cc1cc9350818f) (ReplayFast.packedGroup 6 0x58a6197960aac4f15b4acd51c38726470ab12d2410e75588e3c68784ac431bcc1af8764ac3f1bcc1af9412ac3b20ac3d2561b872e1b2caa55619872e108ab0bc48b0cd1585607d9122ac271bcc1af8762ac231c8c3948cb8ac1f102403755bd8ace56f2b06c333065e32a23dac199009a1ed2b05c5670caa58261b5920d2c0f1fa429c8bd689bb102440a882d09ba4aaa65ad607196a0ccc66d560786560ce468256058eca1cb4aec5603a07e3d7414a90beac0345ec1e255ffa022425414a8f3a8fc71f8c94455fda90e051aa9fc5c10b7a0e54a9f55fb872a104c92555f982ba154408d95792b0e4774925519fa33e03fc0de82cd058a1bbc145519f82364f648cf4851808e2142afbc3b1008a05ba3edc7db06760abaafac043018d57ce2d585ad0e6d57c6076828a87930f2425252c38a2e4b0c99e949cabdf0fbc8f783b2878b0f148de55ed90061562af5c63b04254abe1918664a017402c7a043ed87da4abaaf4c15f0e620c6231cc5e70c72197aaf3c0430215579632a8c6cabc713c427982c8abc31b0439b55df80a20232aeecfb31e1204ac70955db837a576616282cd023e0a2aaebc7290e46337278cd00b1e823c641478f34abab1bcc3b155d397be4502ae8c5e50bce13529fdc57b27f5573e1e28402ab9b11a4a5840c78bd2466a060c0c1018d465e2f691aca31f463c8cb55cb8792118aae4c5710ab1571e2bf83c12379571606c8028ab8744cc43655c1864605baadfd15b251156f63949458a83f0d34a09476d86921db4a0f514fa79a453aaddc46919f156e64c7899100514b7e20092df07fd56de0bf80b308c556d6ab88c14ab670154048461788e60e6430b8588ab631a343b2855308be118c1e084aaab5f1cc48bc93eb2b57156431f95aaa2f316043989179063156b632a873aab571a3420b5197a32e1352ad4c4731569569e365956b8a3a55aaad2c55f291d568e98595a1a592523aacfc4f109e65442aced1ef028d566e0af832102e9566642f87eca3b3043c8ec5563865e0cac63e54e1a9c2558c5ce559786d2215697a873a905f20bc42a5305a60a0abaacac333241a14e4930559382ae0cac906559185160b3aac7c101021200a2ac6c64d0e75562e1ac8731040b057c1908204a15305740ba507fa1d641fc17d90a8ab13084c2d5919aab0f0e4c25b8506ab0b194434f5583847e08ec3b255819d96147499e956a8ef713cc3bd557f846a08cc16653d989e24f62030c11900c155f62a1855702e155ee0ae8413015155e60d281a1059555de27b84b905160b2a984c4ef2611558e1959562876f100c1fe85e1076d2b1623b846b158901c643f87df05f901be256856310550006037800100e155d64ca899324954fee0ab93faa5773b2cab592bb267955ce08d808705da0532ab8c35f0de6046c176919eaadf034c40d4917922a245c014556d823201e40a3556b820a45029bdc48726f51bb637986ed051155a628f84850b29559e326865516f95596245859509de13cc22e8555031950fe2b1943eaac70ca41968b8ea44b1b5491254698ace51a2433c6d510cd2e461988b90a0d3157483454c7853e531aa60c4ef29813cde1478f36aabb1604aae53ff8bd64ffaa12c72324dd3a4e01f8e92a7e71dcca1253798ae64de29cdc52127e506ae287939a832f065c0d55531822e4b4aa89c56d22e9527628b9512a5a319c4968874ea47f1c8c199923e8fc30bf43f087df240e21fca98446188c2117c1e4949caac3161c23c883d10be1a8a8dec4b52379557e23683bb088921f6204856710f9557625b83930a521b9c283547182b251c2803c159200d556e289850f141944068629101053a4092aacc27b1e1d555e043862caaab16f42d795510cc2554e1c883950ae6126421a51238daa448aa2dc55d0a161b54a2d84c4a953146ca54496daaa6193432a896caaa727e4327895caaa315cca9d554f8ae610ea765c5711d95553692091f6aa97145c2b492a2aa930e541c9848b019a1172aa3c56b0b2d551617986e70ed65322aa1c4932a51550624b8434aa7f1cdc2ac53ab85e614a49d5553d8daa4ed2a9dc391072a10eaa9cc493086954de7878f43051e3c6aa9ac1eb036154ce1c883930a4e100283dd48722bd3b0e761907aaa63055ca97c3392a5b1d34a95c4e90301547e379951e93b754ac234847313b554ae4f5846d13ad3b2e28e8ecaaa530e441c980890a4e0ff2a15c391072650aaa93c51b2a4b15c426755238a36133aa90c529096e0e4c375951f8236141aa8ec2f324d9546e13d8f9eaa333bfc14b8efa84cf466c13391acaa2f27ec4f4839914252176237931110ba1a8aa8ac76727954ed62b293b50989544e2b484ceaa2306f41a882cca7ff132c1da53c38c3a4f0a31ec5f90c7a171a3a1c5210ed21b9c9f9876327fe1d7a39dc73b0a5a1d0aa87c64f0d3d54362b694caaa1730d45ae8c18aa1314b429c9228aa0f1eaca82c8870e9d19f619d8339183119de33e86770b8d540e0de82caaa0349d44e454ff907250322c7c3b508690c6e0d281a3063506660cc858ea9fb068c10985bd0051369697e91369abf369410b8d5ea9f7055c99754f98c521dd2a76c1e729d953de2c0857d0d661dd2a7ac6b104ed53ce2048723297553c652a94ef86562a72a6dd4db17511de619c8c6e83771de40dd54ed8bfe01540e354eb8c62)) (q (ReplayFast.packedGroup 6 0x1bacbae57618d964a22127c6d520d109368ab93e5049a093c166575f8ed61b9ca03575d85e255e2ba9d75328195d6e95e966c8c37188430d92bc830749c48bf8182aeb35d6419c832b19f55d66658833319a15d4665c8671196d5b0e8a887190bbe5d42b49c5610cb5471636c851b2389558e17092f8a9c3558ca70544d8a1651329e3c50b2d851bbe37793c68c7310ac31c543f8a1a50fa435c52910d548fe2b0923ea93305e4a4c53f78af24fda3d9c6f30f65519611f95d8a83f5a4c21a53bd8dce1daca0f4519a77a1d8a097c3a107524bfc28c937901ea04048e19465025d1d4e2728752aeaf103c3225755a26e1574ba9c83924825022adfc5612b7e5932ba8c6c30db55d3e2b096c4aa5f055c938917f0e5654baba6c61503555d2e19986712e495bb608996ecae930cbc1998ca4adbb1b9cb9654958baa525299fc58d226e5b72561c83d10be210c3f8883924822b0c53a8471267d5d1e42187f124215d1637397438d1a5cb2ba0d137106e45fc89c853910cd5cfeb7c956a8c3f187c38d54c3a98601041da85eb0e35060e0c181850a724562b9ec0f525715cee16f8370ae730d44a8882cd03820242b9bc5110a16344ab9ac3c307f55cce1699432ae63146c283572f8cd65cb61ac93eaa67f193cb3883710d461b2c168933eae5748341b594238a72508c3f457298d025452b93c6290e395c968bf92710e9e1d4429c952aae474b9c3a657218d8617b436d45fd86661f9c3f7886124e24ac42fe9158ae3f1c8cb8ec2d325255c6eb2688430fe20db2b8cc2e12e2f144cb8ad2fd2c995bae17796eaaac31834ab05713872e52a2b88c6d52ce15c3e2b0850b22455c3641b858caa9b553441c570b804e00540855709802a171a964d2c9025d1b4626586d0ae0f0c0416657058bca1b6ab81c7230e7d49969328134ae0319ac22256ff897612e414456c78d1a5b1ab6fd6df27d55bf63b386e7261a1c5431482f6adf74ac4b2656f98d96496ab7bc51305b650cab7ac20d01515bce8ab824527c95af620695caa0bb5af482e8ce6ad7b11e4b5e56d98c9e5b62b78d2b1240e523c297932eaddf144c087833b0dc6505ca84852f22895bb63719144add71bac314959f0e354a7e28d929eadd3144cad146d1a6e610ea366c6210e35169e36686d10b4d5b9e2b0858cadcb043c0c256e38a26593293ed27d04f95b8616882c8adbf19aca8756dd88e22b0ab6dc41101515b66238869ea82b12dca0a56d78ac21cfab6acb4f08da2d02b69d1610ab15b36b668a9eada310ec21b840d09513a267ff903d04363a22b67c11b05da540ab66c47915515b2e2b091f6ad930bb4a8856c7819a120c206845ead8b456c39f56c38aba1302b32c40d2cca118a32dc7290903193c39f43ab896a15fc20684810cb60eaa976c57f25d9139e40a917f0a7214d427355c581a65712b60c66b0d3d21363fb884cac571a349f2c40d08fa4f921d5c3ab2c5524ee2e3916712755ac637983490ec54e7e236939f01d5417623c96b0a06730ec0754e459c8a40cc0e6905cad7f0d7cac182ccad7b11c467056bb8aaa05c2b5cc3c70a0d5ade0828144ab7711dcadd539589e24e529c1c167270600a2b5ad2c726155ace23c847719bd5ac62368cf88637057c18d56afaa265aba26ad1870f72042426a56af892e2f742aa93d4a7ff01149ff56ad90ae0db2ad0c47904f945268a4930b0a5e568299ec4cf267a491a4abc3bb297a20dc40a8956ad574fbc3f756a98086461a9ebc48327ad5a9e70a8f77039a3e1ab52c113065e0612b51c1a503420b3ab50c2452c41558e19995628d433894350569fa3062c7ab4ec1a503460c4ab4dc043232d5a661dd846707b55a5e1ac8b70ad2b179c2f292a2ad27179c3305691866a48a2929c5b30cc1333e929847908da333a929ccbb08e2330269ad25308f211b469a52539a3a11c4689458f8ae64d940a292530aaa01f42d8858ead1b057cb465253a4a64d92b47c63b10395a3618f8bdcad17159489156898aaa05d2b43c5bf0cc15a1641381aaad07019c62556158aca58528ebc2570649016e02d91d6a453158491456818d661992b3fc4070871568e2b095a2acfb149c2498402a7ab4f5421a567b892e19a2b3cc5af005159de398964aaceb10342418438ac4b589441c55e58c9a5792b39c6550c9a309a980d30106e101261d68048ace3193c39d561b8846586c39c4049a3de52ac024566fa4f606029e9c46727a559b69469620acd706f4379835f059959a61d08ecaa7c3428428e81051d9605740ad83ad00524b849f05667816a002ab32c4f50ab1598e1d08519238601d41fe56618c9e565ab2fc15f26c959761d083feacb70e8497f93792c0159662b29288acaf0d6489a52858e524a12b2ad27d2c99594e23f8594aca3101c222564f829a052416681c129cd4e7e9cf883aac030ea4b00958eac9b1584998564b8d025882b24ca3108de28d2b23c10f244959163469620ac87159c39f853508454bce23492f2ac833b2cac08105008205123bcc33b0ef1190e3218558ac7f47bc0a556378de60d549f5556d8a4e04141d4956d1d960e44b1b563d864205bab1dc3c1090e0edab1cd1c3080158de8b090a0a8b3159ca2c56358ace47dab19d0b31e9e0a54817563185260bf2b17d2892c5b4bd41b546438e6245e418c84178c86105ab15d1670ab1) (q (ReplayFast.packedGroup 6 0x17f49fc8a9711860dac543811b2a220b7c53051ff8e86293c2268acf00ca2b2c8fcc561066617f4bb24743a3f20b440328acb0ac21d0c51b851325fa4cc28fcc743146e11345678065159615842899331106e49c4a128a8706ba048c37582cd037a2984463c2e525f9230e226964a8e8745cc3bf83572fcd1b36177966a8ba720dc8bf8157065648f408696e0889b019456593bf2e3228da1e5d64d01f3210c3f891f880cb5fa4527806502ae03e454397e123fe44e207cc0f9159e0f2c530844d2ae228da226c0f9159e0194bf48a4f1192231497c82d10e850f2e03297e9149e0f2c51b82e525f10f2e07c93bf159d04d608d96cf285e01dc14585b509721b1c2838559089a0f2a07cc0650d9a1bac39497e9149e0cac0ab87e12a5e09e43f3836b2eca0b7c51b96cf14c10196bf88acf2fb22a5cbf88acf0e465fa4527833306a201941779511023628dc17097652fe6433486087e90a5e1dbc1909241159a120453a4065952e0d4453097f1159e1c8cbf48a4f0666230c46382df06d649843f387e90fd613a426c86e10dbe5c9492092c7241a14bc0aa81532e0647dc31785d32fea28dc098813501f2019400557f585e23eb2bf9d511021a046c90682e1146d5fc654b97ef8dce1da499a57eba6e2171abf4d7eb152e5fa49318a86afd35fa456787232fd62a5c949871f146d5fb63b79248afd747d436641e783ce0242bf4d2030dce1da49c797e78d9a2a5a424c8490e5a5452366ca8706521b3456793c5110e1fc4bf046cd8d9a5f8e2b68596afc32a1cbb7c2d32edd1b365438acb2f621b3451b57b18ac2144cb5597b08d9b2a1c366964bae3e2b3a3a1c35f0e854efe3d986cd15491ece46488c52a8a1dac9d585df277e2a1c3d985b50db54efebcc8a4f06862a5c9d582f3119223149df8acb069a1d0a9dfc561066a055c365933e8fc71ca43f1533f8e5209ec3f1527ba4f64efa561c8630d3d1b36bef8a4f0d9a5f8454346cd85e25f9456585290dce1b34193832b23f62a5c13f8af92c42562cb25868d0ac22b34561933e8d9b0bc4bf28acb0a52232446286e72fc62a5c8f5963706aa1d9c8fd8acd0ac20a041b687e90fde215c92092b10a721cf42c3933f0d962ac436681dcafc7055c178811b0ac2215c1b582df2cd62982bf0ca4f2e3e2b3cbf085292fca5f8c56557e58ed25432bf1c6e7065e044c169836b241a50cc3f387ef0a5e1364288917f0fae4ac42c68ab1030a0abc059920f0d960a5c14c97e30ece2b3499f847722ae2aeabf1cfc70e2a3ddc78683210c4244babf0ca4f065e044c16992f7152d5f7e1b19172afbb148c98e57dba70e20dabecd71f150d17f63f385fd10ae49c49c2c4d927095f5e1a99172afab048c1ef53ed86ba4fb2be9c34b22e55f4608c807922bd5f3e5e98a4ea5270b6c94951fda3fa4c7abe6c10d098549f6170851324fa0daa900c2d32402474a9cfc51107764e7a99ed1ef26794b0e2b491ef25855f2e2ee8716a6370e2c98d51b1a36220d2be4c05507ee0254a73926d023653b2be3c6e70ec55f167818fc5053e3eaabe1ca6100ce2ac2be0c41b07a20e6abdfc695088211eabdec29505323dd26c2cd851b06141abddd7a91eed16ce2d9862caf7308a40d7405da36a071c02e8506a9eb08b4a7a50ad802e003c0485029a15a3c4c8148299200542b68568f2f052e3d2a856c2a1052a42b2bdbc1b700060802bdacfc706ea3f42bd9c1232aca155c0ca57b185b65dbaa21c2db2885598e24983a925fe0e849bc81012cc6563aa33c34b28cd484e19d9212ad5f59ecb5753ed8246036c0c94545891615120a4c14927da0512af7d56b1d9617ac08285710a3a0514af78668a84714bca1152bb8a3a55b49f092baaf5f0d748b957ad820a52923edc6e30fb55eaebd5829b052a428abd5cf45051e3ce2bd4cf0d052a3ea2bd1d7a32f4f4b7c255544ba8962a62bd2d02b1e9a0a5485743c387861002bd1c5250a4212aabd0c285228e03bc0a3579f8f7246b42f18400884b1024234864d084a1632bced20925895e6e0118021002e5262bccc1172581028629482f3029a0524028803d014159e60cf96792359567628e81072b395e5e3618286af2b012cbc9c02d00d55e462e7819907361fdc3db46438e621604321578f8c82084ab84d0ad20520a3c86356d3828a053408184f909fe0464b694267833e5c24133578d8b060564a0a578b84f606a48014dbbadfe36eab70c83710861f743f882fd06d609e4b7055118dd60bbca885387902a49c49c3578986661c8c3a7814f265d5e1e1709224aef30ba4975540386921bcc3b5851b28050dce8b9947d06e64872ac4c5290e310896a9186da803f089418397790516007cac45785807e06ca788cf110532406abc1c15903215e063028c36a41711f4905486390b2218c40a92b10b1a09f429584d708895dfe2bb855f27b93d767ae90e7053640fabbdc4b52ef55df69a495c72ef712e436d55658de61d929c3c44b089213949c34545819655942a0854508ba140c0c657798022003c1838225042616ec14551d182be4742bbbc02d0b9610841e9839aaeeb0bcca645773a5ce5092bb8c7f12edf0ca41b5576d894216622cbc5210ed2165abb5c6e70ece30fabb4c6d52ecf448c26c922aaecb0ccc57241838666060aadbc10d0a0656da06cc0d92d795d8e4bc975d8236) (ReplayFast.packedGroup 6 0xdcaa18c6eb05954e3608b80db18354b361978335196d448e373938ca0631b9c9c74519a8e61462653c62b2f9d328e3738769271d3226274934298f717ec3164c27869a0bcc29492cc97db032460d4b8d822e306c1209172962f045c60d810301fe4d7a545c5650a1a448a3f0ca8b0fc209745f647e18fc231ec0af97f719122e3458b90a11946309c6538caba26e326e4218c938fe25cea613ca8b0fc231ec0af8b8d162e428465181c90ada45d4b13852322aa49dc64983b1184e199464d9187073219540d49030971b2a2c3f08c7b19564d3c5c64cabafee32241729431066632acbf19717194d50c608797f719120b9454587e118f650c4b138521184e4554b058c9aa86350c465597f719120b9465395ef8ac217f41b55431821e5fdc64482e52fc6329c28994309e0b55ac38395ee931f1ca4256853b28111f8639487e1171a263c65388671946146cbe68f04aff7043419393c8af9b5fdc64482d105c22c5c082921c9e0b5fdc644898f194e1ca44338ca30a3615843f08b8d1e0a4a24365956b22822c5c07a85132c9a20ec42192c70fe204c4be6836a9e0b5fdc644887710f24ac43f8964d06d6144c1939173162d26461938120931f15b44c785971955263ebfb8c890fc22e344c78b1705c215b40ac8729065a0dac93087eb09d2136496392450261263e2b68159131e264408b8c1b019e035492581708fc35fdc644872905f205ec0ab832b2ac62c5cbfd8ca72fca32ac1b2952f0fc21f9c436836b05260a44b2c8f05020a328abfdd7f71912558c58b87290ac2219c651956b0d965fe6944886d10ee45fc958923d09b65932bfbc26115155fd60ab9228afe716a42fc86db0e295fc62929348afd3045493657e78ef60532bf0c57302b24f340b857d9a7c255b4ac057cf8a4a100abe1c5732b355ee62b9968908755ede0d281a105895dd60b2873106b60c6241ac5f70c665eda2cfd1a7087a46042cf88349fdf13ec277850309ea17ec0fc83eb0c5939160fb862c909321247f781d51c8921260d381db1c8910ce2b783a108651af642486bcadf70d8c06d87650aa6155c231850303295b868f994f90e355b0e37582f10a525b0ab55d6ff127a1b1c2ac5329a6524cc2b35c8030c76478c10953ef894e460c25451cd8a1a4fba2ebc6310bae026c8e656538c6246c2b27c631013602c48cc8200ac9706940d1831cab5712e414555a383f2051299fc335267d547e2b3850d073213044128823102221ccb2154b18236593aa00c05529cd4fce208924aa7df03d4b4553bf82ae4cfa9dbc157268b1b5499f5277820605c2929c3d32315431e2c0951ea01b056448f891d22c13cee08c91d48c0b0d8c1ef41c7838e04f43024e298b52494a620c5810eaa56aa567c5152885075e28d83b483a3075c0e88fec959b3cec9a290c695972b2c149829d20052b2e808829721292aee0f6919295635dd42ef93aa954b01cc044813d186d2a5e29482f518812a1e4268612949f04fc5274a7583d25ee2530c2291d25293e01e81f501be577a51bc3070515175e2eb821d2135232640a9271255613943a548c585d61bac16447638caa1934632433d8a26295a140c11b059108262b596528143019455280a1063e05bc0328aa50ec628dc050815f063e0bcc29488c9118a040c104833d0dd6046c43d838705920b343b8828100aa078c566809114c2293c3d482550c4229d48c3871b0c9e06a42f29024949f16a42ff86db0e3508260328aa50ec628dc050831f05e649dc5438065154a02841a18acf063e1d8c51b9531149e0cec9e2887f24821ecc56585610e461b8c0af82f3119223143b88acd201a12045588a752fa2492c104837d276d1d8e3d98acb00ca2a9405085130ec62a1c16b8a97157603d40af95a3149e0d049db80a100ca2a941a082372f052aee3d98acb152e144c71487b3159615840328aa501420d0c56787230e7e02840328aa5246e15cc55d864d159a456e3b88fc69c531ecc56596fb10ed2a5e0328aa5063e02823b1c065154a5f3c71480f5152e1ecc5658065154a02841a18acf0e465d3c0508065154a0c7c175833d246e0e1c2b987710ec538a654b883b258e043c3d98acb0a2604c41718a6100ca096c5524a978f665b8c56547b380ca48ec5524763957619345664347a2b652c2050ca970ec638a40328aa50f662b3c08d86eb05d623244628345059209e48ff8a4f068e02840c951ff8e56055c19c87e09c5328dc8ff87630dd6019455282eb152e232446283451c5206f416695d9058a13cc09186c3259a293c9f98acf02ae4efc5654e2980ca2a941a28a370dd60bac46488c51c5214945e9923b149e2b2c0ab92cd159e4efe19c9228a59b1daca004e29946e29841718065154a0d1417597c3012a38a45588acd0dd601945528bd32476293c565833908f22b3c707876b280e12a28ffc06504c62a92038c72b066e01c23b1c76323fe293c03297d3154947fe3b18a87152e0cd40ab8a9700ca2a943d98acf11871cac0384763952e1d8c527924d150d1d8e5438a3702220b5c54b827b0ec64b345674763952e2a1c0ac8065154a09ec46488c525820d3c2798505023a0a143b5875f0ec651b43968175064629d49de928d159a52fc32790bc80e309ec038931e8e875aac1b6444d89b24fba032d1ff146e1d0c527844d159e019456585610666))))) (q (q (q (ReplayFast.packedGroup 6 0x4c12538c51b228129be6168a7114dd3cb67968fa0af0348ec0624a7190de5f942b693a52a2655a453c8a7114f629ccbbbc56729eb11ac32687232e0619c4464886ca9b314eca344c4d822e306a622c11701920632537ca6f185a54343b78c4d2fca313c39197dd08ca3cfc2458c45188e50d632686711192216434f4c2da86a30b49d88c4c985b50d45379435185a4dbc6224c2da86a53645b994f515f648ec062934f274230b460e946905b65dc6bb88878a9b353d4a1a864d0ace1a4420c8665247603147f28769189e54d424594d9188d54d6290931ca9eb50d453754cf81b64c52a1ad4cf247615b4ab494352a2621bc5388a73018a53d43bf8a690ed20314b8f8a7aa9eb159c326856d1482165c53d94d9ae9621b4b8152e7a5ce1d3aa67d3a52a2629e29c4c1230dd64e22268c2e109a151e61b095d4a8cb52aca2851aba3565e027c6c85305953e0e2b28f8c83b33e0c0ec8f5ea8af03d40b754058fae44fa990c28b05914a1e2ef8efca37f0b5c7ce4127803a009c0939586a3031b5407d81ab05ae515a7c8c51b0e39186e37385250c361c727c6c50d09893c2630a944c9dfb1b9cbe394050ebd309e3738c269cef15440ba4e6f86be0d3417b4e51807a042a703c04507610eae2b783aa9bef0d2c090484b95ea044c56c44d5a3521352423c329250d1ff63fe846d26411ff6625846918891a962ee86a50cc11fde2e783cf0d2e1fdc1cd419b8c6a1a9c9b940e98336080c3e187cb108e00240ce404781d2011c3fe4533abaa1bcca324047808e14cc10d85a91cdd18462f986113022212a55dc6950bee110405d86730fca1e62023c0e90ffa011c299821b1ce629d610a8aba8ffb14cc10d8e62808f29d4299821b01d2011c1e98e6314c237da3fdc51d25451ede9ec94c88c1f0a7c7ba40478a6629d43db87fd0baa086c3238215008e461c5308e79008637dc72880390fea1fec8d3884f0332399411f8e770d2617cc30747fd8a66086c0748e628fef1fec3fe47bd83aa381a3dbc533043603a43db80311cc6086c0f58df68f6f1edc2fa853304361fdc07487b70bea17cc3de47b79dfa14cc10d87b70fef077c73247b781d21edc77e8ee3047a3d7a3dbc1c90f6e14cc10d80e9230239940ef8e628f7b3d7c11f8f728f6f17543db87f70f793bf60e48e070a66086c0748df703d6398a703c5f507a600c42ea979103321944a674a758c8e2132418c215230d1ff6427860e807300e48df45a9842a458a299c0e91ec2085429991631f2114ce32380e91ec214cc41881e91c0e0e5c0238f990ffa16a4733483181d23d8410a883115763e52418c0e91ec20854b5485331c0e03a47b08215230a3e4477e8e672eee1fd48d39187002246a40d78f990b5a1ff414c8f8905120aa41598f79037301342fa81d503711ff6c058efc8f1308543bbc03f230d14ce0748f6103cb085474941b580a604f404640e984320874733406d83ca14ca023c2152352514ca2881c90056011c01f883129ea2aec0ef81e90f123e5c7848fd3231e3f74aee8f850336026c1c585f5009a01b43c191a70eee536407482a9036a3e923c4c21b1dfa3e447ca8f8b1ef20f4cbbb812b009a1ff43c4806c9063072410a8e511cea39bc6fb8abb03be07a42ea8e731cca39ac1e985f5009a04ac03687850f121fde3fb883107361944308484d909a39b21cec215073a3e3410b8a74873b0e7410a94791d2653d6709821b1c0d51e61ce82150bd251dcb408e14a8ef00fca9a4f8d9ec2085410d8f8ca2fb57c48be8170950f16ec2f283250db615c40af91a2873b08541ce8a870436085c7c6cf712d023dda543c39d042a3d8453ac21d1f2e5a047cd47f38e2a1bac372828883ef0dfc0fb94f48bdf3e3410b8f66873b08541ce884d2bea05bc1cec39d0bde214410a85a90fe617a453a8a872d022aec38b4a878bd2199c2dd86da8fe7086c428802d00c608547e987f30bda29d455d91a92bba3f748c781c903be173c7c285f5009a184ca3b806c8fe7086c78488511fa6603c7f145a9842a16a21cec5ef10a208541ce85a9a25e17242f49478873b16a42f788511f2200b410a8efd0fe60e74c078f988fe721447c88f97301a175455d91a90392077c54345a9b02617bc4288f91005a08540f48a75230e16a42e485e30bd217b4a3c800d1f2a3e5c7cc8efd07a61084bc882991ef23e2415987f2b027213410a95f502dd5336a668612b023469c0cc580f897e0282c06c063028a3e5c77e8f991f163e440958421097e2d0aa3cc215157600b402191870392077c543821b1fba463c7c285f5009a51e43094a879f2e3e547c88f792eee0f4c2fa8a86b0170a7c7c545ef8bde17b410a851b233615c4a55580983d21c5a8c7cfdd07a63f4a2f7c2150ae2463c89785ef295121367e0821b1f19166e20e8aac873b17a48d486650cce072434885bb0db618a425e8f950b9e0f4c1ce884d0b35601e04397f6ad93146c92355818a1e58528acc11b2d91451619997248d0b56041d844e189c2137c8a245db90fe1e9439591592479065e2ed839d0d0a065a9bed37d02e14e8606493a0b00b4d1c28351bb8dd614a48a891bb0e31600e199952f256560060ab966eafff041428e814aafef14a4bfb57fda44e1d3abedd7db28195fde17a814ca60f1b9c98357cd822e2fb2b8bc615278d51ce2b881050a3a) (ReplayFast.packedGroup 6 0x191c4fe88f9120d1f562b08729128e1b9c3ea88ff1e6e20e4920873f0c8e23e44e2890691f30e441ca94692a9e23e279bc0eb281a23de47b846508e250ac48347d58722146ca5485710d96133c07a928910821f5443c4a0188d25dfc4ffc8372dcd14ce16382f9054a16f42e087290ac21cdc299890b065a0564bc685710ae623fc47c850b08d21024ae6944510ca20dc47584e506ba205480d45338ac21ca42c18529022e561c4ff8837107249c49208a01263e14cca048a1293ff44dc2c1952107223b2c4c2971f1425251e08b955c8937126ca1542c7928e3cdc8f4832d058e4b2c0ab922913fd4b2e196893109c3144cb8d42c7896e0be44a3857d054a15b4a9f81510a423cdc8f487290aee0b1c204856729ea1384bf6893489c30cb42ed84e110550b1e25b82f9128e15f4152856d2a7e148479b91e9072216f42db945d2ac6249c4968495099e1a3c49a816b058d1256290876f092947a6ab189389e6f17044a382f90b7a1cdc152978d0ab615b42b8857323d2287c50989fb2f6226543a085251e6e27a4a8b928126a204ac9cf51e9928e170417c85bd0e6e5e342b6872923d24a4c3bf898c893f127ca1551e9865a170417c85bd0e6e5e342b8856d2ab65c6a80dc44702464e4a275c11109d64c7a79bc32728e2236a6c9c2ef2711281639586710e9d280636e86eb132a0cb43a64947aac6251c50097e31261280639483910a261584b26883924824a2436594a92b0224b24ffd563126127f637389c4928f0a94a2e8946938b1d9c94e495f8ed249224a3c947242a251c4af8a0d2ab61b9cbd8964d130a20dc091984723d20d8440a85250aae57544ee81950cd611b4991494792be1b9c3b48a0d2ab65ec4b2689851086611c3f887112712251c4c0c2e506e1257e28d895f138a1da4373851b308e1604ac3810d07220e5425b80f5130127ae13d8329212d27162c086e70a36561c086984712be03d428d8391072a12dc924898182b252a42b885590d961c844c0898d0a260b84965964c93030b6c194913b04f61f343e887dd10e6494417e495f87225492152c2a5140a5f8c4af49298afa15b40af941491f71bac6c942a5a03623ec39182a52b0227f2152c72312be0e442b4954b0d960a9439e873b0ace191ca9d89ea854b257c28b901b11f60a944e2886d10f249c43f8942513021bacc2397651251269628d86eb2b0d257e4af8a05054a271480d88fb13fe144cb26883724e250944c088430fe220e430a81ab2eca27f4494851b0e81257e4ff895f203623ec494810f26d626943988581054a27140af94150ae25e1c4fe495f93fe4dac4d287310dce3cdc9c7835b256e1d9c3358a01203623ec289855b266220f442f82050ae6257c4f584772a1d4dae373901b11f60a944e2851326d624a439497b11302611c28d961513f94dae80d88fb054a558c4e2527582be0d9280dd01b130249d450282a52e3e271280dd01b13fe15f4a905275a0365f944ff501b87223b2c4fe82a5138a12dc1c9852920362814aae90c7022e2604ba08928a0370e4476589fd1e871c8c4334f378b060594a0a4f1b9e1e54dc14882952035364e2be85212b0d0a9693a8981054a27f42e085af0db61b5478d970b1b26548278dd27513023c6c8a588fa83e707ccbc24f1b8b5e170415286db13fa1b5400a80fb1e6e3c6cae0919a9e6f49d44c082eb054a27f436a85af0b821b6c07d8f43004e3cdc7a5831f051549d693a923b13fd49d615289fd24ea507447d5275a4ea281415285c10b5e1b6c9d55275854a27f4285982111f61b5493a936b125203d4918582193fa142ca16c0fb02220b5ca1654b5868252d2152d23b13fe0a944d28343140a1c8c2b08263140214cc47d948f2e9e193c12a895e8a670e4476542a5a47627fc28d82a5140a538c494853313021d0637598468a670e4419b98211d9623ea152c0270b820be414582a50ed614cc94889808a671dac2e082eb069214ca152d23b13fe146c25b8393054a2604375984712520c7c4d294e3140a431cc22876d14010a96152831f13490a9613d83910e520be401385c105520a2491d89ff0ac200542de80230b5e0c8c76585712952257c109919b11f6548c36582d701ea0a9473e87d10c8e1d02c23c5830246561ac22c9ff0ac223eca47883906460c7c920895f0cb62692c21c0f5229561060de8276b07f39fc74a82191d6d60f61958cdcb07708a48d458398fca1f1255dc62f157560de8d192ac807317341e98038b06b19342b3840908d603ec9b0583387760e6443e57538ac25d4ac18c0f508170444a0c43bd87760ef4205582f9c0e05c298cc3bb07321024b4c9319088d60b695896e6b0571b54a2658298daa1f4ac13d64d09b24d0a5edc52317b65f72c12d0070189608e33888c8afb711c433897daa4b34c7c44087d9066e4962c10d31f11021f6492cc6e324b1607e06d84a4ab33566434f581d865e0ccc614581b88060ffc1d291c2a3bb47748f7808ca7070c6c9c153058dd60bbc98258198dd618a4177871cb02f15c40af81772b1e0834069957ab02b057c5ee461b86921bcc175876b0c361d7ac09c36328e14966088827b24b1604637393eab01f15c40829356b01b4f84b2042e985d24f9ab5fc6f32d7d602e26d923caf231d9cb0f57278196306a92ec33122660b6c92e53058a421dbcb934c2d89b2)) (q (ReplayFast.packedGroup 6 0x185403288ab284a269661e88da80cb160c09189a5035601924a3c583128e54c4a9088db116e5c7c45543bf877e4c6a988c31f29694b2e0b2831f02e948f6487806f1161468633886e30e95406e248942a921f554c80d806f121e237c4ce490f854a01bc80d89b508e2468448788f1247a205441b94bca47b554432387d508e2144caaf852b0b1220f48f4c85f0d3d1f5633586710faa26e28d0d01b00de26648d0901b00de243c47885132aa6237c4ce8ccf297a20ec96391e9021e1dfc48d51e980de0e44170813126d203d48c489a8a343406c037890f11e2144c1c889772aa6237c4ce8ccf297a20ec963944301ea462407d89a8921f406c03782a5121e09844cc490faaa626d4aa1899d08da0e4476589a9281a210c3f8883724e220541dd890f12ee46844dc894712360cbc987825d1281468619892d0921f554c4da9543133a11b41c88ecb1352503441b855d0a5212dc1c98741218e243cba589b8921f0e441ca85292a86548443d9573124614f4031890f0a2211b407584351076126499589352333183498851898ade548a886c6e70ece4e3a85bc391072a125c2b58434a0375f0caaa4c3d8e6216041ca84b702be30f27e6c8392b993c6e23888d49e231ca42bb840929b13c3e2b68391072a16f42d795410cbd276e81e8edb042e4242432d2272e051d4e09181928c2f5274a29954a858f0d84bd942678a16185a037c06f10ca0b1c46d875304ce224415282551146233c28993bd11aa2716238827d10724904b4942c784c201ba146cf1b1e1e0a4c14b8f1080df21943a982c7054a273445b89d513b626f4236806f2aa2191c39485612d8a52f2037c753058e27344e0855f054a10244ed89bd08da099c47a857707221ca4146891f02ae462441c924100de2724bb094a8851b276c3739203138a0b1c4bd82f9004e170414689c1054a1d4c4e689bd08da16f42d789d10cbe128c326827b216d276e13382c711ea1d4c4e68513054a127c4e884710ac2162441c924111be51a44e048df87220e542b9953890cb099c3a982c705f21cac46f89cd11ea22dc289901b123e1dfc4bd86e3066e247c4e68745054a005400e900d1f9a27042af948b13a2127c4ed88649f9b160c25b8fcca0c320dcae6501b84ce0b1c46f88f50ea636c44e648dfa036237c13088ab17a6225a46fd25911bd21962af8864a037237c3a98db11dd709844674db186725fd246fc26704c222423eac6e70ed65182191d06120be110477542678faa0bcc17c80270b82237c154828d0a520e4400a85bd0b5e3b2c133832323361b6c9d587372fa6406c6d88b5d2ab136c617c80270b820aa414684fd0e320ddc13d8db084cf16f42db87d511be443417982f9004e1704154828d0b5e099c565cacb2e1144361c88ecb0b8216bc36d501b866a0cdc49c4b5d872a12dc4afc16b2341252636d87168fab1f5416388b691bf1f5416388df116d23ae045862b2a65237e3ea82f911be23ac45548ff8ed65f1a475c2f30b82009c08d86eb2641237e1a288aa8fab1d4c16382a504c21f52461c29b1f391f564e683910faa2704aa189bd08da3b2cba989c88fab27341c88ecb139211a4ba94753858e0be415285bd0b6e16bc2be87532a4248ec45b8f3f2eda27044e8865f0c9a5f9447c89d50d1e247c1b283390ce244323d3c34b22d91d4e163875324760be447c891e8ea70b1c152875324761e9a3d9c67130651e9e2bb8157081223d43d387a50a421a244af89d48f4f159c3948391248201bc4e497612a951d4e16387530a4248ec8aa88b68ea748ec4e045338f56221c3d388190ce20ce43a9844a858f14cc290857d11fe237c0ab82c70f661f5447581270dce2d7448547d5865623ec08698008f6714cc15287b30afa54841c8950d1d965f943b789850fc226542b294f511563cfc4be47b38a6623fc46f82a51292055c19583911d96230c3ea87b291875f9479f88c313f5372e8cc94ea92931ca40ab85770812252403787a52271263e3b4876f144525261c8950d0ed21dbc7658567142653d4507453391fe237c29982c7054a15dc48189490812159c0ab83911d96263c50649498a6627cc4a48a1b2aa6233a4a4c533058e240c47f88df02ae0cac17c8949240226324a4c6910a520a942de85c1096e009c1c985b7218e548417886eb143e1a3c338828b1b965b3c496c2df129123fe29982c7125a23fa7e6c5732a7d24b64968117183603244674f378daa495a496c2f911f123fe17c890311f314842c184b70ada056492487692a7d237e152853312620b1c46f85d3126a00740118015004e15f4a90891706520d9c17c85bd0b6e5f9449c868f06ca19c47e647d58aca4d122e9c76f2a1914ce15285330faa174a47bc32d14091f56394856111f20cac0ab885711ee0dac26d964d106e20e43ee87d491f323fc3948529072200540138023003a23e449c8837065a495493886cb263e245ca90853d2546219c49648ffaaba04341c984b70a52431c00a80270046007447b891706525d1c47cc56101d6163449184652a52225a47bc5610e520cac0ab920d247a1e943ef87d5a4820bf414992888ba714cc16382a511be055c3948561247e242c37387d5106e174c8bf913911d51f5607588f70b19174e1af85d28a670b1c1528533128e160c39485610faa23ac09189a511fe3cdc41c92410e7e) (q (ReplayFast.packedGroup 6 0x4554b138465124e244c464886d28b1049e0498389112d024e0498127093610942ec89d4893701942b6812701260194152842509361dbc4e888b70a4215f4250849d2a4245d479f897b137a484c4e044a188ca165224ec6710e4614841c8849d1392552c36591552c4e270406288c910da56b224ec8f52a2645544de98351381126e90a8064884b48ec032412781260194037923b1331024e032806f084a024cbf189b881271094032857d024e548415280930bb2236c24d90b713f5126e48586910a420e442de85af083254d424e849b2a96197c92487070c9a0b847d9449b88321a441c895171e1e589c4b68fd2812715f4a908391002a00744c791eb1216288c24a849b260a27ec4f4894d0126119c03388db09424644a8b8e42884b109403281270afa548403782a5002a007425888f1136a125424d9305133e26744a0809308ce019c45884a11c1d12c603281270b6e0ccc1a885210962148478791552c4e25b47e545b7884a019409383330afa548400a801d11aa22443b7849b260a023c45d889b00ce0d44720442580ca049c2be9521054a1094448974b0fce5d92212c0650a420a9403781270afa5484199931d08ca19c43a287230e9e21fc441924110be543c212978911e2589c473442580ca15b42be84b702a214bc212953e824f0194290806f054a00540138023003a049c4bb85b72b7217644ca83330ce21c8c3a7887f248222acb13915512a251644be45d9afde01922dbd76d115512c6250931c824f01941c4806f0962049c4dc832f0afa12dca128885240e15b4a9f815123a5049e290857d0dce1da4a86812689630194bf7832f00ca14842be83892e3e12c4093890b00ca14841c8941d1426552c37b9248896324a439083911d96284c2b286d505a658b439e442580ca1484b13931d22aa12844b6873e840b159479b406580ca01bc4d68425143e0d64032806f135a109450f86e7054a448c9f587670cd6286c3988581072a12dc0af8c3d040a15644f989670ae211ac506958510b6490436a95ac884b01942128eeb139910960328389126201bc4d684b106660e442128a0d0ae23b2ca9189030b4f03d426ec10f05c25d94aca87eb09b25ad2212c7232b02109448144b1ae3e2632212c6eb06a254848ac82f1125a37021c4c065084a12c41c485210e8201bc15288b11156328c46d84dd2762235226ed4251106217c3389777117e15b4be1859511461194a8744b1871212c491d88b689630194212c8cf07130e249a788f8871301bc032934f135901964a3838900ca4d3c212449f86b651c2212c06f302626e2032c2a500ca251c1c484250abe01bc26e85a7096219c44da849f133a03ac41b9271274250944bb44b188d2157c20493bb09621d4419889770e8214944ab899c8b4f0a9403784691332169c391923e8b4f19c413a89b489bb251c9a7838889674e1cb8644b188d2157c26c84e50b1230ec955442580de4d3c4cf4389928e0194152931b0b6e0e244fc842513f64c84238974b13fd109615289f908e201bc4cf86e72e5a19ac431950f2b1625721c4c065128e4c6c2db806f054a1a6c47589230b7a16bc32f864d111611a42af840907220e242c68425106e20e44079241084600dc26e8999120e19ac336866f096214e40aa94590e7202ac36587912952169c4d444b188d210242af858d1072203c2119241106e45fc4458581071244e44bb95212c4223c4390810f14021ce40bf84b10966176405b966689bb20543738577069a1dac3ea875f222251d4390817d09b9248e0328947263623ac34d86e7054a5cb433589078c9a11a456148eb8d360a942db806f136a0d0c4e884690abe163442187f110721854373972d266a19ac4ab89e711d6241c25b802302be31042b881ab141d23ae29284b70726431c47587e112960cbc987469b854a16dc037869b136a288c491826113a1248e234855f066616342fe883722661f844918907262209744a5492386a21baca9082f122b2370416f894a8d3709842d785bd0cbe16143ba864d1fc916de037891b124e0a942db869b2dba24e234dc90f126916de80d85bd0b6e24d415289270cd61a3c2c086e7247a11a41c8839312ae218c491869b0a4a182c09380890801406e49a82a5124e11a4037891b203619ac91e8ac2a03758dc80d532184c2270298dc265128d4c46172836e928f01944a3523f8abe10249dd88c90e9620dc26c8588a47b1934493501b921e24e24d2c5250801251e45f894711aa098c152846900de22c445b89a5112e5b9c41c9241203614e4a2c82591145406e91f933711b5269603788b1054a443446d88b708d2157c2c6883724e2269478dcf430141269628d8741284a22aa4a3c2a5117e11a42c285bd0b5e1a44253865f0c9a3f5a487c55f29e501964878065247a0a9478d8897203622ac4a389a4a03722dc44b84b707261bac1a8901b0a5254841789159218e226c46d833305be370280dc8b70ac2225c448948f10861fc480d93372eca236a80dc5611122523c41b88d52e96269278dc90f247a0a942de85b70686236c131868f11aa19c418f8fc2928f15841c8833b25aa221495896f101d6224445d901b1d963c6ca0680a080cb48f44878391128e22442898065116e593441c86150356028428d856f254646243a09439262101964a388910a26593441b883924e2) (ReplayFast.packedGroup 6 0x12026a2c117028d3436398831c95870db43f387ef13d749c49589826903b0b4c4f5478d851e0a4c81f4625903a57b2303c625227917562ea86071ff2086c7414607843a086474c45d59d9a40b410b90848b3360fc10d821d1fe912260ab832b10ae0daa201c5250dce1d9c9a943b782460d749e443b189ee18fc8f6439baa96488c962431789121662066c35b062d02be34994e8806f175401b839a80d317a41159477085a02ba000c5070002353a019c0690c0e534a000c0cd0a0e14fc07180df0a9a12d41db8419087208dc6bc80af006601141d883cd08064b6c094814d047a037c3878d4b013600b40008785815a1e12000cac3000100ce25a80e301be153429f8439006602be1159195230a07b42014033847a037c6a280330a7e038c2a68439046e35e404d84191b0e1e341d883cd1aee01346ba8d0d039a02ba3c6c033046e35e404d841900261e346bb804d1b1235d46868d8b039a0f54057c0af2c465e4a6c3c4191a1a00cc04d80af0f1610f4a6b8d90876f141c1db80cc9a1b35d410b82371af10ede2a8853f01c6037c9ce84b5076e0ec2066c0e30a0e03346c443fd83aa1ed2066c50704ca353c071854d0a7e10d406f83fd0b2a35146c383d1083a343c68680cd21ad3d2e10b8d748f6b00b43da4f37808e39d47cb82171ee13c3e2b792ec9dd714941fe4edb80ca5244347422f8bd208bc8974ed58e5a1cbc94694969da340bc14790b292fb25f4af88aca9cbf43c485782fb21053956bae89889ca303d40a297ab03e6390e80e8291201d0d1e23b834728d10896b4d82249c83146c2ef86d90e291626b6285889bd30b5c89d42e785ce576a6f2c1572d212f6e1758bdb25ad378e2798bdb25f5177e2f085df2545358e14d9004994700440484c218dce14849cd8bdb8bbe1c72566d2e1028d256e2e381c32bb123ee94787072ba9228e28787d28bdb1c6c0f9897c844b1ee42f682248367010c0d9489f837a0bbcaec486ba83e19922e9c7dd0fcd04d617891fa8193048c0648194810312ecad5406fafca174c037808114de3cfca868f05026a09745ed4135959a3082037c08114de0f341b38135010201bc61a934f16fe5db479f8c592bca21ac3658c29303a0b4cacb45d3810229bc1e68367026b23ec8a5406f90d6020449a85d30d964a1409a8327065a01bc5bf45d394de0f3479f855b0aca159ca65895b18a61c1cc06413586564a12040d7e50ba606b417a889f114604d45348ca32782020209ac135229530ee0af856d02e1174e2e98367039209da435c86b2fca55ac61d8c3d14f530eebee84652ad6174cbf28c3b035a29bc79f848b1ac631646368c6118ce19342b3860d0776102428683991001358e4358c3b17b70cc49e288870fe24c3c0d6486b987615f429483671ac65f94bee810314de0f34566811b0dd60bc443d871b11f65ce443597c9121523ee37582f10a5221ec496811b11f65d74bee80ff0ada15f45ed8be109164b84192820d01520d442a68dc1a3560b326d1d52b2685358e9628c21afca174cbee914b14de30a43f08c2314d23cfc2458c1f0f66308261dcc3b05ea4f3c9e0889f114602060a28081269530ee17a939b18760414b8f8c6705a61b547da4ca394f6041461ec205014130ee5378135159b03d46148723020a2a2c611413585ea046c37581bd22b20b2c076887b0dd60bd42be8529125a15b409a97dc958f0b4c13d9094937b0d5c9e4444d8e560cb41b59261089a1fba4dac9b5137a37a2561cda31b3e07346a54abb98ca316c3388c66956335bc6f684bf1bc900ce01a80331ac526d620e89b4940313b44ffc4f70e3527ee0a6810a93d317b438d478d8bf21e324e8c13f1ca1207e2a8853f02ed1e3625c84b70bba4ee223dc4b909760c0414543b18a9a12d429f93d507610c561cd831508f502b63c680ac8f77106c40f4797a9aa1eec3cb80ba9393143c9da49c18d7612aa4dec4211bc526e62f2977a936b107c6f249ad896a57224cfc50d25b126760c188368eb714043ad845a931f263c7689115083e44622cdc3d10b35263e4c7911f083a3b6a4c7c41b08423b524becacd298e3c4c14e8f4a929b013c4be481f929a0f443fc881f2f7d25f604c8aba92bb5d3c13e431782ca0c5a2fec1a91829065e19985fc807700ec0cb49578a2e4b0a4a6c5d52f81252e3738ab091bf237cb3149478ad65aba133c55f04cd242e25d890a8d4b18d43524941845a5a0249ad54900c9089e113968e882f029c20b49318ade47120e2d7b7038924b62a595f8925315fcb3249278a264522491d64914751f6e08987da923705a48bc490b89f255da483c56326c1240e2b2940891f31444ad048f58a264c2a3bcc3330ef123c61a294ec8bff1ba42ff94c891d73e4436d48c38656600244dc1570ac25ab2445c1c305991bbe39986ee861300d420f80ae81e30c240788bde8fab0a5414c903e809315bc0244751894a551c25447398b06156427c818e8da3400478e469b88d22b1a337c5bb0b561b6a336d4b7147117660d791870b56003c10945b79cae397c1498e5489630a5446144a1899a141495b449d8d1a5bea24dc20722b9109623888632db10e26a3f82851f410a962b786d0824f12dca9f409387220e4c1fd80e1080101be08b946e80cb0e2403780931236019429082a5276224d42ec89390ce224a43908127263a)))) (q (q (ReplayFast.packedGroup 6 0x5452909d64b2791480625a89310ade47f68b397eaa35b12448d651fb8dd247b48b39370a3e34bb439a916723da5ae28e4c6eb0a360bbcb704dc18dd6146c25a82ef188637028e2d26106d613a426c9302a34b12d4b4a91a4a37f11740324d298c9a34a28d6c6272cb9467e033939e9a4f0ca469351998d9656fa8c8d1830c5945e68d18660a2eb143423393188aef15dc9ee514985be0da289ec62701125152164c303060e0b22603c2df180d44ce16982df17d519de33b839528420192891c21d1cd944662a6843a85031bac14050ff823201cc0a650e797260e645ca50d78dd6456285bd1fd261d428e8bf92711b451316a1e84c480db177403650978dd6046c17896c3059142162b5847f26b1420e16d9301288541de95b835b0a0a4dfa829c35b02ca0c7277ece3d035930de00c8115186d1fde2f987f69b130b4c58a4841a48659323e9c68d00ca4a323e6c27b10821f4c3e684db09b2501269ac32f240134b62c091512eba54841af92871425333e6678cd9199e32fc667846f199934ae2368b3e8c0711bc82946018c02180c2838711059934a623b869e9a4f0b6c993944282c7193434e40d782c6035c0144d0b8fd613a4996480988d651d2224c69f10b2216c40a9241246a11223c0d05300ce1e0440445278a4e0224b1d4ced82320532662d24d1949326643691f098a71c5c37286da9813570c8fb4bdb8bf21c725dbd34f014116262b087290b11174e2e9836896870cb427045d38ba60bf2509c2f10dd656224f7c041087527b63ac8fc293d30d7c7a3494b9426284401441698112555a05fc41102d202fcb7a45e38bc627a2298c46300c90cf6c16887682ab1b9c3b2402f98a6252c5db802f2fa62d0a017c1551a5a00bc662894b176e2f4c64c83370dc614c419e8d28929700bc66281551a5a14c4a718d28805f0b0c676802f176e252c8988b42929714c4694802f176e498c64c81551a5a0d3e19886e306790b0e13080a082ab0b0c5db815519da0d3c1a18cc4869f0b0c5db815519da27bc4f6876b069e2d0caa2894b1dfa0d249268c98869f0b0c5db815519da1dac37382f90a6234a44f789ed249a32641a4861b05d65ac43af8d0b0e5a576430192bd17b6578c57c801900221db417394071812531469a84a300ce383a161c2c319da0d3c373876b0ebe1cb42ab854311fe27bc4f692c109e605d4bf992bd06fe378a629c2c319d914c6298923b19d90b0e0178bb7058634b4c0980a090c7046c178957e805f218c64c8155005e34b244dc0891b11218e0aa971f1a59055644d8c99065e055493d8cc482ab1b9c2988d2902aa34ac431972c913714c469481551a56226c662963710c719ac3468d2708e2218cb6c958b18a5226e2988d290a8b0cac44d41558a8a2d0cbb58c0905be14c46948561091205522a2c5311a52144c2a2917f0b1720dcb264545a5420552298c2c32fc634b2161c02f2e3e32620aad3371989054e170920c805f0b0c050400b821e0ccc39197650d9e1b4c17087e70fd21fac930920d22fe451492092c709b21b840a981552dca5c0c932930b0c5e012c017800a858714c456182c31a5114c61968333198a486c5db42c38ada14848b785951a560284391848b1a4e19c41618bb706664b9a161c9ef13da14c444292b1058634a483b964d168614448a78d0a858727bc4f682c31686148c2c597dc8587151469395131a160eec298888310321c8c28a82c308ca54d283bc531110a4ac4b7145318e4650943a78c99064e5f52161c445089614c405993b31836048c64c42c185820b0c8d54bd78e46499c5eb887ea0d74eb429893b2901b19c439185670c9a1024464880d10da586a832c3391409414e28a80672331105e20b85589a8b148c6a24e3d9c7a40ac0ed90fea09700f4073503f843638b278fcf1f209538c671881d520a52b9e81f82e105a62b9a81fcbe705ae2baa79ec33105a63cf48098295212d40b628993288b33166483a983f042e405a80dc0650afe5052552c51d027e4cf20a1c14315491e363c690a3201e0a7485f4ff59eee3ea4bcb91471e1b3f9c1508f0c8f1b1e3480e829721cd3aa676c82991d513e7e02685f528f5311e1e983fc933f0e4c1ca845b00c912361c9839500ca12349d747fd84f646fa341c563133d11ce3fe8c5d18a211cc62346778d06019433b4f5d8aee583a7a2c5b50dea5642478c8f1059523161a2827911893ca6bdb89929e47046c8cf40d18a060342790cf211e4641dc14c90649e433c84794829120d53c8614f82931e413cc6a3292a29c875eac7218f1c9b330a4c6cc4f159eba3c5414e829f1e393c567a282a12039358e13d90b28de31bc46b18f308de30a3c1488f148633102448341d982be0c620e9c68b0de25cb20e5c1cb03b23dea0e5c1d31f62072c7b741d3839e074c7b2481b90363e7c967885314c93e7e7fa881b9f563e7c147829305223f147b3969b1e050346068881aa00b16c42e186daa0030c4c8e4831894cb3eac7b3829b1e052976532847714b93fe67b68faf051e3e8a7facff52f8a2f7c00891969feb010caf885ad23593d1e860901f1fea0a7414d90ef10a63d1a7fad0c1203e0a3c8524f918dce1d7a766c07d02893a662b7851b25453a0e29085949b231584a34847727c5362e1d984d29b13149c9b14d87850e5e5c36295889aef05649a64d4b8ac2) (ReplayFast.packedGroup 6 0x26bc5028adea16f42dc102881d05ea2d9256fc0a1040a290a502c56d15be55a41048a0514da42360508a8115062b8636a864d2a3d2b7e5028a6d150a23dc43f908d01412816050820514f9176e4d78367064a095c2ed49a195c25ddc56f45db8a4215b44d08209140a176c1968a2505c20dac3f4924128d2292a2edd5630bb651de92094691465281652283330e4628b41708153238a268e0a89244934328145168a450e460cccbb281530fce1fa4297974b24821cf44d189a1001528161969803144a0b841b587e724e228145265475a4824ca24d7c76f135e21ec3f08c39171a51be102946e987355ac0828c38a8df33545368bc8935f0d9c19282570ede26cc4d754298aca43ca4d9d71f285126be3b789af14a6558c51d49af86ce1d149908b27173626bc4d994659a0a51562978152a88b0d64686542b842a0c92a14d1f50fc1509e1a88fcaa8431dfc3f0538b9cd63e2c2eb8f64a1f32954ab18a9ca1e71c8cbb4508da482240a81fc5790dc64e2ca125039ab0202827fdc0a128ba2a72777c02f24825162774c567005d13162b284c49c3f37ec81f8e1e9daf15b41ef84f30b293a760238e129d0b03d4920979c9c43388410c82171dad38e68468e9d043a3fea710d03904363a121e7c47715410af61e78e2085770aec15e469b8d362b420e3c0550a52071a70cceef042e3ba26fece191bf914062778501297d03be07782849c4343e471c83d321e50fee04a95df0a4a01041fd4e199c42085c70c53fd8a361b5c38a527582b249d28dfc393072a46fa00bc017284d189e314862701211d6e22d875b078e4ff29aec4f9029541f62f297caa047408c762821720f947562f78e6c8f7f00f49ae47138f7e00da34bd8390d2d1c2602991d4807f00fc8cb46f98df21c24a1041b58e021c4c0da9421a6824e4aa0fc04d2f2550561f790aca35f150c8d7540989525af425554078ae659d2a02c23f04765f1a9f1c525012938ee6268e3786ca09421e7c3cf21ea0f5471b43cf879e0f4471d4f2f9e5e400c1488f129e5f0a3c14d8f2ea7bb14a417b53d5896a5cc29e7d7171071494e04c9252a7931b5c8f953c182225e1a9ddc10f2f0d4ee653f941d145d4ed62c19804a7674d1c60d53af8d8e0a1a0cad34703294e661779398a73f45ec165539b8dd60bda9aed35d011923ae38b93cb0dce1cb44755393812202542948f3a906b10f441a51c1842e47028d8c631043646c28e0c03523811a9610a86a481c301440704785805a02643c297949c4b3894a5742bd857a141a0f3c05503cd1a6e34d8abea31710748c540e181c202429bfd37f08ee56a29c7c5412d114e2609f816ea4a7172c2109252a70f0854332537f957e11e45564d898bc2488c0bb450f85c23622268c50f09a14dde2b38d05801647dc97a9764990f5834682833b190d18462e78610a6e3085413b536b88ea2af29b4c2db25f14d8e36582d12c5d439e8738b96a6c32ef45e583991769479e8f38558a6a7055c788534da8d250a49505345865a291299eca4715564cb619c8a8ea653159cb8152c1a58228ba993c64d17414c8e19994eea6434c8c990983d1a0d4c6698c8cf306563322991cba7179e0cb45cd532186660ce465b41bb809e06ec3e1531b8bea073cb29531986660ce4657530782ae5872976d2ed18d2193462a53058c9e19546984669aa9610b433451e18b5a4782320c6410e6d3d763958f5d10fe4192981c46b119146ae8d582caa6033abc808821720dd448e7e091231ecd4bb632786551a5d4b9eb4a9178a3771c8cac051878eee461c02181448bff17fc8dd52e1a44e4f12445c51d22c651943fd46f58dea222a96dcfe525b3193c32a8b44a103398c73c8f37052e0c1c73450278c9e19546784ec9a04e3b2410b908086f73eac7dc837b1f8d23c621c80e708224b822efc33b2dd90ba6179811b0dd60ba484b96c311e245422b4c5690a420e6c2ef871aa5871b5434148098ce22022960ca5b00ce2a7a8a1d751196110ce2068432a0d71dc4c0c4f7b8a2a1b8c7bd480d88d620327bdc671077641aa587c6d519fd26f60b289bc839b38247bd81cd1ec92c365868399161d1af63b386bc828304fc0a04461933e1182431c6eb10c502be2e580ae8baf08642eb47bb80621eea184c21d06111a5e34b91429cef14fc73b4677872619da829c73120a500de210803681930d740644de38a0a378a610c769184119d633c86750cfe01942e343bd871e0ef2299c72b0a6518460ea86108d7b267c35e492d8ece4c1a0a0c14112590c2604c83088bb70ce42ed51ab8afa21bc10491aa8c2f458c30b5213a68e484a424c8491c1d4af628a8130829f053c832522fa3d63104b1b4577a45e15da95bc0f315994a9ec1687eea06720e4b734467a06610242334acd822e49a456646778b5e170433b453187260e542984ed59daa4a9a946c3a1086d48be26f874c9b174a7c6c543e587ca0242354c2ef2431191620894dc8c3f3f3c7b482971f41186617088f484171bac30f851b0dde1c6c16e86190d521abc8b385c704161914bab8541245e491a30fc51b0db2187a0a9c10f02a5119e2339376a50f5c7c3f052858dae1b6492152498b1a23e423b969f1639490e3e9972ca47f1d9c69651dd896a477291ec6e709391e7e290879f091e0e848c186d70e065cd4900521382ca0d5c90952358cfe)) (q (ReplayFast.packedGroup 6 0x2d1c01793c1193923463328367064a15b4741846502b215f425a861711a20f34ab489af14dd234656089912b1a21e43f888db11ae23424c8cac10c9a1b2ca54839b07220e5c2d888070fd2234651e82e113220da2403c80f2482590a400c09900960d9c40385232fca5f7443d8c3908ca288ca898f3f0916234419097a129c20d945b58bbd17962f145da93610c9a14344004b6b96d612b42b286d5171e563443b88270d0634649a98cc2971f32749df8cc896d7335c0178ca51a6e055c2b3827b1b5a3c42468cf3f16d62dfc5de8bcb176a2344b884b6b9e7e21ec5b5806f0daa5c4443b882713ea0b4c64e868319292dae0178d1f194a5d2432682d306d21fb442f86a30c1a09746094a23900e0d9c61c887b2fca148c04c804b14460c84bd094e106ca2dac5ce8b8f1796207413d86d50e0e42c25b5cb6b0aca2fea511c87b01421b5451189f500dd305e36a959697f71b5454693bf15392dae6628cd694470b4c546496b8daa27d2403c96b2a2615b41b385211d064554245880723ae0264025876906422c1c3b7866502be2d1c5a784090c9a2d042b68e8308ca15f40b880f5120e2d5425a8617135f3cdc20bc30f082d201e1b3856d0ed23a0c24584650a424554a8980990096288c19289af17f62e745da8bc528d221dc403860304d22daa5fdc2e12ac6043c6618cd10a2a1e041348bfa94470b843b7856d0ed23a0c24584650a424554a8983210cca288c5bf8bbd176a2f1432785670812305a622d0d907a638b2400c4090776159c400860d04ba2daa60bc3711f66384c3f4870f101e58648c74a238642057c2b687691d06122c23282e1021e14848aa95130ada05c407a8a2314de318428a8781162f09740d64a2385c2043c912864f06e227d498987e90d96145440792411a22347cb89964293eb0dc497a9670934306ac050496b8ed20264025896b147a1da43b790f90bb715b43b48e83064229ec170864f06e2176c3f4842d0c2a49040d596710d9652a4050496b8ada1da474184650132012c4b58a3d05c226bc32689f50fd2203c30a924103565634b2189a113ef1b2cb8949f5a9e20daa4d7cbbd2ac633224d0cbcb2ac6335a4b5c7690132012c3b7832112d329ec19086650c9e28f42edc32106ce0b847d9827703d21c1c7b88fe301a30a5c7d283071e6d0266025876f01325f945118a2101a22f3c58b8d4481a35f940688d311e7e2b52068c87b0fc2044c19782d32fca4934b058cdd064201ba04cc5db0132012c3b780d13026095c63645db8132012c3b7876916b62f3c63695630642337204cc367042a0c94068934f01a215b44b4876f01321f84169804b0bb50266068856d013225a624b8e8281330344a89821500961dbc33280990caa1da45ad8d2505c23ecc70982ef00ce305a2edc76916b634c45e781112c510346025876f01731da456a40998ed234c2025c76f01a20c8429085db22aa1994a89815f0ada012c43d8c39305e0264037971f188a02e2468d22710ed02e6327844b1fa62e145c383991711026639187e1284a081443f8eef18c9012e2ed80d1064202e4468934f0ede14848aa8665263a122c02580ad2e3e0264bb28af48097148498e91550095234605c876f250d02e63b780d1064214842ed91550cca4c7446892630916012c1a88099015a0cccbb28fcb0c9a2bf2056cb752eee2dda04cc7e70fd2490456f8c512e962dd2025c48b0c9e112c70989a101c60b847728e7506e2012c04c802d0fd202e4920879315be02b2468c5db01a2498c3b783210a42455433288d116fa25ac582896926ee315a468d2630a4245544688ae325b20ccca1348d18e460b841b887e9248251645dd89f513ee138a2edc0d10bb644c4450d2630e465c7c4558a2b114e56041ab81210141176e06885db10f6234444ec32102be1484391857d113a289444b889314825604170864f135e293405083712eee19c43f387e90fd61fb4525927124824b1c42f879f0e9659c4a87869d149213a426c83d524c92276199844b1452228444e946488970ccc391836d0fce1fa48bf92712482112c6d14adf8c9a4ca24d7c2e106e21fa492094590412292a468c76f11a20ccc52948d19476234c468946514a5176e06883210ede4a1c2ed8c392e3e23debee846511ee121423f908c91ef1c8c5348a851486028433883332ffa5c422edd71f145622a44528a4309c734141999454889714bc24040d186ce0c942ed8b8d04ae15b42ed8e8308ca26bc290844b23ea08242b687450afa056409384e301a2509492c947710fd0346196856d2ad2056439188a715064234a34886d02e249c4084874f0cd6036c60d80d127651f6619380db2f05138e53e8a93284a1934a3a887e889715b4741846523ea1d142b6857d02b2049c56f832d08965094371925900e222043ec913f09c628d2225c44b150a5ddc541444b865a0564391856d10de05c407a9429065a028454288a71502042433888f7077621fc44187df103211142258537080e02cc17f93b303fe457256fc72314fa28b454a8f7b2eee2a444378a928bb726bc1b387450a42176cbee887b18725e84a70836515be3cfca89848b1996325c53690b6992f325ca34977710ee327c6479227904e4b0a64bcc97005e23dc9138902999731d41028ccb2eee00ba63acc732eee31d256fc5db10f6148461c97dd08ca) (q (ReplayFast.packedGroup 6 0x33fc5878565237647dc59a886d10f649c496a87e081e3012c91d876f01e214842b6857d03c2544c8aa931d19ce33c4232848b19f210248eb815f064205c4062866501ea409c4838cff0c2e2c420f0c04b24761dbc55480f1892e078491d856d1d0603c40718c1b189a048c12e82f683c31dbc91d84970ada03c438787070dfe14840ac804b02e20b041909263018a2b2417b81e903c24c5491c8237048a140c3048669262a036c032835728fe05645de8b910242274c33889c29723019407a810b002601142f89167063a09e45c88b371a02228e2b286d511452ef67108e38972319c45c84ac9892e1c7c16046698cd22642160c04b2476125c5c682c106491e8ebde8fa705423d8a301c6d52a3d14ce5558a7f1592028224bd23b0ada03c438785210096125c190853305e20bbc4198257148e2aac5478991145e296c3018aa3041255a45508a9f258219343068e468c0720348328aa1110221bc9958603153d14ce91d804b092e0c84282877906ca03c438782690f4614ca5ced2d5190632046378f5d190914165238aab151e29b453f44978ede48ec2b68e8301e21c1c290804b064a141417882ef173a1994334849713212e762b6815f02e25aa474180c50c9e15f413b848b22aa2c4679b8d8d082d14163b7804b247615b474180c50c9e03c438385210a0a199433484970bbf02845238aab159229fa282c04b2476031432780f10a0a0bdc12e8a47155629fc3918bd70a5e177a4c8cb9d15551416025923b0ada031432780f10e1e0c940af817118720bd4b5489910a0919a62b6857d258a19a40b591a4935f026c6e549919ee2200670981db1fb91e8e1148fc91c1a076c7b4453396c22f9c5f88a6d180914165b08be717fe2b2460240f181e2141491d804b249e0c842908959058347d412b8aab145e2a3c92c8a7e81e348ec3b780f10a42012c1908505060a057c400856d1d06406c2be86651706125c2148aab11665b4c5ce40f1a476012c0788cb91752055c025923b0ada3a0c555848b092e33ec679864d0ace3c444a08dc681e348ec025850506ca15b474180f10afa049cb0888330ada48ec02583250dd621ec29082c104ae2c44550880d0c9a2a8c716956904a64b02160c56d02e21194193857d10de11fc24b8a9f15462c445238a8f116628bc1dd867120ca12d40848157021e21fc44182c10a661f7c40c80b305fa0bfc222827903fe101c054939e81e348ec025850506ca5844419923b00960c940ae816b0dd621ec29087a304ae15445888a2f258a5774078864d23562a823d1c257162222dc4598a2f22f65774024864d1541141691d856d00961dbc2be87a302b23b5c1ef859109f214144c88321171e2006190880093231e8c0ac916d247615b4025857d024e26bc4e98121132126be0ac856d0afa049cbea916d1f5a2ef44d78bc51796265c0904bcba4b225e40904bc5996649646424bbd96360cdc5854b91965e46ec67a4b6b948e0284b238a2e8ef31de4a6d8c8a8f471e8c2908b6b0afa1dbc2b6815f06422e0c025923b100320040624b6b8ede48ec2b687a31d061194290804b064203140af857d16d62e44680864f2e2221dc43a882710be06ac3518b370c164e540a6871b09f23ecc2f2917896d748ec025876f092e25045b54b918642057c91d804b0ede2e445cec72316212e4629080c50ada15f49ca814d09f220045c7d83726ea45e2564c56517ad1e8e91d804b0f460c9412b8aaa8f4748ec0258ac92476012c7d6877910f61e8a5c1c4b525cd2dae8138fb296230284ac08a2e95932b247d6453382ae14cc0c34ac9944659ecb0b8ac9174220345d14ac9a6322034bac4a23a65a291a4c8cd01135e2cda3d1c9910f4626beb0895808f472e9419c8cb28ef31de43d1499196360ce456d481384925222400c64f1f65053e0a786888f472e445c1449b95be19c4981886c8737193c1b6966f0a5e581a156d1f51621026619993448097012c1b391d710024d3c025c801171a15b440087691d06056402582ad064202640b891f5228e28f47fd81590ada05c40808109091e1da42be812705c2235c5468ab7153a09ec1cd954b0e061c1c84c909d07a6388a1cdc42726be126c9d94099855a0c843b4804b01323fec51e4099855a0c843b7856d10021da474184650a42056404c804b0afa46941cd956923ea204c3839797147a0b843d188d185c232749028cc8902752a41cb84139582159c3268ac9153a1024a34881308450e6e2be856d02b214843b791a50ed2049c74184a502e203d4084810108260e6c91186cb0e061c1c37b80d715821934ac688730fa223445a08cc31bd23252468ca8d05a6311486840d7824655e406b818c882705642d895f3135a104c22893b2855b1dbc1b3856d10021da4741809900960c9493188d1091e0ab405086d5135e59c44c888772d0a2d024d7cb07278230a24c8c6d502b259c443b8827248a3e0a156c8010a421dbc02580990ed22344104806506ce0c941568a7b0c9e498c54682d32b2e0c9c46b8120855b12d40ac856d0afa24c48bc86170a4208240328367064a498c74186cb29524b1421396ab135a0c3c182948914f6193c73e85d5052e048411e8ff1055a264a468c367064a498c4688991135e0f3453780a12e2221dc41381ab147926be05086d5135e4ce4ac649af8daa06ac3418b409323) (ReplayFast.packedGroup 6 0x129403c83ef07ee0fa476584290baa03d409f813902d60c9412594e106ca451c18294291996281440e8b8884971bacbae871b0a0e492c429854d12160a0412594dc8bab10a415697dd00961dbc00784a507de3b2c1f483f700f2020c03287730e8a0b14291857d229653841b285d527b21c6c802934a8bab04f437f87070a0e37740408d69053236ba214c2ad2fba012c3b7800f094a022c3b9832104ed003e3a2876f058a0ab400780dc860b51bc3f040dd90de1dccbee85230ada012c2be8325018e00f40b5810501fe035c1b280dd027e20cc111825329ce500412883052986446479d430589ee1ba48b440dd90de094c07040d7827204fc01e80650dd65d7406b80dd03c6191401441e380aa242c79d40dd807a0374070824b0146540c48581498ab21b1caf840c790de148c2b6804b0afa05c42a885551066094c21d804127261bfc0a4400f855a5f740af90a1064221bc03287730ede148c2b6804b0afa01bc30b8051187604fc0078303060a031c13b81f90486090403b81e3177a19c421496db249510a6b8f897e83c74784214970513fe1562063c03d033e1ddc063807727e5003e156876f00ca1dcc3a2832100de012c4378617058a5f740af90a10f6630ec09f85230ada15f400782771d2607e40f1807710ca17540d1820d2495219671491e108525c1438d84f70ab245a4187825080a330f43f0400f90de185c037872302be0194291856d0afa014406e800f0042083405190ad26960bd408296ab063a153c3d980c70baa2e3c36e9722818f458c063843a8f670cc447b87e08c2f1bac08d914b05e200f4b9c444b822e12ec07f85070dfe4872162c2ad0ada4d5c8b9832701ea0414a1480a0855b0ab422582c5145a600c5124451891e596a162c2ad08961c8c02580630c2e1c8c2b6804b00c60b141998450858b1c8c949852100c615f45c091bb08a21bac5cb832723ba005c8f781bd05de023c16295d90d86310a30bc32d08a10ab6025856d001a4e94ab4886f0c2e26ccb8f82ad2eee28ca30bc723009615b400693a52ad221bc2258063252626cc2288327065a5f5463a444b8096018c19088a10ede1c8c2258617064222745be444b8ede012c03187b310ca112c51d486586661c8c22847b38ede228444e8a528c2f0ccc228889d160911461708450802f014c02b9170801b0564006801d26f900360ac937d002e003400d805127651646390831c88a34c9422845698ede2cd2228c36b1a16498217fc86528490b0639194591789078613c91fe81e300f4a2040d79e4652c2025c76901ae48ec025876f05fe03c41688d0703c230e459a82e304ba300a0f0ccff03c246ec5d382c116690bfe3d980d72a26012c91d87690ede15b47418465091603c416882ff063211442b4864d04ae15b42be80c5064a199430b815f162115a63d980d72a26012c91d87690ede15b47418465091603c416882ff063211446798c0519d60b8c3758bfd0ad21b2c2c8864f04d203122c8c6710e7647a443a445188a2164432680fb1191164668087230b21232630e91bb19d1114667991bb005d0bfe2b68e8308ca544c43d96b70582051417f80f50642031481384510ace1dec30e8497173d1dee5e58d008c3b159ca1f8907104614d4439873e892f2f9c674445197f633ca18ccb37165a2cbc406849685ff15b4741848b08ca24d4290951310f65adc0a2814d0ef203d40b581032c22164417f8ba117462e7c993831885ff58442c88565095a0434228873f10da45fc3ee92710c3a055c9fd818705fe2e7420380b303fe274c054877a8f674dbc06b461d997232bc8a188c919611646680802f286a33d224bcb37165a2cac59887b3165d0c2e3b7923b1551035e3b480f105a20c2c160923b00961dbc06b8b3505ae508206bc76f247615b45c88e830b220c2c0ac83210afa049c07882d105821874025849715562a844c8864d0cd2469416b8aa32bba29fc08081090dd6035a602c2d719012f16b818565005d125e58d8b37165a51a443692710efe125a5c8c0f105a20c2c160923b009628bc16b8a7f24c60c92185c76906160c8491d80f10096141443d8a2f05c6094c52d44518c9a33cc227ccaf14da3202185c04b24761dbc554876906150e761ce8e748617187491d856d01e20b44025876f0afa3a0c2c88b912ad22f14192815f145e0b5c53f827730820d44a8882c509f20c1c1858559089e11441284bc5818a409cb5b8145029a4f9c19280f502d6040c08c8bfb13a627545e24bfb8e462f2c2b28a8b173e2f9e5eb8c7e979700bc642856717ae2e925e2c77b2bf6034cb7a4b9188ca2aac5518aa10e4650d230ed23b01e2012c3b787690c3a2aa41908521041215b4741846510de0b445e282c123ea2b24b088b9116362cac5978b0b077619c437180710a6e4eb25e2c321148e2a3c5558a9f267a2a8cb08815720ca0eec338887f11061f7c920881905fa1114149852b23ed187691d804b0ede2aa491d804b01e20c94168861d0582498c5178b9185ae29fa564cb0f166d187691d876f009603c43b4832502be03142b6852104120b442be8ac9145e26443278aab154612d430b8b8305ae0b8c3388a7f14b63f848b4861d27d12c3e16b8c8a95935adc9f38ac889d715e42754ac98c9e177a334d1bb101a028224bcb1b263e2c2a160c52312b103c63b480f083c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5867db8fa905563e1a079c1170b060584079818d050e032c2da86c50be1204e25a8f0e8f6718ac17b479f8f3e11c4695479f969a11e459d47818e0e5e923bdc50b30510cf623b833c8943128440997748ef311acc1147778132288a1e8c3d123151dbe0068fc08e6b00347d5471f8dca4ff2140c2f105011bc637293c88cef00344a346698b8a19da322c57f23e118762be879e8c031ba430046178a2a1e02301c35f11f5163e9ef858e8be312ec61b434583aa3e7a173c34505cd177e4dc8a868bb700347dc406980d221422ead3c30e3515a606d806526bd083e39a820e8a670ccc22941978666065a282d3df0932163a256c4852e05125e1c197b4891f142c050448590da27ac43b44559d4208747ff445386da065e3f3819722fe49c4297852d2a59114628982db2e29113e28594e4889706940d19053132d10a62b0884088273cdc207c2392e59078e28d8714802f005c0f18064877b146c94c8e9887630d848b94319aad6334a185c3610ea50c161b193a725390b16ab58cfc813b02741de42c187063e6a13bc0471fc9092e31a9564840f08e479b41e38d1a584a0e3c1f50e3905265718b9b28ba2f2206ed59906e1035e6f38def08423572047c2050fc101562b383990a1a1b54a1e84c080a31b2c915404b8dd6046c17890d706a217fc166400d801a485200bc35f1da9003ea708778801b012c3b9800f001a005c02881c72a2615b43b485691d06122c18c40518ed2005c0288f0500a25f742328523002e003c2b68773009615f402a876f01ba129416281490ef2035c04782c103c6031c326877b0c06125a0f1cb9f174a2b845d340dd80aa0144bee8523001e15b43b9804b0afa020c03c956907ee0fa40328b8d064a092c28240d79a02322c5d48cb905824eda063ccb714da1f82047ccf3089e2e8202ac0512fba005c232800f0ee60c84062876f204e01542429131148e023c0508a9f0bbe610c30e408f858233cc66f802f0e462f5c5459843190101563b98321002e1dbc02897dd009612940458276802f4dbc3b48773002e014408290a102be031c1924017802e05ec007856d0ee6012c02897dd091e015419280dd01ea05ac07f80d7011e1c8c0f18a8b196629b464241e398fe29b465640d788fe123c290857d01ad03763b98055064a031c02840558ee6003c3b7801700a25f74247847f00aa0c8406280dd2fba123c30b804a81bb193c29940559a0e339c67f8cf90e46143454584ad077603d49fb914b0fc101463b9800d001e28ba00bc521001a003c2b68773009615f400b8051096a55ac8f790a10dee3cec806405180961dcc007800d002e5f742478051064a01545cf8ba52c222a2c07a80c6811f33a4680961115150156bee848f0ada4d5c07a800f0ee658440508a8b153d01463b9800f0096003400b871f148d005e06e8ada801b01443b4800d00aa04a4007856d0ee6012c2908207096a47bc04788b3116e2a8455585670c9a2f5c4068a7f002e2a8a047c00f0615003602a876f0252003c2b6877300962aa45508a47001a55a455186690ed22aaa00bc6eb002e023c9a481e322f50b062b28ee880ab04a42b68773009615f406e87690a420b0425a91ef126221bc04793910036007402a801723da1bdc37586e5081e4b140b589ad076247ec3208e3685831da4103c129001e1dcc4c841e381a6454a06ec56d10de0032007c0510ed2003a05cc57d08a1003e10382c103c602e400780dd14aa2a749918ac102ae1ca4a34886d10f21f743f882fd06d209e413d82df151a299c37596ce8497046cbae914b05e2458412540dd8ede078c16080b90a46082406e42c18582012c05c8c4d02b2078cbee85230ede003c2b6857d024e0b1404183e90896235c9af42c5b03e3132160c0b902b2428443781e3001e15b454e8ab7014205c439491cc840f1dbc0078ad483c702e40af90a106421dbc0078ad514f6028436a89f505be0b4c53390d7151902e600780b903c643e451e41e3801e1dbc1908ad512d2003c3b78ad50bb628f205cc0b903c615b4025800d10de003c1038b29168e51a48fa887916320ab63f8976e840f02e40f1804b0ada00343b78e8307d20fbc232956910de0564290800f0afa3fec8d295252a961c1c37b885322e2048c170841311a23ecc2108e6a81731dbc00780b883c715b4007876f0096003443783cd064229bc3329305079a0c84537856d2ad221bc0ac804b0afa3a4c58841c781ca5f7209cc64f0caa2eea007c00f00a315b402580e51d05003e3b98051064a094c00740e1840e55ea007c0510e8a15b42be81c702d6049c0258773055a148c162800f2ad2052410481051c0e04e401e832506ca5384bee94e72802038400d8057106629841118e3b1b0a1bf437b85f10761071e3a282ad058a1dbc007805100962984419857d0ee615b42919569029208244ab8305038e0d940b8815b050a5384bee84650de2281479e900b0c9a2e1a0e3c57d009615b41568523058a1dcc3a2800f2ad201440a48365064a05c42a897dd027a1bfc17a81c70a0e1154229822304a10526375811b2eba452c17881e32bf605aca73950301020522028c2ad001e148c104876f058a057c19090a1085201bc028864f058221b4938942511ed10a6156800f009615b4ab48616801f1dcc3a2876f058a0ab4bee84650a46012c2be8065001e) (ReplayFast.packedGroup 6 0x41416186d505a6432488282f52d521c2c77e4acb95960d646354acb840a2f5c062877125d927b64f68fc695170cac93d461b8e565c720dfcc31037e03d408282c312ca259c394856512061b54b458a8b10da13646259271074e309430d8c6b06724d0a1d3c157267d06fe1798c31229649b461280ef04f629b463595450ed6394479c412da59615c42b987230586272413192ec80772c0c096803b2ac630c2096c36702f62b2c612403b82be00ec2c08b03021e05ec4b289672c6e0b843459787037e0b0c0d684b50ae2146c434973b0c7e491c37792a30fd603d42e392c7025a0e9cb41403b86ce05ec01d8c6a837f2c0c5bd95631862057c08782e106ce25944b3803b15965e1c6358c250586160437382ef06aa58dcb3b85710a3606fc5c18c2f251e4502617c73102be16044d6958f08224bb47d94acb807631ac5818b7b021e031415482db065e4894161836b241a146c3f487eb0a5e14e492092c72c121cf436596fd22824bb407a9183159e312a01dc0c500765c7c612403b8e462dec581958100760b0a3ffd23518b91cce0d6841918d24bb430684750d451a5612d881a89cb03141308a768077146c581810f0076031419982e1241a0dac29785390fd2471492080f5093745041ecc6cb23ed00ee58183d9063e126ca9384e522b6057c18f803b0afe0bac28d857117065a346348c4b063e31549768475218a43ec17184ab0c7b09bc0d6403b8afe0bac28d8571174212f41e69279170610cc9769025218a43dc171803a89cb0f64375896512ce139493c831f2d1a5e6c97686651bb25802272c31f14ee5a3413a92ed0cca11cc25190fa89372c0c1ec831f072e139462e849b189618f41dd867110fa5a3462a449b8e4649e41d08c6909363152272cb0307b20c7c0af82eb0a3615c45d0857f09ca49e41d08b8325da440481290c509960a6c7a4463da2b631a2272cb0307b20c7c0af82eb0a3615c437584e50e36132c0bb44e5863e057c28d8571096a25944b385e11b1219141d688130a0645ec399863d2add0f6661883390e460bac28d857117421bac087868923fe54bc8ec87ab04f21ffc3cd886d09b21394443874f15961b2c36b91f70e76159c62a83d9231203d409882e305ce06b21ecc51b0ae22e841cb84cb1c861dc463483a10d2a1a4c1ec8c4a95970bac28d8acb25ae0ddc7964c2388e24a9c1b84c05901a19c4c1982c297fb21849874bb78ac212225bcc52f0a5a0bf2580c3a9238646f255dc20d2425258e61594988943239c4718df68587028460284a10586318c2b6896316f245bc7418a6f18ce0ccc391936f091600bc62d8abb26b64f4a4b1c2c318c625862b6800d293512861618c632f020b0c631800d0ada5f9458084a1185e25845bc815914de05cc901851501ea349c61149618586318c2508c2f2fca2c044b092f905a20b6c6108769002e308a250c2c32fde318a233c35b09410b0e23382c3176e2de2233c2c316f230bc050981308ce2c046338963168603124b1cc6708ce2c041618b7917a64964611446788ce02823b1c7e70fde205495894d088cf0b0c5bc8c4d0166258c4b0914f2fc2032c624802f128e119c62d42c397fa319c1618c230ec629b4617476397fa319c1618c23187603142b0831f02be2f5c3b18bdd005d1d8e3b18275014130ee5fe8c6705865c7c6114c379eee1c1c7b242c3980a0b0c58085132c9a210c3f88bfd2eca319a161cbfd18ce16142b082c3018a065c1998485018a0bc429486eb23ee0dac36582df1426306e38d94f903592ff65fe8c05858603125fecbfd18461584197811312c62584169943306d64834b04850909b21f9c3f487ef0a72191c3eb924125620abc39e96e704f21b2c4968c650ec611c401780a1280e316a5fecbfd0a8a30ba5fed67718ca58dc3468c5b08e2028458bd6e70b1f210c3f8973b162d120e24193d7255201142c74bfb867e4e0a2fbc5f723612f9e082947c97b7017c15d4bcb86a25a725e2c0e526112ef66af8da09753065c199836b1ed20a747e7483390663c025d2c2971ec92e8e14e8fe6820f1474083424b8b022e0cb4a8557049619825d0d1631e612e7611c82370a612e467bb8fe5043a39ea083c1072c7d2e3e4989190970f5c443f04b818a26158446488d1053e10a22ffc6eb023617fc7c68a12966f06ac0174b2f8dae1bba596c1570ac2537a588c39125520192570d37f15664dac56846e98dd22f6a56dc465025d1fee28e87b92956465c3fd443388fa10ca566c0f502a205ca543c51b20d5288e69d945d19b1256ebdb895a940b4fe457149ffa8ae50fa4e4c6d501f627224f5c0a101ea5c3a4d9c64d2e9d264682790d503aa38aa4bfce3121b515ee2bd930729f525a6629871c80f701ecae7407780ee33b24abc6d51f051246248928c903b207463d44ef89de140c0a649478abe1574017490b82b21daca368174920f496452a48fba28e517c14248f7a15e451c7a6407fa78a1b54784887e80eb01fc03a917b005209fc16748d18a26043c9aa948e9193144c08792c9291d21964298bdf10ca052a450cf6305223d9244ec6f52eb521be289842890cb0064651484186fa4322419c29d1df50d4e1a9969c8bdb1b2c07a85ed029503ce0798acc903b1bf49a046a18b0e11e430686a08be31bfc3878507236a38748048fe903aa385a0c6cff31f51)) (q (ReplayFast.packedGroup 6 0x50e457a8a6d06762bdc19f8f2c8be3064405e803b063e19f492a44978076144c3918428832302f401d80c5032e5d940628497032228a224bc0bd09060b0cb9f803a87b3065c199836a817b02f4520819180760f6428981910db90f6624b80c5017a0f6456c87330be22db224bc0bd07b22444489819109060b0c24b8ad92fb205e41bf8ecc892f02f41ec819109060b0c2b8923716de00ec289851b2332491a1ecc19100761ea41ec44858d9610a21ecc3d90322120c1618745007615849fc8af7229642840a8950a87b3064424182c30ae200ec91b80c506661584242851b07b2491a229d2c7107659320c8c03b03221a1431e84530a26043c430836d092e0312229c63d0d0a064424182c3020a00ec229831f165a2bda229c03b08a6031231ec6850322120c16181050ae218f440282d1104a2bd43ed82790a362e84a1b87071f8d2096168803b05d657bc06248058322120c16185710076146c5d092cf0e9b1b2c92a463d8d0a064407a803b0c7a249a342c19109060b0c08280bd00762b642898685266220dc41d9271258e1c8c01d80bd09060b0c0828ad90a2603d43a684e90c7a04c2342c561007518f617082e30c7a03120c8c4830586041405e803b03222b64289826106830f2c06241918666098406240cb85a25ba205ec34117da120c161880501ea00ec1a086850a26593441d92c702b204340918131017a06441939481129e2544170896306ea031205ec1231856032c05e80652b1e0b5c4a7480580761a143d4c5130dbb1c8c24182c30ae210a436596c88d0b120c161949309060b0c1a08c2b1aee05ec082810111ce238c014926902462bd42f89824894305648e74341894203141a08483058615c43d488050d0a1b72402c7a9094203141a0835722e65c7c57a47a986825ebc51446dd95ea186c57b44a18682120c161947309410d0624182c30dba1ea418f83412d3a1ffa3d4c6dd17a6120c16187a90fff0564a3380651bed1b7636e803b0a261584b26883924820f6424182c30a3603142b894a9248e0e4402280f502021ffc9318a6a8fff00ec289964d106e49c4a12883b258e05644a782e109c25fec09846dd818a00ec289848305861d142c2872b065a146c2b08a570852113436e86cb05a20b7c60d87188f53254c92c894e818735dc061473389060b0c765811b07221ccc48892bb14811cce24182c30ae2498c342c32517cd17c61b384830586509443f92410be2239c4718ad9145235dc4b1924f018517c601d856109060b0c1ec956a8bab1bbcacf85d489cb0d4437a87a889073d0c01d43dd8a161574998883b258e1342096d22d00750306ba68838815b030456c406fa82200ee01d9781025a02b4199803b0e46003429093b109064dbc98e8a6f0cca1194245806f09ca0f7462b8c5f0ace10241ed8c330af735f42bd43dd94de0f7424c8c5087bb0ccc39183dc89cb2c1457f8c0515f91266326876e8907120c01d806f1451120e056803b025a0ccc39182e12eca56040a991c50fd20b0c2978e8487bb19c41dd874f2f12220c29b8819088902b601d812d0ada120c1ee85210b2a29049b7848b0159120e4b0803a88e751fc2b4978287bb15b48b78b7c825b04b401d83dd00de2c1a1eec03b025a15b400683dd186a11cc9b7976d18b231b49a6949b16fd11ce0968a7a87bb00ec1edc56d001a528a0dfd787058504b6bf1803a818351745b7403b818204b45bd803b09c904b60608b0314ee25944b3812d24c62f4c618945d064a258c161412d81822c0c61281bf1aee0b0c1ed8c6b24b20814618812d01890f6ec098a76837f29dc4b2896701863094c0980c1160631ac92c83571861030653b896512ce03040ac97e1229e4f3462681172142315462580b301960b0c62e917500c614a40a340c187ba06fc0608c2507b62dec0af831f21420314161832f05a6081436a8c6b0dce4cdc99a835925da19948878707219506fe0df80c1184a2dec53b896512ce4f8416183dd2d1a031419782050daa31ac373815f0ae649dc29480bf266a09741ac972d2fce06b411f87070e1e416c71f81d5221106fe5bd83db14ee25944b3807d00e611cc971924b017e06fa239ca770112312c4b2896700fa5f64161850d010e018c0608c2507b631541cc83dd063e031410286d518d61a0c3988825100a217cb4c87ff0e650f761ed81bf16f503061ed8b7b14ee25944b3811b10f6452c37582f12576018c044807d00e603d407f82c31896492c28683dd18aa0e64a1f8825100a5a6462e80c12af60b240dfc1bf06490f764b2896714ee046c95d82c310f60224625850d229601cc92585292ae606b417886eb29860f6c0b68063090610449bc8c5d087612643238c690c1a21721edc16f020a0b0c07f810301ea29dc4b289670a5217c408d887b0dd655cc031808917c206b4625853d0a7e15cc286850718aa0ee41cc943f104a20141ee83db0c161834232847322a231a406086ad08c117c60b781050586040c53b896512ce30942f8813f01122f840438c4b0ae606b462a868505aa0e6486145f1984a14a45bd816f01ea29dc5658c31037e5e8413d80c505a636a46d5909511ee097409d96a90be206b2565cc2502de041416180ff02be528c5ee855b0daa30ec062832f040a30bc6358acb226a472c8774c3b94ee057c5ee827506864bb45eb8c6a985f) (q (ReplayFast.packedGroup 6 0x4b406580c5013a0bcc056831f00de00ec28592b90daa03d4adf926d186a03bcaa2876b1ca104b606580c5013a00ecbbc914b2e7a0b0a065c03b025a0b0c89b88390c2a1b549e38397248202b439d92b901ea0d9c192815f0196027413793652296307c3419673227a3072137c0cb14d2027409682c3007606b6c2192b8819700ec065850b058604b604e810506ce02b419280f982be413207bc32f2e55032e169803b0196369416140cb807602b4b9982d306ce02740378ecb2ad617ac36583252c9a10a40af88430e421fc41b5832722e6592c5bf86d7016f1b9c92140b5865209ec1b587e70fde1f749588b792661027605a80b7018a02741308a28813b00ec2b0806f0a26593441b883910761854920932b03560b0c2b8851b174203dc4b78c3501961ca494482d105c60b5c39f86cb0d9e1b4c14e81ad18524504a548a870dd62f4c6218c6d2bca188c5bf8c4f244635cc731864927f611e404e83bc81ef00ecb26883722fe1b9c3b580f70d9656fc214895312aa14e439094030ebe51ac60c832723a62dba07bc76b0a3602b41bf930c819700ec289964d107218540d582c310764b1c920856100de30d494486cb228203d4b74813116fe04445e98c28816f02d40568367064902d605a80b7145102d605a80b7815a00ec289964d063e03e406240b5816a01bc06540b5815a0c7c062806f007602d42b882c30a1603dc5839733016e59dc57a40f7815a0c7c9dd80c4816b02d413780f723d602b418f80c500761b9c0968af52e66142428887190e2a1ecc57d426f80de04b458340f7816a04b407b41bf85de1752096c03b015a1584a47883b258e043c18f80c52f0e186416180f514e103de3b380b7960a02b418f803b0dce0314ba18aff08e22c5a05ac15f0d9609bc80d812d068206fc3738767160a5cb433586e711ca238c47086cb00764a3cba182c315fe44dc422886708e220dc41c80fd01ee14d4392872709ce205430a9241016e02d422293c7292a1cea0dfc15f20361b2c01d851308525424193964b0d9602b401d831f018a144c2149509064e043c37393eb251e06fa1a0c0ad063e00ec2c282650ee909be056831f00de00ec390929b0852144c583412d815a0c7c01d8561018a01bc90f8b0701f2523a065c349160d02b613782c30ae202b47658be70722032c0968a41122205e2065c105019504b609680c504de0b0c056956b0d9600ec1a0855f14d50d0613782c30ae202b44458ecb072255ac08281791f8e3c0c7b381a50e0e12c2096c26f058602b408285712ef223ec09640ad815a09bc16184a115b20d0401d837b15ea212c9268af72cae0d0c13c80c505a60cbcb998c2d06d50dee13782c30ae2146c5d080ad06821b9c2508ad911c6239c25a803b280603141bd8af7176e0cac16889e88abf1584bfc437b8b02057cc0a83552b5d0d26c098ad8868302b4037897312e229ec5838179058609be36a826e82f305e4bec426f8076515c422412d9116520a05ec10502dd02b6056815f017a01bc01d826f14f645341a18a41025a0312137c34106f601bc05e80ad24362dfc01d981518b2569441d92c702be09bc062940f0c3109be1378be306910dee03780ad0076605462c95a5107218542b8837a868302b401d851306860d021a4d68d17a600ec289806f16fe3164ad2883910761854963930b01ea52941bd40ad8076144cb2688390c2a0dec05e80ad018a157c2b8876d0de60d243b5851b05d623fcbaf8e410dd25edc3438eda8abf02b4062806f04c229ea056c0ad09c200ea233d27f2c990646087851310c22b92056c0ad065629ac01d85130b1e5932056c327017a119cbea80bd00de2dfcbc880bd03222df40378b7f0de600ec28981292c9a3644adf883b10862dd4365932b0fe25b1c4c08b77035a11c41778c4316e60eec1de80ad0585119e52080bd00de29ecbc880bd00764fb453983270246064c0598a7908e21d8c6c989810359064605e806f186a480c5b740bd807602f406284670a260644b2644838ae221a48a0446794d2120c05e855f08ce306431e981316d918f6ab180c488cf157c24180bd018a00ec0af846716da04b609682c30ae20b842f8d40f2dd1157e01d8513285a0b0c2b880bd018a00ec289855f288603d40bb815102be05642f8832f245117c605e80c500765ec45b7455f88a600ea241c0bd018a00ec289806f1852120c2b9964d0076144c0378837107645fc963944301ea05dc0a8815922722dfa241c06f0076144c62c855f2662064641d92c728ae510a05ec06f090602f4614890b16d902f60c8803b0a2602f4a1682c2892f0444a0d40bd80de02f461a85710a3623ec5d0827b286e1ff43838ff4890702f4037803b090606446f28c34890701bc61481918ed63f1a05ec03b0a2602f4b26883910761854963819106f706ac1614191822200ec28994a501ea5062065c15f294d02f60378343185101be01d8483058615c405e851b1742125c365924701ea17c4037837b01964b3a037c5f109060b0c24b86cb2ad6064405e803b063e15849fc806f2dde2bda2f8c483058615c428d84970d9606445d082eb25ae0e0c9674497832202f424182c30ae200ec24b85f12ef215849fc8af7063e528a2f8c4970be20dee0c880bd0c7a0b441798af506760dea31ec19109060b0c2b8851b174202f453292cf020a) (ReplayFast.packedGroup 6 0xd94852901f1e8e0a5c38390ee89331264c0188ee89330034b4e971f06a223a2129c2530075121e0e2800d03460094243849902b212844db8357200112864c9800d034a546a24cc99302c2274c00681a507b626dc1b28846891b49ac8029436890f058419881c5001a47d449b8487179626da243c9d302ae054cbae89088663071400681610346069419383130662274c4db88470656264cbea89368663068c0d281c5001a0c9c18981610662265c19b833912f247d448e433183460694006832706260ccc198832d123247d44ba41c582c2272c50e81c5064e0ccc198892f131211d609183958dd65a8a0e2ca1d02c2272c0e2872306d21f9c3f49271248249bc72a8901238a03d423a839513e21b2cb1a41c585a607144c444758e4605844e5836908ea1fa49208e55072a240436591f70a5e054ca46892e88eb4d940a8815f00e226aa21ac6cb14e10ef63ea86d0872b3954480958114e228221c9d7a50e0e40a21bcc19f034a3cba0e2c2e12eba24020b0c379070600541bc82550076170c2df819f004a004c01085b1034a0dd41bf81c502c2098c33087e10c9e42f4871828f207905861bc837f034206940b0437984aa00ec0d181a506f216fc0cf85b1077a0e4c1ca8e5f200608648ce907e86f30df40cf81a5205642bc147837910810ef60d181a506260984456439587260bec7dc43938346067c0d290671fee0a3c83783851cbd0e4608c86f70e0e3cec0a643498ada0034a3e42a58fd64b1c3f3927122fe4cbc9c2930a846308e4b1b4163802a14a487f8145246605c2093c015001a0cd40b7810322c102b6089832f0a162ff204ec3210075024eb1e803a80cb01c40a887a6804f095401d83831721008e7128d28803b11fcbee4015802a024c21a8065013a2c44093802f141e27742888498802b00541c894a92a4e16bc04e8b11024e16f432f80ad003a095c152401d8462005604e8015004e008c2d7801d233609a4b3c4065813a01941c883950726121c9bd80df1dd5024e21a848d0cd602745888349024e286c4f98a0d0a3619341de887510be1a7c0b1846508ea182c8df809313c110d604e8b110692049c1c885bd0b5e12f421a84a113c2286c4f983990cbe19347e944a1897a10d4246866b013a2c44093855d0942275c4fc86a104ba2512250c50b097a10d4093849913ce1b541334435813a2c440328015072a10d224cc48d0cd60274a578477107a217cac2849784ae00ea246c09d133e038c29844358a4a4dec06f963a869324d404e4127891a027604e812700ca0c5c467409d824e02740568435116e0d243348896886b236c093809d015a01942e085c50b5e1d9c91a86750e625f1c19388b711625ec4bfa88ab28f2225a1a4c51306665bc4a8488850e9e19ac4cf853108ca02cc4ce827c824f049c04ec09d1121049e1a4856d0b2e0d242b680650afe10d40ac94cf024d10d605688b711b6225c032834911aa0ccc087843508fe22fc2de85af0cbe126221ad1bf133e02cc335818506f71c8ca83434986922354467851306f610d445f8497295e028441c92410c9a0ef224bc513015a22dc89b883b258e134424b88970e8222aa21ac06507220e542b9944886f7233c46a88bb11f220e430a924106f6554432389a1077b0e44a5486cb0e750dee46788d5117623e441c92410c2a0e4445f837b014252a4365958c86f703eca1f43498a4a22ec46a88cf11f220e430a851b13410a962de85af0cc200ec032857f072a00341928b5d0e620a94187877512da276a056c01d004e09540118015069253f401d85bd0b5e02b41bd86b90cc2096c0d88f3686f746fc122899e815b00740138255004600541a494fd00ca15fc1c885bd0b8216bc056873706f62d741bf83832a4e25221bdc255007600542de85af04b606c474082630cc10d2618f8255072200541ca85bd0b5e096c0d882310cce19842b986b5086902b6baf8064813b16bc04e8255002a466c1c88ecb05e614a4032857f0b7a170400e86db27560d241bd896925f6189c95680ad2a390dee12a85bd0b5e1dc4330838304610d262d785c107223b2c36d93ab04aa00548cd82f30a5201942bf85bd028a05349ca92fb0e361dc495680ad84620c7c39b8b5c813b0274bf285af0b820e4476586db00ca15fca90802705120054056898d130a219c36a92b90e523f147d397bd12ee0c848cd40ad815a225c04e86e70b8217142d78349249a490c4cc4349813a1b9c2d785c107223b2c2e2924d0692490c4d4434985a6557408683418aca1b5407b409d8b5e17041c88ecb0db602b4032857f2a4200540138023003a02744ea8939132a252c19786d5068200347e2409d8b5e17041c88ecb0db602b429480650afe548400a8027004600741a4800d04120c5cbee856d02de528c04e897d2336094cb3c434986920dec48f950112f50dee7a1971f13090d264c68a0d040a27321a0c015004e008c00e89d5132a252c50f82d325010cd600693a88587562c01d426fa14a43bc14990c084632e74037412d8a52477ca6440cb86ca1dd40078fd0818b0d94007861e815b005401385c50ad2313204ec52900ca15fc1c884b7072604ec09f85070dfe1c04a8697a280df08c4740803b815a032c062831f013a01bc179812d00760b0c2b881052ad6222ca399797206a0ddc3b58f2d186a30a419a8b7e8077)))) (q (q (ReplayFast.packedGroup 6 0x68e04488b281f34b84b65402585a247ca010c31b0626071401080f9004a1c8c29988dd1686144c48c842906421b2c246803a804b071401080f90636009418981a3033e16c418e8393064200ec23a8f37091a0b4417086b103361acc4758908863b158449b88dd063a0de223ac313034600ec246804706e21b2c42a4021804a03d40e281a3034a11d4829802105a603e45ec89090933144c84140f988ea009424c831a804306940d1847520a6009407a81c50042006c27380f92fae142c36a84c52ae9139e0d281a320a60c6c18981c50642498c01d88e91326144c39184290d96123207cc129020a03e44c1447586360584192825906250d4e0cf81a52c0503e6bae88fc804b071401280130042006c07c835309ce0c9c2c8971f2e3211d448b917311d111d6bae847511b916462b0893702b245cc4848513266220e430a81ab142210d40d181a52b7e10a42c889b689cf0d4c0e2819f034a5c6c26c85930a16139c50845938e4649542c9926089cf0d4c07c9493126d0de628982e120410d4e07c81c50ac20c4c2e185b1063a0d4c394886709ce524c1bc44e7833e0694495851b0ece45049b18e4286a703e41a989190943057c2504353838a0c4c07c831d0346069482984e72502524c4d3431d864e0cc418e89fd12310c7619489fd2f22245207cc313038a170c0cf85b1034a165c07c86db06a60c72198c1a3034a057c686431d833e069418e85af06610c760d181a5064e0ccc50889b710ce057c2c840f9834a067c0e28597034603e41938333065e16f44db899302be0c74390851b2eba450448486cb10dd16f618987670dce504a07cc1a5033e07142cb856101f2139c1b5851b0fd2215c8a092410a7248222d7c19724b60dac2c9c6cb05a20a32198c59305c20b4c19889088b1f057c0b84499864200ec18985c30b62041436d848d8346067c79b86b30b1d0e567cd8f77042e39ea1bcc6db06a71d9c2c7431b86f2170c0cf85b1034a0c6c08286db286d0c6e0e2831306360de41c9835301ea0e540d297190b5e2b0c484876706c24a44474439589ce23bc289964d1076210c96387f10262510c1b5810d12ea0c9c1ca439381ea067c0d285972572139c4d396e9020a23ba1a9c19f034a2464394835311ba144c5a18429126e1b2c3b3944686f3067c0d2839309190d4e39480f5020a5c3c495431b838a0c6cb4e832715850c6e18d87210a861264b4e832706f224dc1a9899305a60de449b886706d628443f78be725625b8c48443798b26219c17083791422041448444b7aad60282243d7c300750dbe2b0839b09b61d0a189c1c50ac2121c18984e7115a0dbc4ba84b711de5f3448c832f02264a0407b95a7134d12deb7b834f1232604c4db436f890e0c4c0e285612eba23bc289933110861fc41b7973b064e24fc17797b6862707140af84a1096e288418982d105a63ca41a889928627057c25088d706264d3c49b431382be15840d181a50b260c9c19783132c96264c19087212eba00ec484864f2e9e523a2c9c561004a004c010801b06d64a043f487ef10ae252c92096f10a721cf4ad38908896f05840e2858502be12843ba84b707b2164c2b080250026008400d88930b7a0d4448b834f040a495c46e95a7125516f649985bf0346067c2d881a506260c8401d866104ba193c48681a92079164e2df81a30b6206941ab8313064200ec3308276896f07142e1819f0b62069416882e105a61e3472186cb0db6132c92d8ecb096e2372250c1a3034a5112243c593038a121c25098132fbe2232250c593038a121c2d785bd05a6128492f931e8b7b164c0e284870b7a1dfc47445bd8b26045cbd78bed114d16be1938329065a16bc8b989088b5f0d84bef88e8890f158428982e1089a119c2508361090d164e0e2819f034a164c2cbcbb70abe0a4c14e8f628b2707142c988dd05c2144cbd8964d08ce245442183272f6e1fc4177973b1219164e2c981a1034a165c1938329122a1bcc08d82ce8b2f0be40b08025002600840d2801b1126165cbae89170b5e475c56345af8036008401280132eba245c38382f52ad62434495930f25ea240a2cbc89302c20be401280130042069400d975d122e475c948459385f207142c28161004a004c01081a500361dd42c98597126e2d0c46e975d122e0d946b1459782c207142c287750abe1b2c2c7459386560cb449b458f833e0694298cf771f520a5c7f3436f86de139e17088ef2eba0b4c4ba44b78342069447481232861128651084a112125f3446b44a18a2602d44c981230dd65a8c193927d11ae11c4b938a02890f0c9c1949471114d0cc6bae8992838b0cc40e28487094224bcc0988ca8943068c0d284a11356057ca2244a1aac624049268e5486c31bcc0d081a506c2048c16744998e620c6a246c19f034a1232243c16113960cc6bf181c582c20cc424381c4891b0de4aff4487916600342df819f002616c433b825704ca09744df803b0cc6273c4a181a90ca24092198c1c50662121c4b080250026008400d848d09322374bae9773122d126624c893305c2004c1b487e924822b7c4928677112512662b6800d0346067c2c986b500dd12362438331038a003424682e1033e06941b782a501ea40a43c095fe891b0714198848712c200340b0819f034a1264a86975d094212dc0af848c896f5dcc4ba44a185f2) (ReplayFast.packedGroup 6 0x14fc2a192e929421cdc431820d2fa20a2432886e527250d2eb54912f22c6178c30396d0811f023c8b9834b0edb023c3b697df0ee91db63b1808f811e15a65d3826114a5023e04797df0ad209745294569811e5f7c5b497e50ef61db45e689330dce15a45e485712ad61fec32487070dae5cb414383ec8ad31f8416c850b0ad22e6c194962d120515a6ba1815f17864bf4ae685688edb5f945e680f5020a1db23bdd7e5179a15841af9571229604d45b480f5020a09e416f877b17911db695c8bc88ad34d945dd408f811e0d9c5e78a21189a1dd41a4810301fe15a2047c3670e8a1dd40478763989a0d2406780d5002616ba047c0bd179215b4006874506ce023ca519320817b003405e408f811e452c07a94288eb70ecc5ef83ec8187469c41a4015802a030a0bcc01502f1120e00a8482837f00540df44e5802a13923a0c01515751cde00a8bfa8e6700544b146f7802a256a374c0152b891b7600a92b68da70054a5646d1802a2272367c0152eb501d600a807481e700540794505802a141205cc01501711ae600a875a8d430054a59469b802a4ed20cac01503291a1600a88f08cfb00548fe420b802a082a30ec0150c3919de00a92008c8b00543224675802a47b21dbc015076d19a600a89bc8cc7005476a4603802a180a32fc015302d194600a97e68c930054947463d802a4d1a314c0152fb1183e00a892c8bb3005461345d5802a453a2e3c0152da5171600a92ba8b870054b3645c1802a24ea1d5c015075516fe00a93e08b7b0054ac745b9802a45ea202c0150809048600a81208b6300549e641dd802a07722d7c0152495165e00a88688b2700549394591802a45822bfc01522cd15be00a85c684eb09d4273c37f044d11564ed8e8904321152269c16f2bea458cbdc44c98c2a27fa262c87f24cd12c62d89686891b24f478a42d5845a0c920b3c00d0ee9016657382d505be0b8c5854029802a13fc27c805902ce45dc014413d864204f223ad05d19ca33dc2378d02816f004c05b444b82d2052c08a811b23950ece1d9844b0536183a225cfb505423d921f6c3ed096222821f6ceff1e020a3c77d43b390663c2a1a9c3531b9d0e4eb668aa687031dd43c6436186c2366c6e682971b4d0d861b08d991b390d86147829d1b710d4e6d0829d1be50cc67db8ba31eed0c76294871a863751fc931828920a5089e12a822704b652e2113c25523c2089cb8283830f1a3c5418f95f0844f09540b0856f044e57448c4866122c618ec160422782c215bc1c1825523c200ec11782270626132418f95f10f190c4eb4a8b830cc218ec5de4227845e089c160c38304aa00ec73d8f77042e0b02146c08123cd093e359901c838b0e0417b41a58afe129c0108dea834702945ee416182c2068c18f807f84aa01fa0d1c2550076011c95783831fc906860d081a3213e0a6487041a383420a7c14890ba83433d6479a82931e8105869578026827b3cdc01d40919ffa40ec10d8e8680ff096c2ec40218d362b140108471157900865628ab880374e7421b401382c2008400d891d038a004c47985130ac20244b26807f107203ec92089c70a36450436595bf089647dc4e940918042058400d891d038a004c47980f500ff144cb268837107649c4963807f081625e203fc1a1034a1bac1b0812313a60b2cb5182d1064e3224098401b8042058400988f3038a15840cf81a1003603d4a4796e9119220e416882d705c6018c920897912865edc0fe83270c5254244e78d4b007609a4459401b8122043c91289c70a36450436585130ac256fc4cb807f12f2505c4e9801b066101fe2b0948f1072490436585132b7e265c03f870723d65b2c4e9407f8a2601fa048c513033e069416882d7051a25e4365807faf6e006e19395090851004e00d8161004214a4bb181c5027a058401080910026006c2949763038a15840cf81a500fe24740d18e430ece30244e941a382c200840488013003607142e1819f0b62069407a8105138e1b6c285878d0ece13144e9407fa2e64874225832701ea04144e9807f138d004e00d8161004214a4bb181c5027a004c4cb413d812215841d39289123a21dc90e882701ea0414c1589c681231b2c18940139166004c0af85bf0b620244be18661280d02460b08021038a006c2e1819f0b62069409e828d21421b6a009c16100420714294801b1386068c4e7824f123a11c42c297630ac2170c0cf80130b620694048828d1e2e1b2c36d949f074e549c9ef89972cbe0eca048c0f50121093e2388c4d243a02cc08289c72ea65f6c22589d28037006c0d1c02102c20994459401b804205840e2801b01ea041495c89c6827b03d44e789bf08ee0246082824f138d006e0e281610042273c17a85290b7e004c2d8809100361c3c38583530daa271c97f84d3137e197c1f69366803705840e280210a520bd400d8091139e250c0cf81a1027a226c4e184711092124c5e289bf080219341cb8807206504f60b08021116502464e789430ac226ecab0864f0076095c459401b838a058401089cf05ea250c29480130b7216c400d813d034626ec31680911b1611e430680e5138e1b5488d413d827a07142c281610042273c17a85290b8616fc2d887070df61c2c36d831b01125df497f84a7137e197c9b3431b9286004c00d89bb012211e430680e522390c4e36a956b138d)) (q (ReplayFast.packedGroup 6 0x1392067cc4d019e03542d79356842b08548d94313842a12c2070c215062500ee070803a89ab085426a424b842a092a332c2151741095612a803a8cc30854714465d842a2e0a32cc21523c9189610a91e08417082c01d4607842a45e22ffc2150c4917f610a966a8bbf085495645d3842a21aa2bdc2152bd515de10a96a88ac708548c9453b842a177a0cdc2150335149e10a91a889a7085494d44d1842a5e3a24dc21528a1120e10a9372881f589c01d4409ab3600ea1f1c21529710e2610a945286bb08548c24341842a200a190c659007508ae115803a84f708548cd422d845a00ea114c2290075088e111803a835f08540d741b1842a06c2136c26d007509ae135803a84b3096401d4269842a199a109c2150425099e32e803a84af085433041e784d200ea0c9c141002a0034290819303ce15b49b7931d0916095c6838cf119f225842b38723066a528c0a88cb7264209ea12bc19304ce2d6c12b833326de2d142b387230a424c742458b4d0ada003419a94a302a22c9c13dc32110da56f424b42678326148498e848b26de15b400682671a6234e42b3840912c22f3ca5195d7264215ec66e42678326099c12bc5790a424c74245936f001a1c8c4b0833517862eec0a8840904ae09ea190d2710aed09ee2b3803b0cca559ca2c8dd50a75099e2b6800d05c20ccc3918153159a4712005c00b23ed079e06380148327031c0c98ad503ce1f84b8f8aa883cf2aa451d82e10a42498c5298333021e079c3f387e9054a45fc92080f501f60604050852f0935079e55492632eca294a0c9cad515522a6c39581930fc2031c9498a3a8327064c51d80c7818e54320c9caa92ac647d45294141a4760052064c52905d100565688261002a3504064803b02821f840f3958b19b209ec0c98bcd06c60e220c9c1410fc2032401d80151a82562c9268cd8828300546a080c90076050400a8d41142e0be41af8267179a5f7c0918b570326288c06780d50b7a0b662b8835f0a36548c8a085eb0c061b5c3684267802a35041af87291a060cac0ab956316ae55c409a8c1504f20b7c2e941e7802a3504064803b1a060ca40a0d58b19b100563a287751f8e1d14064803b1a06285c1908cd90eea0cb400a8b57028237846ef9173179a4afc3f0811b212e1bac17891510ae2171476582cd2ffe041c1f181e682832b4400a8b57019200ec19087450eea05041b281e18236601c178914b25ca17fa0a0c0152f9a2d5a00acd03019200ec1908cd92ac649645e687e106ba032401d832119b2340cab18bcd1446285c00a8ad0819305040648267179903260f080c91a82340c50a8a1906660b645ab815306d614bc29c87e924820c96005873c85b3340c0648d41066607840a082f105b20d443ba90cc85b3600c66c41e1819235040a08d0305a20b8416f8b57182a1bacbd7811b22b2540c5e681e119b103260a08d0301920d0417082df2b6a2d5a064c21505b20504192815f01922f321a0c21505b20504192815f25365884346868b0d0e1bcc2c08a1706822d5c08792251a7612d42b8851b0c922e0c5d086ef037e19dc2fe8f71082e011a1a0c2152ae20bc42fe91871ec90b66568825d02820b645e68d0306822d5cab18cd906a2057c1708215142e30542fe89810fd64b1c2688d3b096a15c426a90112056407c38386eb06661bbc6a09243123624c4917434195a2340c0a0821504ba0bc48a58c150bfa5aa416f901085b30504133c15901930324568414182822f3416c826719b10b6616c8141179a05643f08215142e2b44c098d4117ba1ccc98f8d2f1a7621fc2b1924125da5c0a16cd42b02822f34133c35728e22b420a0c7e1042a340c50b832f022605045ab82db04ce0c940af971f283a350469d86e70b02074c2b8851b2e5a165c1b5960b090652a43f58d2f01ea0e849638acf1a41099e6818b5705b6099c97c8cd884cf2d5c681925d1a820d64af486e7081d050656887e11a060cbc10a8a17028234bc2b985bf1a76097460a85fd261e1fa43e782672946134c47d978b19b1099e68182d3064a057c0b880f50daa0a9a0a0c7e10282099c66c8d3b02be4282133c7e11a06097460a82d908320cbc10a92ed182d0506681832f04ba305498787e9248256f204bc20d002614a455480970ae218a48f78c38812f083404780c71a061dd455485610dce1604009852919fe1b540a0809722964d943f0815f074e32da04bc5730daa03d407f982b0c2a208c41c8873281a119439d864726b210e4342905d0a9a028c04b85ae8283083467f86d5018e340c2858aa919e2099c673814101ea040cc1585270c2a3f3467c4141841a33fc36a808f018e340c2b08aa919e2099c673808910f61f841d38cb70a524f449ef81472c7a300c383870f00761994a4390270352214481d40c7841a023c006856d2fca02f41a08d0719fe1b540a087e1018e0cec9e2815f10fe05cc30a80f51f06339ca898aa8828315b40068140868302f42b6800d06821f840a0c6eb10f6452c0a0817486fb159436a83330e465d9a1a0d7e505a6044cb8f83411a7d0d2e1a885da841b0834a8e811905e605140b7801302c2089c2b981710aaa27bc2c8420d86fa0bcc3b9826104aa08343038161044e15cc34a852906951a561798227004d181e1798694841b03fc0818261063e057c12d817505e60c7c00985290a7a) (q (ReplayFast.packedGroup 6 0x199425a836701ce083407e811f0caa14cc5a3411f82be0274098811f0d66363a08fc15f013a004c08f8f37082e1aec356823708c104c66cb8fe5023f468c2f3826881fb15c40af809d0ece59dc33c40e7813a0d9c006869106de4e1c36883271e6e1dd411c9810804b039c098802501fa047c1068b1f0c9a11dcb7388392482201c4fb958c823f0644170851306ce01740bd80132dc65ba442180f50fe2070c08f93210fc2146ca9391410d9617ac36b84290e42170a08fc32700ba0d9c00989810c9a4c646398bf505b20bbc28d811f2ba648620e1d6e31072490417096e901ea10d439d40fd804a04c41b3942b01ce1a1407e83dd092e028207ecb1f1646193437740258262039c02e841903862c2410688ed0ac200945918f430a1644dc43386ef25721b545948837107214d439087270e4a192c07e88150c2a5884260866b0d1a0e5c59094852abe0efc2224025838604c42b080e700ba2c24157805d16120d9c09886eb01ce00343ba802516510abe28d84b5041a15cc009858106be058cb10866b0c921a34924924723061e7c590883712be2c741dd88152ca1070eb8c813181ce00345928015021e0b84bc38cd30262054c1b5852f0a721fa43f5960924824b1c326873d198e1b2c94f918301ea4af465f413186ce0034087978719a615c425a82e1002a017463c8013064e32d42c0851b03865594335868d0c923334a549247072e011407a895f0262331c8c18411197e333c2dc86171b822fe2098c64d08d621f440384d70f3a04c20e1c6f3001a1c843968163198e159c326873f10f21fc44c0889f17f1058e397872d0de6004c49887d30d9e198c37b81c30c061c3c304929f0a0604047a240e786ce50ac12c405d80ba058c07382d302260cbc0099733241a0dac28484d90a5e1f9c3eb82af04f21dca02eca8b02c6017404e82d302260cbcb7b9281241a14bc07b86cb09222c9cab58cd4892301745458163013a044c169832f241a14bcb7b928102a25ccc1b587e701ee1b2c3f792b10b1a11948bf96a50166144418c849124921ff2248d0a101a232f218cc4b71459058e926805d001a0c640b1826d0029058e18c800d00ba02740b18b2505a6044c9128cd3065e004c0a9836b0a5e1facb0480f7258e19343658cc7253e237c07a8acf197d0c66006805d013a2a620b1c2d302260cbc97b805d013a0b4c089832f001a483429780f70d961b5418c41438dce55ac2b8810502c655f438386490eb9039eb8f805d013a0034073924d19b5039e02e809d05a6044c19792f72dee2ca402e809d05a6044c19792f72502483466b852f0ff5034604480e680bb1f6c068880302be428424886e70b0214a43ea82d302260cbc1549337243e0d640e9825d2e863eb46c1814300ba48341b592810e1e38347bf852f0fde3f2495881d50b1a30442388c0c89231f6c068880302be428416987d502260cbc1cd82650ccd03463ea96f7100a0b4c3ea83d90fb6044c1979733250215841cd960b2c1214445aa80d1168e191c2488b40900b20143ed87d505a6044c19782a906ce5ccc2b0839b01ee142406886cb2df92016b7b87d48cf3146c009858109a64f2cb7e86790b2d200e1b3942a8ffb5bdc59147738ee603da3fdd56b0d9603da3edc7db0faa34d429c852f02260b4c07b88670d151f6e3ea87db06ce134cb9487d5065e044c1cd96f714751f6e16996f707b228f23eac3670faa50ac089832f001a0e6c99b80148fab1f54006971f15a51f561328113065e00341cd80148f9f1b541b3942b001a4cdcb3080148f67134cb9447a98ece3e423d3c32b24411e062b291f68ef760ec53a87168ee71b2c3074741918e5b8a39bc561013a004c28996e3085220e4365924122821cfc0808109008e0c3c3a0468bab4e0282024c1090091188e2f48214868b173c1e9834482833ab473082991dbd03460688ae30282604c5ad42318c7a2c02106c14116b60344571981314750346106801501a215c45a9862304625d54593462381a215c45a98573041a005496c86ee846305041618b5a81a3083400a80d104622d4cbaa8b270813057cb9e9364846328ec34580d1166a083400a890511be2cfc288964d106e1f741188409164e055c1958729176e58c42af42318d162cd40a08b5b147603441068015120a237c59f85112e661f8428d866506be092c8918f37046250aa068c68b041a0054311938725b23f04a1586ef16a6146c3328f7101a205045ad820d002a1a2c7e086ef16a650ac3738905250a3f8a377d1370daa5892311c409164e05045ad820d002a1a2c59a8bb705a21ca4373855f249a219c16f86cb0fc22d4c578851b2952310c311922322811b469c392da841b0504bf18b5a8283050459a9287041a1d147a181928d2b0c7c174c57329350506174968d0282158459386950fc24c7c43f924123ee241436a8a6d16a61ffc5714695964e05042b08bd314090ba6130814105d21f84106850b04aa4b6439194b712b90ba651d814104aa4b64174900715c50ba62b08bd6841b1d140c9869516a60834bd78bc8841b14a4368820d05d11b462c2874519fe1dd4b7c8a128d2b1a54082914a8d2b16143a2868b166a1dd437580250efe2b8a012d25b032e0ccc365802506d51a2e1308a3a8d0b32dc66a83dd164d199e1b59281032e34fa258d14710a6284a06ac11b05e2) (ReplayFast.packedGroup 6 0x2c06e84711499059e0068b67001630020a5d45d1531050e5538471154504e636b9182823f003409c8143020e11ac08f4143ab7611c46754139802a56ec678413581da02741454131801a11d40058131002a2ecc2368bc282630034098811f08de2ec2098c47908e22eb208fc00d1782002c67b4107801a2ee40058cee81fb02046ba8d61052a35ea06ec00d14a2002c55340bf801a1dd4bdd4075a04e002c09c405da0e6436410d8eb4804b41b414b9092801700942a2800a804b002cab1800d004a28e41b3800b05f2475a012c02500160be402e8367001a50ac24b8a88804b002c17c8075004a214c8a54025804a0d7c17886eb06ce0034ac4877505e21bacac486b7063902de357816680eb0094178811b0dd608ec165404b810214a45ef828b00ea5622012c00b05f20a04040811b05e21bac166852906561bd40de80250096284c8a884b12d861b640a5844b0ae2041c6f086f88097009408d82f1050209e4005815706560d9c006877506da1f9c3ee82fd0e425afa012c11b05e21bac16681bd0382002c17c82810026452c43d85af10a6099416e90ac8017009404e800b016e046c1b386eb05e2012c16480bf01b9039eb8382ca81bb21ec5308f36817f1acc35891508097027408d8013001a1bac17880bf0eea284c8ac83510096149c84b95c7020a1714b348021094e19ea05fc11b05e21cc4b5f40b780ba002c05b800d01ba32a4b06872300ba039c00680bf2e762fac12e8a8881cf003436586d52ad6328206ec0250e62017400680b702be027400580dd064e1ea400a8a8921420974650913312d5037602e800d016e00940af809d00162a2402e800d2142097465091330f9d02de012805d016e1cc406e97290fc1037605b86e7004a1cc404e800b00ba004c327836f0dde0c9c3b2866b084a5d1464f86492ad502de012805d02be002c05b8333151a428412e8ca519562fba05bc02500ba057c04e800b06de1f8405b8a8d2142329437792b92502195407a82d10a0a327205bc05d032e3d0c92d973b0d9655ac050825d17d1009606e800b01ce0094379811b0b0248fcc0381e1016e4a52012c01300ba002c06e802501ce050c63b92b9226e03d442193d10fe25cec5f240e781ba002c02e80e72ae229f2073ca59004a0374005805d05be29f408d86eb247e2a6cb9d8c230fde2a54958913711f20284ae38a9081bb002c02e801301ba31f408d80e719ae171454e40e781ba009402e8c7d035a002a06ec02500160374b9f8f1a81bb00941ec82df05a2002c06e8367004a0f6416f805d02f60034065827317c90376294914b25d655cc07a92b917ed009602e800d18f2002c0128cdb05e2452c97580f506fa334a05fc7e70fd245fc938924124a2368a012c025001a002c02e8c790de61604ab8835f1a5a04d405bc08105e214a408d887b2296214caf88075863a16b440e4025801a017463c923f0017009400580752e3202dc04e807500ba2c4c05f8b550666065c92d836f22921b2c10696eb15d902fe375963723d61d9c335820d084a5d0c5a440b7813a01d402e913707ba20e492080b7017e2c6499b8b86817f01d404e913710861fc4b9d80b7107249041ee9711041a59dc09840b78aba142c199874280eb03f4006809d02be047c5a880e7016e58dc343866b05c2004c00686eb2cee5d0c00a8d330c9e27d41b880dd0d961fa43f6846f037e1f1c30a924110be346c60781a908d62cdc0508351017e01d2073c33301cd01d624985250dd6004c00696372cee19ac00a864f2ce2087c34e86cb03fe182c38d8d0d056609fc03a981a823f027400693bb0daa159408f833323ee48ac43c87f122922bbc274800d0736097c00a411f801a02749dd86d501fa047c00a89f505be28e412e8aee81fb01740068b1527763282073c00d05c2054c1b5852f0a721fa4152924101f6282c5038324816f00345ac93bb1a79002e01280fd0666002c07380b7001a59dc1328ad2823f59dc5ac40fd804a047c00680b701ce002cb3b8b5901fa14bc1b690a30fcd03f600680b701ce002cb3b8b590e4603f4365873d10f21fc4b9d825f15dd03f60068b590e46146c1b380fd23921cfc5778c9310f1047e28d82e106d61fa492081530a7214bc08796090e7a1b2c07ec647013a15c433290811e6e08741818f688017039c05b805d06ce003458a898b130e143c08f815306d614bc3f480fd2482002c654411f801a0d9c99b8c8681cf02dc02e8367001a00540738b15021e02740af857107360c9c64398110b02146c32e8665040d039e1b3809d0ae2146c332815f001a039c3ba80e11721039e04e85710cca58dc1aa824b040d02deb8c851b00ba02742b8866501ce1b2c92d80b716321bac08f81910e76011c18183070d522bcc0d482df186d0646365925b10f21fc4b9d813184be2bca08fc367001a08343ba967113ea21dc16882df25621c7457988f90c562d0205bc0e70db21b5c05b40e78a3615c404e866502be01741b380e7023e064409885810dce03f432e84128263460c0af856106ce004c0068b19168204c48e483ab15e6558410641918ac20ccc25641318ac20d9c0068b19169e2d048e480eb19362bca08fc0e72306146c2b8809d0cca057c00986470c9e011c5c89081041a0c0c35d8767043a0eac5d496d51ed9039e28d914102020424a548571013a))))) (q (q (q (ReplayFast.packedGroup 6 0x35e44a815901ae519c45a40d7912a48f446c843f112a005c257838d271a223c28980d7207e0cb42ea40d7802e4e34447851311b252049f688a8802f233400b89611129005e0a688d3119a035c45a801711b21c8c1998185118219c40bb874f08ca221cbee87f12eca223a0c2c0d7116a005c46c83330e46053446988cd11120774bee888f021e0e6c11588af030a22f42b3864d05c25822115c0d7119a22d4bee9563111d06162b693590642099c206857d02be15ac2e080b3078e061499d87ab0cd654120eec01711b2053446988cd07160e3c232847f117a159c3268423102221d4b814177871a0e3c338935b0889005e06b88b5119a2224bf28769111e487c45792f905a20b6c6108017115105369d888cc81af48ec466404385a6010c466971f11b25fbc92688ae80870cbc0898561250203dcb7b80a10d9655ac447400189f213b43688001029a154429f8171096a12ecaf340018002079412a40018002154419a400189f213b427a84f70a8e05dc25a91950456010c2a6853f087600bc14486d1055612ac00084a308c6067c25c80d70bc607743ba40d782ee12d48ca80d6855712d42a6853f087600bc14486bb01ad0a264da8d551ab2106c6ab4043808608ae11584f709da1b4453a89b90e35010e25a84bb0086207c20082ab0da212d40bb9195097212ec27b84f9045228dc23d82891af20b3410d81df1aaa353429384bf1ab5100615584b502ee465420097211561100625a84bb0087010c0858e770da213e42768a6102990aae36882ab1b9236dc20082290c960a4c1c48dec8803375c155c2ab03be08cc6bc84010842077cb4d86d11b7e182c6d44421846635e40ef881f080308a42bb983b04361002155c6d1096a12ec27c84ed0556010c21089fa8c170a4c6ed442185561b440f5969b03e62802155c53f0aa21b3c2a6853f096a05dc8ca843b055608a440f42ab8da2182c27b84f9059612d40bb919514ea0aac6e18d531a92359c6e2842107a603ec59c42ab8dba0b5c15586f51aa10aae14882ab1ac91bd625a8177232a36cc6a38db508420f4c59c46dd896a05dc8ca86dd0dea03ec1488b0d1b651bd625a8177232a35ac6b68d4308420f4c64646dd896a05dc8ca8d551a9a03ec58646d19cee07a411485770a7e15440b8417782ee1b44369c5a904511b460bb84b510a215445ee44019a9a356c14c8d5082ef154429f817714c205d20bbc177008613d4276840103da5e7a0bbc55109ea14fc27686d1080229d411481768da3154429f86cf94c205da363c1ed0e391ae679282171e250ef673c8e63052e39a2147c28f07790f7e1ef850302b215cc206933b0eaa1ce234dc5af0a5201da202d47f0da61012342d0c504363aba1f8c46500420fc4570467b94ba298a333c685070b040c0b7438384b60e0c12a869b0cce1a6c1c283830cf61a6c13182550d721b1631d82568d730e0c8ea82548d371ae434d46bd8e12023235cc25b07060954354c57702dd1a762bb85272f891a6e1c1912304a91a16be881fa8d03011c7ee467f9c32393a333c66702dd19ee2f292ce83f715cc0fd46678bd2010c0d846539d6e3ae47268eb11bf61eec75945fda3aa17f48914645906206bc00891c68c5f19343178653105e19ca280d2350aa61d9c33f86bd08b61404333456b8ad614848b590850a0613d413386448cf30ca42ed45d5915e2254454883f1181164e39785928403085c100407582c201d200dc57300350c6e1ad831a868b00c41a245b1811259f229dc53b04590c4636383108077034c01d44838ae22f9a15bc483045901f615b943a80e701f403981fb8b2205d2079c5d50b62487408b83df0dba0ac40b7830101e506d60fd81b48ccf1ae4350461785a61f32237c46f0c2d15feb8f8a2a882b15fc20a856e80df1acc037465d9c0238b47178dfb129a38aa320c35d07c610da188c3110c8118ce319809f040519463f082d70419192e6db82911add18fe31f800d0ca20b4c5648b310c962cca328c00d16262c6458a864b8aba5534a06463f85ae0b8458791bb1909182e276935c83df07bc3c4431d8dd60c72147c28f0c163dd4147c29d051e3e9a305c2931ec518261318226809f013c3cb46039da243322ced1cb28725fa20c6c18d1f6d164e2c0863f279514ce8448e9b0842421a282c6e7250912b617a831c8923048c07744778e2e4f7438a441d97e2516c5ff4315883a0c5222cc4590d3511d63d6909a88d73e2414b8f988897112c51f42a19ffe3cac150909288c31e8ca8c8f0a882f105c6dd444b8016296a20bcd9f052e37c2209c52924390f665988b1b2ea62cca1dfc08106c10ef67da8ba51f390df608185af1e7619421b8c6c52be1080601a809b23821e3c3c587af087a44ac2ce820086db36f46d082971be50c967ed8faf053a3db216ec42f242d0b661508f06835b004c3408593035a587c9d7875c85730ae417b42cf82ce0b3c0058bff2ea62fc2167cb652ea62d7a164cb6516be517456b42af8de60b3a134c3bd201e09a485f42a5801e0d94889902f052e42ca14ad113205e0a847a742819e1a3dda13fcf6d1f460a5c7ed426985423ce2103c00d153228e4544925915a506f60f081bd072507865538477155106f60de81c327ca0f3c67841c382862aa20dec01519de4f940a141ad8b265cb20c8ca4908f2294a0bdc00d0286) (ReplayFast.packedGroup 6 0x248dd80a1013a1c8c16b811102ca004c07a810900e24f14193847280e31584289887f1102221492092c725625b5c6a581330caa2aa40318aa1075646b455180eb153d019e03380650012291c521834f1449019e0328009001628bcb778a7e80cb019c00b831f0012010cb6588790fe20194beb973b21ae112a032c0090086019c2b0925700ca005c8988a4280cf019400b831f0012291cbeb9173008629fc19380f880cb005c18f80090016010cb65886d00ce49c496a8a7e80871b2c36a84b6802f00242bc801700861cac032833902ae01c42b097f514560774436887722fe49c495893430e9e13a426c84df0cd6061c13e882d01661104232840708be2a12032c01700ca02ec5158a430086002400991bb168602843ff8a7e8177005c0328a4301760326c0780a0817700240328017008615840ee8a4322e60c9c39588790fe2045cb8780f5246249b453f82d106d101960219259263e01c443f852f248201940ee8a2480cb010c19b931f10fe02ec44387f1248249640098065242228bc3ff890301410196032942a81772e3412a804324b2186c5174043808628b405d80c9148902ee00b8a7d067602ea064d173064e02ee021801714fa00249e2887f24825b2c36586d50631010e00b8a7d0012004c1a796ef151e29148dd87ff0141005e00b8043151e002c522812300ce28b400484c309c1019e0048723004d01460048513237610a421a80a080871dfc00b80090ac21ddc02193f9148d010e395800900162d0c51288670d164952013c2f122964bac4f54017801209543918561002e0284bbc85710a3619940218a2d291e5d3c32380268087002428d82eb2ef215845e980430a264fe4028877124f241ac5248095147e019ca05405184aa058452982270c9e27142c48a4d08660642021c0090ac22f4c9fc8a24802f1c8c4338009801a1c8c0048017014246ec36a8781147221b43ee927100862a64a15931f15122f4c08d8a510672055c46282fc8087005c050800d063e2a9c06e820524c62a2200bc009001a1c8c0098017063e2a9c06e92631512509443f92410a36516455e804906ae11ca00bc00d002e28e42b88009153250ac92c8a8917a6294419c851b05d619940288a6300860e0c378405185c606a480983772039010e375800905ce50aa00bc00d0ae214740828017063e0dcc54c8a5114da5de45444017820a524c06e4009801a1d1412a809d154e2a6419680091512081c371820500e2028429780512ad5002612a877f01b9001e171846e800b002445a800711b2001406b801701425de44548a6d2f5a22ba00bc009116a001400b84bd0a16001c46c80d7095e0e349fb88a907060322004c017000e236406b800b000a0e2c02180a10aba142c00494171151010e06b800711b20ccc00b80050e9a55aa004c6eb05e2046c294855d0a1644dc41c8615278e17b498b4007800e22d400488af0e621b9c06b800b000a010c454811b05e20d54b1b82cd048e0762004c0d7000e22d400b84af071e055c2ba856127f61ca441b882b2c9a1e94c054007800a22242ec4005800a22d444780d7000e558c457400781ae001445a800b002e223c0af83dd05c202842b885f0800b001446c801701ae223c28984af071e1584b26883727f60d0c4574005802e223c0a688c1025e02cc00295a5117a4db48ab88d311f222e2002c88f029a001c002812f01761e643f287930f821e543e580b31182035c00b96ef11521d142c285750b4a168c2d08009071612bc1c78837107254bc40788af033a080c1a885610e4620ac0be97250cd619cc3488177117a0fc4438417782be15cc4948fa106223e3a097c0d7002e043c257838d025e05dc0c28837107245fc0c19725248205fc45a87470a5e0954131848111a50616b71801682ef043c2898575101620a444288370e9614b4a47412f81ae005c2898575095e0e34097858a829b035c08780170a260e342ba84af029a20a48bf96ef11520e2c0bb87490ce2218499788d30a5e097c44c919f117249e498888b4829b005c2898837029a09f423688b882ef035c00b838d071e20548a28445116a11c413188d2829b035c08780170a2622243cd88372b4a44dc13e88bd15b60282097c10f22fe20a43a496e481af005c1c780d71182053445a8561025e236439194bb11a605dc44796e310861fc44c0825f113105de0bb88af226222520bbc0170ac206144478177102e49040eed28912061a2a0c2c14d116a04bc46c832d002e2254289834f08ce22a41728d93113105de09788d9029a22d406b88c1002e22541c6838f189a02cc9798f33117a22e4b3480a12f5e0814454412f912a04bcbef888e825f053445a80d71182225400b838d071e5b8c41b8815025e234c2388445088e19ac0599077058e22bcbd888a8825f005cb71883b258e20e49208615106e2054289856101ae230444a888907160e341c7817701664bcc2238f33117a119445c84030d964f1c94480a1115e04bc97f83a9021a04043344177829a22d400b8895221a22bcbd8830b115105360bb88af112a005c12a80d7118205640a688d92f321dac44783050a262714469414d802e2f4c45484af071a0534447851309d505de44a801717a622a406b88c10aea12bc1c683432a621a5496988d9111e22f408686e30a2620a4830414d97a622a4a988065115d)) (q (ReplayFast.packedGroup 6 0x19345558723024a02840ce914b035f2724013419d8a1a2aac39180f52a79065e55592d5278a1f6452341258ada45bc5548aa10c9a159c5558723001222cc05e8027024a29fc92c8bd7151e065c52341258ada14842ca916f0afa04940b790a90b79065e9318a7f15564c54a6780b3154620245ea91a0830f204c05040298e620d6c26680292f0504963758125078a0f249ea417f82fe007c12c825f0d5106160ac83b683070d64af441818eee53c499e417f84b2007c0bf86b303061ad4353826504be0604815910321fa3bd40d4844114bd060e11b8ec683034e3c22f417f803e448c12c417d8a5215dc3c4814680df007c12c806f1d8d05de1ea861081d702549608e0e803f098c132801f01d600220b1c71527361c5a0a6c28d0bfd0506023839c8273050410d9129217a0a647ad4133a0da3cac14c9092825f3aa472e400980122aaa08bc7c72482087c32a8cf300ca00ba00fc25904c61ecc00f800b0223099406bc00914a900e6009867505e211da00fc0d705be096400f81a90072044480b85991cfe08e411990191fd608dc773894d202a1aec80e4111803e035c16f82590352093a01ccb8d04c6056412f8038803f098c12c87b304ca007c004800b14a9007e12c82632856057c12f801f171a00e69d182f6803f096412f83e314ea035c16f8265007208e411b8233035e16b453a83e30072007c2bb85270f1225fc78f835d0ef64a9435d864113221974329859b03aa433a07cc57109a903ae13187b304b1035e06b826504be00244fe8a6681af0994131825f089501767f8903703aa386a01cc59900ba035c01c8e1f14c23abc10d906e8073035c075859901f200e410d9041047a494c77640399d1a3a540ef85270aee06bc4188ebb1cae16b40088299007208f475187f5047e3934145843d1d720be431940f981ae1ef4075c59901d6086c83886d320dd03ae2cc8eb11d2a1b4c34240d78b3241d475b90c514c21b4c70f90d107a6035c870983b0392077c3da905081af431436990d10b9e1b2c06b8577035e20c47a081a10b5a004401c828b0c8a1fd417c82a9234e10f40dc9051047a08fc778863321bd035e1e981c903be41442fa861307a6213c3c3941e81ab173c2e685cb222d02ee11c946081332b5c4618ae880e307a4363406783f2071a02ac027021e04445214051801a009c4b080510dd601543b493810ada1c84878832b1126198c720903880ab258402a8a55065a176a02ad563004d0146013896100a201545469803148501569b4890680a325843b4800d0cf243c41958a42804f01445178027147a01544fe8767144a002c7e3405580ce28ac1068051145e015451c8027147a1b9c0388a2d06524acc8bf92b5144a127451a84712dce0ab44214071841a015451c8027147a1b9c1ac807080cf083402a8a39004e28f4373835f00ce28b4038c2c330225d0c33584251469019e0138a3d00aa28e41068d91146615cc39482f906be1b9c44688670142058c49887652c8a170c3358649146a04e49f7847114625b9c28888370b122054323967f2abd015601397e31479014602a8027147a0d0c5168027147a0d3412a888d0dce1dacbaf93bd0ebe198c51a820d0a862714720848e804f009c517825500a2193c04c405180ce21b40288a2d24e24c7c5158027145e54bc5e98a2480a3019c0288a3500e228e42b08877256221b49388027145e1c8cb26858d09b214443a58a310cd64f9413194b680a3009c517833f00ce21b49388027145e1c8c004805105d628ac8d0809984c60832038c027247628ba033c027145e1c8cb6b8055a47628e2013c72300121d14446801714724ec42b6857d041a0154b8f8a2b004e2894199806700e228b40af835121e2374c04c8a350ce21d3c876887f110a45a492092070c025c0c086852f0301026619993f525060024032865f014101c6033971f1456009c512952f23fe1e9c43682930e75019eb8f8a2b002e28e49d8820d004e289419986eb00aa1c8c4468647210a28d4338874f10fe220c44387df248220643f88065014202e451889230776111429b852b23ee0d2c51682fd05260da2032c6d50f01015600b8a3927620834519864d0afa15b40048adf2eee21b451a92712ad250945188a2b00aa009c0508a250a360ccc032815f06a246948754065802e28e49d8820d14662b7c43692710e4650945158027144a0ccc3a7866b2686137c27486eb0ada5ddc51a9569146221e43f8887510be1f748bf8e8308ca19342b38a2d02ae0bf49fd818704f2101c05984630a061a8c1b4860d05a2540c513405187060e1a013c01723ea28e200bc017004e1c8c004971d1e86010c00980a124aa496cab5809914861b640af80d4804f005c2b0872306ce16140048745111a289419993f9032e28b4b8e8f4324aa0dac7e38a2b01421b2c16887750416472434e92ce802f005c2bf87230012120c43380a0802f158439183670b0a1d147a180a124c6009c516832d089a495416f86cb2392289a004c01700ca019c18f8009145e002c9318a248013005c03392630012144c00b831f00a20f2c52340518012005c033831f001a144c3a287232376593421480a110761b2c02892c7239203d447a82e30895019e00b831f00ca005c004806700e228ac7a187230142146c39b407180ce0194b8f8a2f0e4601440328a2f002e) (q (ReplayFast.packedGroup 6 0x20c2c881d90eea025c0de81c3079e1d540c341d98ece0022045c1cd0ac2012c0ec81a110f61b2c04596cb25121cec0f887671972081e05e809c83e3025c32781dd813a2a3a0eccc812cd232140328903191631bc3b3809d2e22025a0e6c01d0096068436580090ece025c326833d0e75015e08d84b5020a15c476592eb0a3a1714863959d05da051c02b83e4816b144c05a41a185e20c720cbc1971e42086c0d041ad996e496468341859e4e086c72d4125830a3a9a043c087024a12b20c7d1171ea20a6485a414d9c92380c14c8e26808f011c79b8e9d1fba39d47c285a9231e0ff209fc30706820532078c09d00960a1c2d685bb035902de0818ecc812315c4314851d23de5ada025c091009608a4381870f051d024653a83830096004c04880b70bba1abc31286610b021c3ca1593870e060d840af85730cf90246078804b1cfa1c0c04882930e1e1662078c383001a1adca1587750e620c0c0ce404b8706012a048c091027e085c10e908e809707742c087030dfa1c3c3b381f1013a08b40408229040e17e43ac8755031e083c07691472be205ac0b685ad0b76012c129862d01e2076415f849702d617e43b3870f0d1a08645c7810b0036119416781fb0399086600684a700420c92025c87b023607e4025420f83e21c3c38182290765081e0f8809d04521c3c3818207228e0eca103c1f103ba1c0c103820e83b3082c31694a907ce513c0ec420f84521c3c1d9420b8bc246e2103c0ed15f25882101c5732d7610ea0fdc00d05c60b7c1ec418f82b212440c741f183ba50ac1808307285660443528a751e6d077600692dc81e32f4407841d9886e3bac27d83c128c502ae20f8532805b00b40554197832e16da0e3c3590ee906be2b885bf2ada59045528c38833b08e40aa4197832e3aac1488eba832f0a7c14c8ea2830b3a9474587bd1bf1050e0f88562827314ec15b4133827204ca09fce9f04323b6209bc0fb004d049e2dc82ae818f0dfc06341198efe033c17b40c7818e1c1c0bf83890e1a05b40b58b910bca189407086da818f1c2c383870d045a088c114849704a6031c17b8d951fca39ec7ef8f9b1eee365c2eb81cf03b63e1c70a8bdb026d031e129809d02da004c36580f5020a033c0638167108a10740058b64818f05b400980cf027e21ec04e8229018d032ebd3843b2da21044b1c40c782fe1c1c00680cb280a5a9a05ec17f26e1017e3b1818505e25f9402f92750669017e19a81850026543437f81430e0e1c3c17882f52fca15b48b780c702be003c0938551017a148cbf2800d0afa046428383b900be43bc75f90571ba243a471a86d507fa18341eb8be918264fdc5b24185afca15b4009950d0a4600342be94a302ea25840b781270aa205741c8837d0dd60dc493a800f04dd050e0069388824b1bfc9ca40b99e6e094a00ec0072fc6007405c93b9014102e605c8a8f000e2a9c00e80270a2629fc459964d10764b1c20580f50a0a29c205cca7f003a009c55391810142144cadf964d0d9620ec53892c73061007653f801d151e010c5538561000e0e9cbef8a46803b010c553815f017249ac050801d024a20e430a9457289904965548aa702be49ac050850b0ac222cc2c394af153e2a84333848705ea4dc205cc09d000e1b9c0218aa7003a2aa4b3888772562209c05c80f5020a60ac05040b9800e057c553904d0142142c13e97430385007699b8007800e2a9c05c80270a26049407a801d14fe114c205401d800e2a9c05c80270a2600740508aab0e4615840a184852391050e0a1812501ea02e40138007154e296c96082e32059050e00e80a1024a042408080f5000e2a9c05c80270a262aac45985612c9a20ec963840b14fe050c54793f9030a291a0a1c01d014202e40138007154e144c09280f52c9a20ec963840b14fe042408088b302be050c1db8a468287007405080b9004e001c5538513024a03d4b26883b258e102c53f8b2f02be2aac3918571272e0424080851b096a22cc5c096e900c60b8c52d91c90c56132c4d283c309f610548e14125801205ba05cc01d014215c40038aa7155600242418105148e15849fc928b151d00760038aa7226e20e492080651555001e00380b9154215b400481250142007453f9569032e2a7c264887e803b04940508007062e2aa405c8aa10c9a2aac39191f5003a06ba092c0b90249001e551817f000d02e624a80b9000e2a8a05cc52104110076523856d15561c8c00480bd003a55a40508aa1153e067426484c514fd001e554800903f6296c0a18961148e076453f86eb000e0bc40e3881a800f291c55588b3004e043c00382e3153e2dac40680b91541050e5558aa90ce210fc3918aa7028615842c684b32976243c41b80b308862a8440a927123424b4453f832703ba1d4c52341fb83f6291c4b0820283f7094c554864f1556080c0ec8a7f05de14842b6800911663a0c10381fb151e053c01380770371081e21f8aa915561c8c55084a50ace1de464c8c4284072aac554843f0e462a9c0a185610b1a243c41b8aa124e2468453f8d9303ba291a0fdc43f15560d44004815f041e2aa433881fb0d1e3f0a0fdcaa90c9e0774330876e83bb2aac3918aa9087e2a9c0a185610b1a4fe441c8a8f2482121c2408aa883b32aac5368a8f038f15b400494a2818344dc060802683730e140fd419d9542) (ReplayFast.packedGroup 6 0x2ac02c835f0dce012c3aa823f010a5762055d38b1f65011e006817f0eea1b9c2c080090052125c1148223045a012c0e5823d2b0608fc2a785530aae1cb4abe80a922fa0a3c38280ab008e00f435e40ab8026003402c82df038206f42de81fa813300a404e800d0eea002402c86eb0452006c02581cb02ce58141938757010a45f4165810d01322fc457597f516c1026600d800905c20262042c16701561b241f686d701ea0212055c16700b21bac14186c30eb61c6c07a851b010b0b24005841c808f39ac7d88f8b1eca38240ed85d71f6500a60bf800d28561dd401498110dce1cc42c0815f0012004c02595830472074c1228687288a021407680470c4a066c4a08623127a19dc0df810b017a412c16e80879af23d2c6a74047801a50ac3ba8029302208e439886e72b06012c0234085a856057c0b88573270e011e79b81e5008d00a6a15800d00521acc0e34029a85600340e38087010a07942d481a7005250ac1818301064e006c004804b0d221aec21b814104e660ec2bb80f91062065c01582b90ece0904055814d031e02c41a283228157065c1688437016e032410d80ab020e00bc89b9281022e20e2064c0c901a20a6409240d19dba3b3c76981771bfd03260c283451be902de05b8e531d160a6474840b7843602ac82490470fee4112058c0d5025e05340c783d3068a0c5482f4087a8560c0c0258680810b50ac1818f36805300343ac86ad0ee9000e3d687b1234e1e440db80030161006e0bf800d0eea006c1b19782803700343ba9813010e062c00687750012004c02580290aa6134c116801b010a12a42558405291a0114aa7408583160474009800d010a521c0518405094e55f41d0810a81470114abe4085845a154c009800d07de553c2538405007a55f200dc00d0eea00a43aa808709a608b408e8af90e42006c0918009009600747eb8fd51fb23e8c349820d002a1f84289842905321262014c087031600343ba86e7048a1d9200dc0870316062408e850309e600343ba86e70012004c232981301661d940428021014615cca15824900520c6c312801a810b1194009804b001a0f7c2028ae1010a115a051c22d08ca0624009800d004215cc00d8439014618f2059c465001a1dd42a9875509a6116c11691af0041021604283fa811732dca2e8cfe80bb01742544087801a18143ba405d894e0f84aa740098012002c025800d00ba2e3404587750eda0324294800b0daa02cc04380b701ae21dc06840d7a562209ca0693c702f606441cb920a81a3002cb888903013a291205bc6d5001644dc41c92412e22240cac6809d1729021e36a8529016e03440449309010e5f3c30a846529fd034628585650daa12f406888390c2a49049e397111206027487340d18b0e52bc5d540b78ae64d942aa815f285608b421c820308ca0e5c9e7940c8167159436a80c900160034059887710ea21e4413885f0fe202dc5d8850d0d061304083839726ca080c0af82d4816f002c00680d117160bc405b8a5081a31b9c005800d14a24f4404481672afa4c2498785b12f9e0c9c5dc84650eca1934b6040c98016003407a86d5257202cc43b8873104e1f444ab8bb101ba003404480b710f60b4417a8b8b22760a9c0b38b9903520272059c00d2e22240c04e8b9881171d9c0058b8d02210176006805d0eea5f7c005805d0eda00343ba80130096022c0d78bc70ac2032405986cb0e0e02dc5d794bd10724904b389289013a2e5a05bc08927be4b9427785b1039902ce025800b002606bc0068bc70192158437381a1171203442c3827d175e02cc05b40d18016210c41e87f110be48441938329172e5b7c04e40b3801a002c5e3856109ae035c908832706522e5c04e93eb0c9e19ac34f844910b202cc40a80d12556124c01740d789b2136c00587e70fda1f5c42f913f172e0274b97950e819311e42388baf016f226c5df408b80ba0284006877500161db406e956b0d96002c04589f5013a29146c895bf14961444b348a488117002c16f82d3089655c4521405d84ca0324132800b0ece035a004c05d2856125c0044087a89a4f1c07a83972bf901760098009035e14a4079804b001a02740af808b0ac202dc3ba80970b021b9c398864f023e051c07f810300ba5b1c67a80870b6213d48e1841112bd021e2388561089e338c13e83bb106e20e440a92410e7e14d4b80972c80bb025c327800d0eea1584025802f270e01742278ce3295e20e492096710d96021cab08bfe80bb1b9c04481cd300e05f45ff81a900b9073609d948722ca476a0a3c6e70a524f449b28bff270e06a4ab08ce30112051ca43835d00bb560c02e411f8daa5c4443b92b1104e5034a2680f526ca5acc44d811e816f0994004408b801a022c0bf87748117022c0af809d002614a400480f3009600343b380150c9e59c443988750fa21f2405b91db010e0b440b381a90546087c13c81ff288902de045800d002a59c443b88270c9e004c00481af19fa159402587070cde02dc15b849b039a03d44ab84c719ca0e5c044907a839b452c2ce8f188117003436586d505890026004800d154d00260218561011600243b396cd0b1a20e40048767012e1584920967125120772045c08b055200720c3c5052ad5022e0e6808b10ee4ac489b8187190259a464241878ac221dc958858d226e004c006887b00f2)))) (q (q (ReplayFast.packedGroup 6 0x10201fd0dd21a6438c7798ebd24a638ca01ec0190006058a007c03d0032095404680950f7e014c1e286e70032003c01f822d000608ec11482230482090c12982f700b24374871901d20aa3af483c8ef321ca073c2fb403f8ae2146c001871f007d003e2b8851b00061c7c007803f8dd64e6438e8715044a027400180c71eee45f4bd4400f813a15c428d80030e3e00641168013001a0a1c0079111221642cc03886910d32441c114902f007e58cc14b82f70202042488981f503ce132c0654071813a0064006817f002a194410687e1035a0d3c05a8cdc801f02740098121001d019ebf1805d8b0a064a025c2132bc20d048f14047a476017a020c1ed301100d601a8003008208a41984041806a0dd412182352856000c00683012d2e01741c0403586ea000c00c82f7056200d41148530806b0dd400c82f72856006e0bf801b063e027405e921b02be000c01a857726ca01d47f24035813a000c5c8401b813a0c7c0bf80bd2436057c001864707c64e1c2b9801b0a36038200dc0031eee06a400d4019806a000c02596c302360bc48a886eb0032011c294801310f6024476583f300822194ad980e680970064023803500965e5c18f820680975e5c04e91cb0022465c08a83070d86004c2e2970500e100d600c8047307600d400197ba806b00640638034807f000c3014035807e000c9ca94c90072011c0d98034807f0064023803f0073000c0c6401980320954023800305e61c5c2b195890dca284c246825500061c5c2b1878c8033000c50980470032027401c857700ce07bc0a193db08ed00e600c809d0006284c294803901fe012c49e83070fe601c4358862480e3000c22a404b800614c201cc003050100660018a13008e14a4a15807100ee022c1438d87010203bc14285ad0b6a16ec3728019002200e404c97a1014605a402585830369028e13686268133011c294858101e2141ca60862c811701dc038800304d101de038800309621e340b68003096201c45098047002601dc23b86e7019e031203bc70123ae04ec0b5816d000612c4038942b045a284c02385290026003420b836d0bf60464025860f1042164c105856f0c425b442558ae1217101c6a15822880cf000cac4871703e64e5202ec00307c615dc099404b8006284c1b2800f054a12c414a40478006011c17a95a30f6d011e17a810502d605b40018529009629840fc806709ee13f4373804720fa01742ac95f3061e04f202ec1050096000c17a81f900261a6c294804720fa298405380b88097004c17a869b01fe000c294887b2fee4e546f192fb187e2a5c03891cb020604141da895900ee05b4009800d0cde1b6c15b86c127e2171c0b095fb0262128c7fc4047800625a201ac003045229d40f2812c80070e0c00140298dae29c200dc1670dde2d940058bfe801315cc9c3400382fe000c0048543001a1dd43739582801300240148229044608b40258fdd1f2e39d47b88f85006a073c97887ad0b3e030c77282451fc100260148497000615cc0b68047005208a4004800d003602544e0826b03ea2b847d78f6d05363c1a00dc02904a6006c004800d000615c42b9816d00520274023853f0a7a08a4025805d0e0e071437f871108c20ad428397f107d202640bf8020808f000c045816d008d022e014809d000600a4114801b009615cc2b8870703fa125c02ec1cb0145011e0148229001201741d9808b015207140bf80290452006c004800d0096000c2b98571014638442a18775008e591434c84a71091028e00682cf02fe19ea045c029013901760148496800700a424b8002808f0834045800b0291000e0bf800d008e00a41148223045a012c3ba805d0146106405580ed15f202748a382a905665a840018f611ee2398c7b78f5f1dc6026ca7585f50375000e05780031cce39cc725931b1cc9000e01a964f1f2a3de40e785f500064bc2057cfdd1f2e39d47c281cf040102ae05580a3083201740238707005208a4111822d077a02bc01a846b2c9e3e9414b8fe2815f00a41148707077a088c1168f611ee2026ca758029045a003400d82291ee2012c7b785cb04463d843188f751aea0ef420c87750b021f0c3e287f90efa195c057839f02f63dcc7b5827f0eaa109c4af40ab8146106402e8047001a1c1c3ba8009003600a41148223045a004c0259359081a02c4232847d08760ef4022809d04a639bc346803b01b2071404a861f0b7a0aa416783b50b9202ac7b08f711ede3dcc7b18f75013618c42f982fb0d7e03a2055c03508d6593c40040a380ba011c00687070eea00a41148223009602ac05880a309562b8413f40a38052011c00687750e0e01740258223045202ac058800d0e221bfc3ba80090052004c02582531cde56c434680d3038a293c11e9565024e028c96f40b181da2be404e9645228d02ae116800d0042129c13f8fd71f263db4738809d228e0acc7c085d680bb00343ba8581008e1c4437f8707001200a4114822d08c202a40e282b5013a02040b8957d0a0e1554b22805d0872008404c40a98052094a04ccfdb05b23db2023c02904a6011a042c465086e0fc2023c029013a0024006801b0052125c0bf87750452088c1168013008e02ac02c835f010a0264b10823d0382154c2ab872d2afa02a48be85bd25de02cc1674085801a05fc3ba8009005208b411182290036) (q (ReplayFast.packedGroup 6 0x24c5d58573018e01d45c980f528b5024e28595cd1072185492086d507ea5964ad680f501262e4a083c655002103ce0798d15020e25845d64107807a03cc68a805f167615b40868cbb02be491401e8ce101e6345402f8b3b2fc6137468c40f3820e2eb44ec80f301a62aba079d7372c9a00f40858d1301e632ec0838bad19c220dc41c92710c2a0444647942505863462088d7d703562cea085c0f3197615840838bad155e00f4670800f2436127c6848c8f1a32195417f40f3820e2eb44ec8aaf01a6344ca2e80f31675041e08581071975042e01e8ce101ce346408591f91675042e08580e71a31042e0af90a11e86344a083c10b020e2aba086c03d2ac63382073c73101ce0d640ce410b9a1236440bf8d16820f00f406a8cbb02ae338419589d924522edc59d82d10a5243fc01640ffa70e0042003c03d000d03f61cc809c81e714a407940778a86155c03b403b820603fc01d86e92b9616ba01cc0c7007103ee2d585b281770d741f180ba8003000415e40f9800219fa078c0011d9103be00086b881d3000498040e78002060a072c0012045038600085fc81bf00046fe40dd8002526a039c00100e5036e00089ec81b300040bc40d78002139206ac0013029034e000873281a3000494840cf800223da066c0010c85032e000884c8193000471e40c78002528a062c0011035030e00080cc817f00042f740bb80025ee205cc00103a102de00091d081670004b4e40b1800257da057c001123502ae0008bdc8153000476140a780023a3a052c0011fd9028e0008ec4813f0004760409d80023eea04dc00121e902660009058812b0004855409180023c4a046c0011ecd022e0008e58810b0004853408380024252040c001214901fe0008fb880fb00046bf40798002360203bc00102e901d6000816e80e300047e2406f800239b202cc0011ef9014e0008e0a809f00047d5404b8002393a024c0012085010600090c0807f0004864403d8706002201cc001034615ea01bc08f259a1f8201ac0011f7900ce000867f1bfa1e142208e971d1e027c027402d800206e2012c00102e500861ad8194803f017c106401b825600660268032802300047e0400f80020ba2006c0011f7d002e0009122801300047e34003826e0282000c01b00020b04000837f0006000400882548007000412a800d07c50006000942b0036000c7cd800b0006385411680031fca39ec04d8dcb013600b2000c01b000602741ca800f013a057c005801b000616a453a80191e5638147a98f570b9e39846b880010436026c7ad83d10bd23d5435a80090c0d006604e801b000608bc13b400f803203d404e815f02e215cc0074019813a004600d800304ed003e00f9386801b09c4113400b8016000c73d400b800600d4005800d004a07d40088d97001d00460068a61004a07d401080350006027400c86fb0e1a365c07e803900221af2012ca610006063401086c3001a298409a8003206900860068255001600d401081f5007900865308003066100360bf800314c2006c22a8bbd0016003409c804b004900360018a61003600d422a800d03ea089a006c4e70179002e01a8a610036000c005845503f21ac40fb82270179002e01a8a610026000c006822d03f2002c35585f9008200fc12283cd07f20fcc1f58437034a0124010845d0a82155401b80530f7e165c9514037806a07e401f808300f200da024c22d0036000c0244053800608b44c7843700360034010866d08ba1504267802f01f63c747958f5b1dc226bc1844037806a07e400c808c801705fc01b801b045a07e412a80350006010401f83cd07e610dc4c7800b00930124845400b801a06f4010800b01b6292a024c09b223e445438994ea806f006c1168a6103f200d4001800d00de010401f83cd07e6021488f9121222a00dc3fc908b0f8644b477b404187ee00fe00c8094806b00d41168003007e3f9201ac0490082298400d801300062ef410b845501be09d40fc8d9f0bba1ac409c803500a6094431a86590bf246dcb798eda80a71ac42ee8fef00da53b437583f905761c62024c04114c2000c024804b842e3dda024c041007e2984001822d01ca40f489280df223e174477c8049224e08fc83181cf0b3e11d2024c6972259010601f8a610036000c84883950459009600d80031ffe009484982a101da0a7483c89d100fa078a01fca610036191c0018455092d00f600c93e3007900e6001828117be5eea00dc2230072006c1bf8608803700e431d942b003605fc15b40398092010401f800300920c1c01c80c7031900e600f803900060124181823916e200fc18380be807f000c024830304722dc411b801f00721b2c1868307001a16a4c1d838903d629d412e81e92432021482681450c7e00fa01cc04906fe0c1c12d852700710126a15805900a60dfc11b82390682007c130825b02c215cc038977b0096084c337851b0092004c00684390876132c1d0817128121642025c341014a08449f8843902e2012c26593ff282a13fc8af944e80e316ac2f593f104250166a158375046e08e41a08013000602ec3b086a10a3213c400f82610a8613440b093f108720e8c3a8405386fe01fc1df800300a60d4c00f81610ae60c4409f405386fe01fc1474041863e006e00d8003060e14c200dc09d0006006402085630e2e006c17b40418006) (ReplayFast.packedGroup 6 0xb7c13c950314c5040e2b88027020a163a06bc047000e2b4c5db8a9d02be035c08f836b09b6595206bc007065e2a34178811b01ad00fe36580070ae2043c170811f06664c8c0af803f15a64914b7440c9800e15c4ab5802705c2146c92380f5000e004c08792f92dd213745698a9d0afa05fc033815f019218740078515262503268d28103158100febf180470a2e15f42b8803f0e0e1cd201fc027021e001c365811f019200fa08fd20d28460daa064c6fb0e161b5c0038333065e2a3417791dd14ce089406441198232037201ec08f001100de01e8036823b00f40c0401d807a007208cc03d03c1045e01e81c2822b00f41c94111807a53da086c03d139d042e01e88b2817b00f405e4107807a29fa07fc03d151d03ce01e8aa681bb00f455040d3807a291a05ac03d155102ce01e8aa2815b00f467b4093807a1dd2038c03d06c9019601e8cfe80bf00f465b40418a4a075a01ac6d500e100a60bf938680430224007401f86b602cc0b284590041003e0bf800f00ca00d45d980291982007c020832924061f82020c065003e5f8c020800f0052330402f87e105a6024c05a820c8127019400780351766007cbf1804100be1f84169980f2502347202fc065003e5f8c0208035001e2ecc1d884e1041900d6014800f00ca05fc66080350a8a010200fc05f0126010400f80fe80bf00f400f80650126010402f8b410052558c6614093803e024c03280291986558c5a087290abe219c365956b1a3d024e00f8065176a2adc0498b410052330c9d097b11929024e00f80291986603cbaa8d1e805305fc06a8029001e343c039d387020d00d6007801f02fe5f8c6924029801e007c0bf82c31a49003e049800f058600a405680931726604c0148a90801f003c05680291726024c03297450069003e348864f0022003c9c340298126037403280d300e600a404997b12fbe28c2069c073015a2922039c09301ba02b4085892100520194bd8803515ba036403980d327ae142c1a38baa805300a40568b8501e6042ec09809281e700a454040ad8126037401480ad01260194373854518e203ccb9640ad80ca042c1978093015a0dbc16140ad80ca0444086801301b20974545810b00ca2fcc0568cbc821b04340328a8b16390446032810b065e024c1b78a8b05862a42086c0652dee042e04980ddafc60102049c01f156e00f4085801f01ba010402f8b4101260194207936f19864d34688410b803e037402080ff92c22ed206ec03d0d22161406e4093803e1a443278011270e024c0078bb48127019400f802901263252014c03d0d2200a406e8029003e042c6618ab70d22103c9b7864f01fd042e014801f02161dfc5da410b807a0194014801f2ac61514020805f1681040e3268010805301943798029240600d408180292fc6480c0328035008236445d580ab0aae5912081d743172500a6bf186f300ca01042a280292c6e03ce33582c32e861094079402980522c741789571018900a6081832700820194b7188430fe220ec96388390c2a1bcc0d586192e7632f407a8bf30052227a081c041133615840328a910e86144c2858b1d01b232f2069ca49124203645d7409382260cbc1cd401f82060f6c0bf81030ada3a0c290810b021a007c06984a5087e04444f189e519822ecc687952f0126476443686e10dbe18bc99441118a42043400f80d314920194548934d1559034e2c2874500ca034c0c980f3006a19c4bc481510669007e01e805f003e2ce4bbb80f3091628c2086c03d0a42017c9b78209004e019401a80f301560544bc486711569042e4b08103807a05fc3a280dd8eea002200fc03d2762007a032c03d0206010403285710215019606e803d00ca2a7a075d6450d1a150c2a985572b6e1b34075803b004903ae01e80eb015612aa032c03d173e04346748111007a040c0208ce30aba113c998883924820192088c03d020601044dd80d91656144c674811119be1c8cb26974f0caa125a088c03d137603645958103008203546d88cac821b00f45cf8103008226ec373817f19ce158408684b50ae20364595948f107249040889229064e04546569693092d04560af80d52e860332088c03d0206010429c81571a960b0c656410d807a040c020810b99c64ae407a8074820700f4bf18ce9020603cc4b08b9f00be2cac2b68a9f2eda339c0a780c71959040e29080d3007a2a7a069c48b2639024e344833906f501ce0818074808300f46728073197e024c0208bb106ae51c4559409380e6039c65f4073956600f467280931762055c19580731a46277cab18b3d01b2346c2b286d5074e1f8c94b8c90812701cc6919813156501ce01e8ce513be2acc0398bb101a6346c1969429040a517407a8c91167a0bc42094073807a3394049803d19ca2acc19689df257e3244178810b00e5024eab18b3c808301040498b3c8083348cb8f8c9105e20ccc1a890d7180e0102085c07525d6156c07a90f31a35024e0af8d232776346c2b885a7004900d6079803517625f8c5da93b117665ddc5d5936f149100d60498b85006a0bc41778add0e822d8a01ac093170a05fc52480f3176611c42c28921006a128c2b9807315ba0b84027407380e621ea049ca4901e6024c5d897e326de4ec45da8bab2eee2eca049c92101e6024c5d7857101b22b7417080b509322e4c07a858e8127))) (q (ReplayFast.packedGroup 6 0x2fa005c00b000f001400680070039003600680530036029c002809f017a07240f680a303320f4c2fa85cf2999001e23281a7002e191c00682210f8e216c029801b014e0134002809f0062038c025801f0146001c1e981d500d61e0c8d394d50d3d007e0f683e2801b014c00d8a75003e01641fe800c802f014c00d800514ea004400b8023013e02641fe809a8047008c0068c4700b1008e05187bd014d007e0028016803708cc00d80ca803b29d4000401b83be0f8a00cc25d0005001600285a9001500160018019000a05fc2f3938704ae10b41d083ad003a097400d401d84f6037a00dc00f06ba03ec05483d501c900660bf801c800b05fc2f38005232a0ed41d7802b008a10b4218842b0d8a003c05480df07aa19842e9821501ca391407d80f100da03a40e4801b003e006409580ef0115007e0248217014d006e048801b014900160bf8005085a4e1a002c0292de605fc2f382150052008c0ad815d074a179c0028585003e067c0d891c3194d007e011815d02be15ec0ad854b0aa2179c0bf84310012007c1d28419079a02a406f80f10626024c2c891c300821b9cbe7870f02aa016c074823b017200ca011c5e702fe10c4004801f0d8a008a002c5e702fe00a4218801f0d8a001200fc54f0a92155c3034005803e05fc0148009000a008e0888022800b0e942f385510a9605740ad815902be0c4c2c891c3000a4dbc65380bc800b2f0404980410dce0554002805b0476018200fc17f0052002400f83a5085610c42f385d306261b1408880930c6e010437380230aa205740ad85912386016c03480f901521104078401f82fe10c41d2842b0bce15f49b7851f017a174c18986c50c6e007c2c880238b52021c3d0401f8c5601ea00ec5e70d89005e029800d07a60272003c09f068a028a002c0ad1696558c666400187fe000400740038006008c002800702fe1f82003c00300462a24012801f1486001c073801c800f001c00b96e3004a000c00f8023148654241b7848713662a0a002c0030046229400f8a43002e001c00297e309c62a32012c003003e008c52180170252001c53e92a122fe20dcb718a892fc601c40284023804a009c0118017000e0b6cbf192f92dee2a62012c007004e0cbc011801705b6007c001812900aa057cbf1802d014215c4012817f01ea126400a8153001201fc027852f01b61c3cb0486930019009e011802702be00b405085712fc6005c003801f14a2009407a8498805b507400b4027802e001c00f8a452f625f8c5284023800e5c7c003801705b6007c001812900aa295400e941d023e028436580c8802f001c01680270076007c00b8a5500062a341978113004500b601680268077000c003801f005a158401d803f1486291402182d32ee24a2201fc02d0076010c2b08003000e157c9078a7c8077004c01d8187014100ee016817f08120b0c9c380730022193c55f402d803e011c52880031512044c003832f00470b4c021811e803b000c003832f06662a32001c01d004e000c3758007003e0b8403c8009009e0bbc383870f0e2200d400680a10ae24774a5480530f7202340ed8a3f14c65f8c064401d8026000c3758007008e14a48a5887b05e2041403c807d009e1c2416f802d14c650bc0584003800e007c2b0801d004600ec08e800306f2035c064403b82be00ec01390a1000500ee011801d000600fc0644023803a001c00f8a55002e2d0c0018a450ae2031a00ec0070026000c02b9719004d000e05092b901ea452c00140078046001c06a80fe800f00ec0598081016a001cbf180f3004615cc04189c50c9e007400885090a160d7c12580a08107007c06982f90102001cbf1803b022e03cc03a80f5010a009cb7482d104a6031201dc01d000e1b9c01d974301fd00ee04080072fc61b9c011808302360bc4126840d016a03cc2b080070216003c08a94bd1072490432d803a810b0414ba980a080775914346803b2af9020e00f80d302ae020405a80072fc603cc2b080230216009ca478837107245fc920962b0cb604540754081800e5e4400e40238216001c06e802308ca5f8c079811908d21404059402380ea001cbf180f301ba03d40bf80b50046041402190690141008e32680f501e6009c28992b90b12028407f8109020202da00fc1030552007408397e30206041c011801f015e03d415481590b062a6419480c10142603c287944b228e033c04180810eae1d64383870f135a545404a94a9010a18e400a86930021030607a85650daa185a057c34915320aa4a2582d32fbe009c0a580a114e25e5c06887070105007e03a8107018603b407a835b3022040c999802705b609e415496ff0dda007c45180a0803f030c07684a106b6160c2b881090a3602bc118801e8047041c011835b0206043c013849901ea0564c0880c1014212d42b880af2062523462040c1821e0302090c0730585008e08780270206144c24c80f52f62041c0ac89fd15360d8cabe81550cd64d940118a92821f5f7c083c103020e009c023980f22e60284193971f05a64a04569410782065c7c4b0845115a5040e0bf877f12c203f408197df004d040e0839719151103f604980088163003c0508abd016203f206bc02700261b643658007020a040c06b82d322962a32081c027008e040c0138007002e2a645368a8905e21bac08d87a723fe) (q (ReplayFast.packedGroup 4 0x185400081ab00c900060338017002a00242b0820d291e20ec9638513021a003c28d857100021f846f2840b00be03d428292468003019c00b801500120834086800f001a017c3948b8100c60004005400d86be15c425a86e70b025d0c0e9815f165e19dc0664005a49a017a001c0050005002600797e3002a005c004820d07ba00542b08017001e004c006806300020b0a009c0172dc620dc8bf92a110764b1c00987e1001e26c466a851b0c3203d4abe91410c925882009c00f2fc6005400982db041a002600380088027000c00b8013000250ccb7b851100420832009c017231a000c00d801d0ae2007c106801301b1007e1978499134648a200ec00f0586335200dc32f2501005e00780172fc6005200bc569007a5c64106400f80ba03f2006c2e111a1002e24b8002800f025c00a800b05a20b4c3f0811b0006001c06a98070189002e00a800f001a000c06a800a801f0bc4027400d811e1f8401b81132b26158494080f72b4e3352005c0150026024c04780d9000e002c01780350e0e013a005c01301b2251c0038489009e0bc43f0832f2502048466a40078026036429482df05a61f8403a887b2ae603d40448c0b18224d440074005b02605fc0ac833501f90006005817f000a001c31d800d0bbe0002006d387085e00e2003c06f000e) (ReplayFast.packedGroup 2 0x800b00060042000c0010015000e00180288003193c0004003801615cc06380ab0a96154403b801901760382000c17f0006002400b800d0fc200140008067000e487c007400d8002019c0038d2d001d0006033801500121584106948f1072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36574 : (runProg 6 (evenMask 217) (s36574,get4 s36574 0) p36574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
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
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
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
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h78 h80 h87 h88 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36574 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,Z7434,(R u1 Z3 1)⟩,⟨(R Z1065 u23 23),Z4660,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1887,Z5377,Z1887,Z1887⟩,⟨(R u113 Z2613 113),Z6738,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z181,Z3883,(R Z7602 u30 30),Z181⟩,⟨Z1293,(R Z4840 u8 8),Z1293,Z1293⟩,⟨Z2078,Z5664,Z2078,Z2078⟩,⟨(R u87 Z2822 87),(R (R Z6937 u30 30) u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 Z492 78),Z4102,(R Z7792 u30 30),(R u78 Z492 78)⟩,⟨Z1493,Z4960,Z1493,Z1493⟩,⟨(R u107 Z2238 107),Z5778,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3087 124),(R (R Z7178 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4488,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1664,Z5247,Z1664,Z1664⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z6260 u16 16) u30 30) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3339,(R (R Z7314 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R Z7455 u30 30),(R u65 Z29 65)⟩,⟨(R (R Z1121 u24 24) u30 30),Z4718,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z1962,Z5447,Z1962,Z1962⟩,⟨(R u124 Z2668 124),(R Z6809 u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z231 65),(R Z3991 u8 8),Z7695,(R u65 Z231 65)⟩,⟨(R u26 Z1327 26),(R Z4860 u8 8),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2095,Z5693,Z2095,Z2095⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6970 u64 64) u70 70),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4218,(R Z7841 u64 64),(R u107 Z556 107)⟩,⟨(R u78 Z1553 78),Z5005,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5807,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3105,Z7216,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4525,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,Z5269,Z1768,Z1768⟩,⟨(R u49 Z2497 49),(R Z6348 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3439,(R (R Z7345 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7491,(R u65 Z65 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z4769 u8 8),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2006,Z5469,Z2006,Z2006⟩,⟨(R u113 Z2725 113),(R Z6862 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z330,(R Z4023 u8 8),(R Z7733 u30 30),Z330⟩,⟨Z1403,(R Z4882 u8 8),Z1403,Z1403⟩,⟨Z2176,Z5721,Z2176,Z2176⟩,⟨(R u113 Z2924 113),(R (R Z7002 u30 30) u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z606,Z4272,Z606,Z606⟩,⟨Z1601,Z5028,Z1601,Z1601⟩,⟨(R u109 Z2315 109),Z5865,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 (R Z3183 u30 30) 62),Z7253,(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨(R u87 Z979 87),Z4560,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1815 107),Z5293,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),Z6540,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3519,(R (R (R Z7366 u16 16) u30 30) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z7561,Z139⟩,⟨(R u88 (R u87 Z1235 87) 88),(R Z4793 u8 8),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2047,Z5493,Z2047,Z2047⟩,⟨(R Z2782 u126 126),(R (R Z6916 u64 64) u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z386,Z4061,Z7764,Z386⟩,⟨(R u26 Z1425 26),Z4930,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2218 43),Z5754,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3016 43),(R Z7052 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 Z657 109),Z4346,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1617,Z5198,Z1617,Z1617⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6170 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3261,(R (R Z7294 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R u88 Z1020 88),Z4604,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1864,Z5323,Z1864,Z1864⟩,⟨(R u113 Z2551 113),(R Z6628 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3595,(R (R Z7392 u16 16) u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3660,Z7439,(R u1 Z16 1)⟩,⟨Z1076,Z4674,Z1076,Z1076⟩,⟨(R u45 Z1892 45),Z5391,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,(R (R Z6769 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z185,(R Z3895 u8 8),Z7619,Z185⟩,⟨(R Z1304 u90 90),(R Z4844 u8 8),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2083,Z5668,Z2083,Z2083⟩,⟨Z2830,(R (R Z6945 u64 64) u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z503 78),Z4118,Z7810,(R u78 Z503 78)⟩,⟨Z1498,Z4991,Z1498,Z1498⟩,⟨Z2242,Z5789,Z2242,Z2242⟩,⟨(R u124 Z3092 124),(R (R Z7184 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z761,Z4494,Z761,Z761⟩,⟨Z1678,Z5252,Z1678,Z1678⟩,⟨(R Z2457 u16 16),(R (R Z6270 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3359,(R (R Z7321 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R Z7459 u30 30),(R u65 Z34 65)⟩,⟨(R u88 Z1132 88),(R Z4736 u8 8),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1972,Z5453,Z1972,Z1972⟩,⟨(R u124 Z2672 124),Z6840,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4003 u8 8),(R Z7701 u30 30),(R Z244 u70 70)⟩,⟨Z1360,(R Z4864 u8 8),Z1360,Z1360⟩,⟨Z2100,Z5701,Z2100,Z2100⟩,⟨Z2871,(R Z6988 u70 70),Z2871,Z2871⟩⟩,⟨⟨Z565,Z4228,(R Z7851 u64 64),Z565⟩,⟨Z1573,Z5011,Z1573,Z1573⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5823,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7225,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u26 Z894 26),Z4532,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1772,Z5276,Z1772,Z1772⟩,⟨(R u113 Z2506 113),(R Z6498 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3773,Z7498,(R Z87 u70 70)⟩,⟨(R u87 Z1190 87),(R Z4775 u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2020,Z5475,Z2020,Z2020⟩,⟨(R u62 Z2736 62),Z6879,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4028 u8 8),(R (R Z7740 u30 30) u64 64),(R u87 Z334 87)⟩,⟨Z1409,(R Z4888 u8 8),Z1409,Z1409⟩,⟨Z2197,Z5731,Z2197,Z2197⟩,⟨Z2942,(R (R Z7006 u30 30) u70 70),Z2942,Z2942⟩⟩,⟨⟨(R Z614 u80 80),Z4296,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1605,Z5036,Z1605,Z1605⟩,⟨(R u109 Z2320 109),Z5990,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3229,(R Z7261 u30 30),Z3229,Z3229⟩⟩,⟨⟨Z989,Z4568,Z989,Z989⟩,⟨(R u107 Z1828 107),Z5299,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,Z6554,Z2522,Z2522⟩,⟨Z3531,(R (R Z7372 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3866,Z7584,(R Z162 u8 8)⟩,⟨(R u88 Z1239 88),(R Z4801 u8 8),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2051,Z5499,Z2051,Z2051⟩,⟨(R Z2786 u126 126),(R (R (R Z6921 u16 16) u70 70) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4074,(R Z7771 u30 30),(R u1 Z414 1)⟩,⟨Z1445,Z4941,Z1445,Z1445⟩,⟨(R u43 Z2224 43),Z5760,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7073 u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4353,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5204,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),Z6202,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3296 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u88 Z1026 88),Z4620,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1870,Z5357,Z1870,Z1870⟩,⟨(R u113 Z2555 113),Z6658,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3615,Z7400,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R Z7444 u30 30),(R u65 Z21 65)⟩,⟨(R u87 Z1084 87),Z4690,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u109 Z1925 109),Z5404,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2651,(R (R Z6774 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z190,(R Z3976 u8 8),(R Z7629 u64 64),Z190⟩,⟨(R u26 Z1310 26),(R Z4850 u8 8),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2087,Z5675,Z2087,Z2087⟩,⟨Z2840,(R Z6957 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u43 Z522 43),Z4194,(R Z7814 u64 64),(R u43 Z522 43)⟩,⟨Z1510,Z4995,Z1510,Z1510⟩,⟨(R u43 Z2247 43),Z5795,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3097 124),Z7192,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4500,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5258,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2478,(R (R Z6282 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3378,(R (R Z7325 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,Z7470,(R u1 Z39 1)⟩,⟨(R Z1146 u70 70),(R Z4742 u8 8),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1986,Z5459,Z1986,Z1986⟩,⟨(R u49 Z2688 49),Z6846,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4008 u8 8),Z7710,(R Z272 u14 14)⟩,⟨Z1387,(R Z4870 u8 8),Z1387,Z1387⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5710,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u88 Z2879 88),(R Z6994 u70 70),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z588 u16 16),Z4236,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1579,Z5015,Z1579,Z1579⟩,⟨(R u45 Z2306 45),Z5834,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3147 109),Z7240,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z932,Z4538,Z932,Z932⟩,⟨Z1779,Z5280,Z1779,Z1779⟩,⟨(R u113 Z2510 113),Z6504,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,(R (R Z7357 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,Z7527,(R u65 Z115 65)⟩,⟨(R u87 Z1200 87),(R Z4779 u8 8),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2026,Z5481,Z2026,Z2026⟩,⟨Z2750,(R (R (R Z6901 u16 16) u70 70) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z341,(R Z4033 u8 8),Z7750,Z341⟩,⟨Z1413,(R Z4894 u8 8),Z1413,Z1413⟩,⟨Z2204,Z5737,Z2204,Z2204⟩,⟨(R u62 Z2963 62),(R (R Z7021 u64 64) u70 70),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z618,Z4324,Z618,Z618⟩,⟨(R u87 Z1609 87),Z5042,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2324 109),(R Z6058 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3236 u64 64),Z7274,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z997,Z4576,Z997,Z997⟩,⟨Z1850,Z5315,Z1850,Z1850⟩,⟨(R u49 Z2526 49),(R Z6569 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3566,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3875,Z7590,(R Z167 u8 8)⟩,⟨(R u88 Z1245 88),(R Z4805 u8 8),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2057,Z5654,Z2057,Z2057⟩,⟨Z2795,(R (R (R Z6926 u16 16) u70 70) u80 80),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z449 65),Z4080,(R (R Z7775 u30 30) u64 64),(R u65 Z449 65)⟩,⟨(R u124 Z1449 124),Z4948,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2229 107),Z5764,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),Z7133,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4366,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5212,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6232 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 Z3308 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z1030,Z4630,Z1030,Z1030⟩,⟨Z1877,Z5363,Z1877,Z1877⟩,⟨Z2574,(R Z6710 u64 64),Z2574,Z2574⟩,⟨Z3619,Z7407,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,Z7450,(R u65 Z25 65)⟩,⟨Z1102,Z4695,Z1102,Z1102⟩,⟨Z1943,Z5443,Z1943,Z1943⟩,⟨(R u124 Z2659 124),(R Z6784 u30 30),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3987 u8 8),Z7690,(R u1 Z195 1)⟩,⟨(R u26 Z1317 26),(R Z4854 u8 8),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2091,Z5681,Z2091,Z2091⟩,⟨Z2852,(R Z6963 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z547 107),Z4210,(R Z7829 u64 64),(R u107 Z547 107)⟩,⟨Z1516,Z5001,Z1516,Z1516⟩,⟨(R u107 Z2270 107),Z5801,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3101 124),Z7198,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4516,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,Z5263,Z1742,Z1742⟩,⟨(R Z2486 u80 80),Z6306,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3390,(R (R Z7330 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,Z7483,(R u1 Z44 1)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z4746 u8 8),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R Z1993 u70 70),Z5465,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2713 113),(R Z6850 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4015 u8 8),(R Z7722 u64 64),(R (R Z321 u8 8) u23 23)⟩,⟨Z1391,(R Z4876 u8 8),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5716,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u88 Z2885 88),(R Z6998 u70 70),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z593,Z4252,Z593,Z593⟩,⟨Z1588,Z5021,Z1588,Z1588⟩,⟨(R u45 Z2311 45),Z5849,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7247 u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z960,Z4552,Z960,Z960⟩,⟨Z1784,Z5287,Z1784,Z1784⟩,⟨(R u113 Z2514 113),Z6526,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3501,(R (R (R Z7362 u16 16) u30 30) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R Z7532 u30 30),(R u65 Z125 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R Z4788 u8 8),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2041,Z5487,Z2041,Z2041⟩,⟨Z2770,(R (R Z6908 u30 30) u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u87 Z345 87),(R Z4047 u8 8),Z7759,(R u87 Z345 87)⟩,⟨Z1418,Z4922,Z1418,Z1418⟩,⟨(R u43 Z2213 43),Z5743,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2986 124),(R Z7032 u70 70),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4332,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u87 Z1613 87),Z5050,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2328 109),(R Z6086 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3246,Z7288,Z3246,Z3246⟩⟩,⟨⟨Z1004,Z4594,Z1004,Z1004⟩,⟨Z1858,Z5319,Z1858,Z1858⟩,⟨(R u49 Z2530 49),(R Z6588 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3575,(R (R Z7385 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z176,Z3879,(R Z7596 u64 64),Z176⟩,⟨Z1254,(R Z4809 u8 8),Z1254,Z1254⟩,⟨Z2066,Z5658,Z2066,Z2066⟩,⟨Z2818,(R (R (R Z6930 u16 16) u70 70) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R u26 Z473 26),Z4092,(R Z7782 u30 30),(R u26 Z473 26)⟩,⟨Z1466,Z4956,Z1466,Z1466⟩,⟨(R u107 Z2234 107),Z5770,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3080 124),(R Z7169 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4474,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u88 Z1656 88),Z5216,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6242 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3322,(R (R Z7307 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u88 Z1034 88),Z4636,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1883,Z5368,Z1883,Z1883⟩,⟨(R u113 Z2602 113),(R Z6720 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3635,Z7415,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3654,(R Z7435 u30 30),(R u1 Z8 1)⟩,⟨(R Z1068 u23 23),Z4670,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1888,Z5378,Z1888,Z1888⟩,⟨(R u113 Z2614 113),Z6760,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z182,Z3884,(R (R Z7604 u30 30) u64 64),Z182⟩,⟨Z1296,(R Z4841 u8 8),Z1296,Z1296⟩,⟨Z2079,Z5665,Z2079,Z2079⟩,⟨(R u87 Z2823 87),(R Z6938 u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z496 78),Z4104,(R (R Z7795 u30 30) u64 64),(R u78 Z496 78)⟩,⟨Z1494,Z4961,Z1494,Z1494⟩,⟨(R u107 Z2239 107),Z5779,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3089 124),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4490,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u88 Z1666 88),Z5248,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6262 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3351,(R (R Z7315 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R Z7456 u30 30),(R u65 Z30 65)⟩,⟨(R u88 Z1123 88),Z4720,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1964,Z5448,Z1964,Z1964⟩,⟨(R u124 Z2669 124),Z6829,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3992 u8 8),(R Z7696 u64 64),(R u65 Z233 65)⟩,⟨(R (R u26 Z1329 26) u30 30),(R Z4861 u8 8),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨Z2096,Z5694,Z2096,Z2096⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6982 u70 70),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4220,(R Z7842 u64 64),(R u107 Z557 107)⟩,⟨(R u78 Z1559 78),Z5006,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2275 107),Z5810,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7217,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4527,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1769,Z5270,Z1769,Z1769⟩,⟨(R u49 Z2500 49),(R Z6398 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3460,(R (R Z7347 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R Z7492 u30 30),(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z4772 u8 8),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2009,Z5472,Z2009,Z2009⟩,⟨(R u113 Z2726 113),Z6863,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z331,(R Z4025 u8 8),(R Z7734 u30 30),Z331⟩,⟨Z1404,(R Z4883 u8 8),Z1404,Z1404⟩,⟨Z2177,Z5724,Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R (R Z7003 u30 30) u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z611,Z4274,Z611,Z611⟩,⟨Z1602,Z5030,Z1602,Z1602⟩,⟨(R u109 Z2316 109),Z5962,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),Z7255,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u87 Z980 87),Z4562,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1818 107),Z5294,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2519 113),Z6542,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3521,(R (R (R Z7367 u16 16) u30 30) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3831,(R Z7563 u64 64),Z141⟩,⟨(R u88 (R u87 Z1236 87) 88),(R Z4794 u8 8),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2048,Z5494,Z2048,Z2048⟩,⟨Z2783,(R (R (R Z6917 u16 16) u70 70) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u88 Z389 88),Z4062,(R Z7765 u64 64),(R u88 Z389 88)⟩,⟨(R u26 Z1427 26),Z4933,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2221 43),Z5755,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3018 43),(R (R Z7053 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z659 109),Z4348,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1618 87),Z5199,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2334 45),Z6174,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3262,(R (R Z7296 u16 16) u80 80),Z3262,Z3262⟩⟩,⟨⟨(R u88 Z1021 88),Z4605,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1866,Z5326,Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z6630,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3596,(R (R Z7393 u16 16) u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,Z7440,(R u1 Z18 1)⟩,⟨Z1077,Z4675,Z1077,Z1077⟩,⟨Z1913,Z5393,Z1913,Z1913⟩,⟨Z2628,(R (R (R Z6770 u16 16) u30 30) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z187,Z3930,(R Z7622 u64 64),Z187⟩,⟨(R Z1305 u90 90),(R Z4845 u8 8),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2084,Z5671,Z2084,Z2084⟩,⟨(R u87 Z2831 87),(R Z6948 u70 70),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z509 u90 90),Z4120,(R Z7811 u64 64),(R Z509 u90 90)⟩,⟨Z1499,Z4992,Z1499,Z1499⟩,⟨(R u43 Z2243 43),Z5790,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3093 124),(R (R Z7186 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z767,Z4495,Z767,Z767⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5253,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6274 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3372,(R (R Z7322 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R (R Z7460 u30 30) u64 64),Z35⟩,⟨(R u88 Z1134 88),(R Z4739 u8 8),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1975,Z5454,Z1975,Z1975⟩,⟨(R u124 Z2674 124),Z6842,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4004 u8 8),(R Z7702 u30 30),(R (R Z268 u8 8) u14 14)⟩,⟨Z1362,(R Z4867 u8 8),Z1362,Z1362⟩,⟨Z2101,Z5704,Z2101,Z2101⟩,⟨(R u88 Z2873 88),(R Z6990 u70 70),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z579,Z4230,Z579,Z579⟩,⟨Z1575,Z5012,Z1575,Z1575⟩,⟨(R u45 Z2299 45),Z5824,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3121 45),(R Z7226 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z906,Z4534,Z906,Z906⟩,⟨Z1774,Z5277,Z1774,Z1774⟩,⟨(R u113 Z2507 113),(R Z6500 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,(R (R (R Z7353 u16 16) u30 30) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,Z7512,(R u1 Z89 1)⟩,⟨(R u87 Z1191 87),(R Z4776 u8 8),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2021,Z5476,Z2021,Z2021⟩,⟨(R u62 Z2745 62),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z335,(R Z4030 u8 8),Z7744,Z335⟩,⟨Z1410,(R Z4889 u8 8),Z1410,Z1410⟩,⟨Z2201,Z5732,Z2201,Z2201⟩,⟨Z2946,(R (R (R Z7008 u30 30) u64 64) u70 70),Z2946,Z2946⟩⟩,⟨⟨Z615,Z4300,Z615,Z615⟩,⟨(R u87 Z1606 87),Z5037,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2321 109),(R Z6026 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3232 u64 64),(R Z7263 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z991,Z4570,Z991,Z991⟩,⟨Z1833,Z5302,Z1833,Z1833⟩,⟨(R u49 Z2523 49),Z6560,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3557,(R (R Z7373 u16 16) u80 80),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3868,Z7586,(R Z164 u8 8)⟩,⟨(R u88 Z1240 88),(R Z4802 u8 8),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2052,Z5502,Z2052,Z2052⟩,⟨Z2787,(R (R (R Z6922 u16 16) u70 70) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z437 65),Z4076,(R Z7772 u30 30),(R u65 Z437 65)⟩,⟨(R u124 Z1446 124),Z4942,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2225 43),Z5761,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7091,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u78 Z703 78),Z4355,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5207,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),Z6206,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3297 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u88 Z1027 88),Z4624,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1873,Z5358,Z1873,Z1873⟩,⟨(R u113 Z2556 113),(R Z6672 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3616,Z7401,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,Z7445,(R u65 Z22 65)⟩,⟨Z1093,Z4692,Z1093,Z1093⟩,⟨(R u109 Z1931 109),Z5407,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2652 u60 60),(R (R Z6775 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z191,(R Z3982 u8 8),(R Z7632 u64 64),Z191⟩,⟨(R u26 Z1311 26),(R Z4851 u8 8),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2088,Z5676,Z2088,Z2088⟩,⟨Z2841,(R Z6960 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u43 Z531 43),Z4196,(R Z7817 u64 64),(R u43 Z531 43)⟩,⟨Z1513,Z4996,Z1513,Z1513⟩,⟨(R u43 Z2249 43),Z5796,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3098 124),(R Z7193 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z775 u80 80),Z4510,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5259,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2482,(R (R Z6288 u16 16) u80 80),Z2482,Z2482⟩,⟨Z3384,(R (R Z7326 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,Z7474,(R u1 Z40 1)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z4743 u8 8),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1990,Z5460,Z1990,Z1990⟩,⟨(R u49 Z2694 49),(R Z6847 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,(R Z4010 u8 8),(R Z7711 u64 64),Z300⟩,⟨Z1388,(R Z4871 u8 8),Z1388,Z1388⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5711,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u88 Z2881 88),(R Z6995 u70 70),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z589,Z4238,Z589,Z589⟩,⟨Z1582,Z5016,Z1582,Z1582⟩,⟨(R u45 Z2307 45),Z5838,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3150 109),Z7242,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z933 u90 90),Z4539,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1780,Z5281,Z1780,Z1780⟩,⟨(R u113 Z2511 113),Z6506,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,(R (R Z7358 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,Z7529,(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R Z4780 u8 8),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2028,Z5482,Z2028,Z2028⟩,⟨(R u62 Z2751 62),(R Z6903 u70 70),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4035 u8 8),(R Z7753 u64 64),(R u87 Z342 87)⟩,⟨(R u26 Z1414 26),(R Z4897 u8 8),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2205,Z5738,Z2205,Z2205⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z7025 u70 70),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R u45 Z631 45),Z4326,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1610,Z5043,Z1610,Z1610⟩,⟨(R u109 Z2325 109),(R Z6062 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3237,(R Z7277 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z998,Z4586,Z998,Z998⟩,⟨Z1853,Z5316,Z1853,Z1853⟩,⟨(R u49 Z2527 49),(R Z6570 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3569,(R (R Z7379 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z172,Z3876,Z7592,Z172⟩,⟨(R u88 Z1246 88),(R Z4806 u8 8),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2060,Z5655,Z2060,Z2060⟩,⟨(R Z2810 u23 23),(R (R (R Z6927 u16 16) u70 70) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z455,Z4082,(R Z7776 u30 30),Z455⟩,⟨(R u124 Z1458 124),Z4951,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2230 107),Z5767,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3044 107),(R Z7136 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4368,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1652,Z5213,Z1652,Z1652⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6233 u16 16) u80 80),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 Z3309 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z1031,Z4632,Z1031,Z1031⟩,⟨Z1879,Z5364,Z1879,Z1879⟩,⟨(R u49 Z2576 49),(R Z6712 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3620,Z7412,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,Z7451,(R u65 Z26 65)⟩,⟨Z1105,Z4696,Z1105,Z1105⟩,⟨Z1955,Z5444,Z1955,Z1955⟩,⟨(R u124 Z2662 124),Z6789,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3988 u8 8),Z7691,(R u1 Z200 1)⟩,⟨(R u26 Z1321 26),(R Z4855 u8 8),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2092,Z5683,Z2092,Z2092⟩,⟨(R Z2861 u64 64),(R Z6965 u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4212,Z7835,(R u107 Z548 107)⟩,⟨Z1517,Z5002,Z1517,Z1517⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5802,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3102 124),Z7200,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4518,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,Z5264,Z1754,Z1754⟩,⟨(R u49 Z2490 49),Z6310,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3432,(R (R (R Z7331 u16 16) u64 64) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,Z7484,(R u1 Z45 1)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z4747 u8 8),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R Z1994 u70 70),Z5466,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2714 113),(R Z6851 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4016 u8 8),Z7728,(R (R Z323 u8 8) u23 23)⟩,⟨Z1394,(R Z4877 u8 8),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5718,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u88 Z2886 88),(R Z6999 u70 70),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z594,Z4254,Z594,Z594⟩,⟨Z1591,Z5022,Z1591,Z1591⟩,⟨(R u45 Z2312 45),Z5853,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R Z7248 u30 30),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z962 u23 23),Z4554,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u43 Z1789 43),Z5288,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),(R Z6530 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,(R (R (R Z7363 u16 16) u30 30) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,Z7544,(R u65 Z127 65)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R Z4789 u8 8),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2043,Z5488,Z2043,Z2043⟩,⟨Z2772,(R Z6910 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z346 87),(R Z4048 u8 8),Z7761,(R u87 Z346 87)⟩,⟨Z1419,Z4927,Z1419,Z1419⟩,⟨(R u43 Z2214 43),Z5746,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7033 u64 64) u70 70),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4338,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1614,Z5053,Z1614,Z1614⟩,⟨Z2329,(R Z6094 u70 70),Z2329,Z2329⟩,⟨Z3255,(R Z7289 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z1005,Z4596,Z1005,Z1005⟩,⟨Z1859,Z5320,Z1859,Z1859⟩,⟨(R u49 Z2532 49),(R Z6594 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3578,(R (R Z7386 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z177,Z3880,(R Z7599 u30 30),Z177⟩,⟨(R u26 Z1255 26),(R Z4812 u8 8),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2072 u8 8),Z5659,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2819,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R u26 Z475 26),Z4096,(R Z7783 u30 30),(R u26 Z475 26)⟩,⟨Z1477,Z4957,Z1477,Z1477⟩,⟨(R u107 Z2235 107),Z5773,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3082 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z724,Z4476,Z724,Z724⟩,⟨Z1658,Z5217,Z1658,Z1658⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6250 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3325,(R (R Z7310 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z1035,Z4648,Z1035,Z1035⟩,⟨Z1884,Z5372,Z1884,Z1884⟩,⟨(R u113 Z2603 113),(R Z6721 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3639,Z7420,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3656,Z7436,(R u1 Z11 1)⟩,⟨(R u87 Z1070 87),Z4672,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1889,Z5381,Z1889,Z1889⟩,⟨(R u113 Z2616 113),(R Z6763 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z183,Z3885,Z7608,Z183⟩,⟨(R Z1301 u90 90),(R Z4842 u8 8),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2080,Z5666,Z2080,Z2080⟩,⟨Z2827,(R Z6943 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u78 Z498 78),Z4106,(R (R Z7796 u30 30) u64 64),(R u78 Z498 78)⟩,⟨Z1496,Z4962,Z1496,Z1496⟩,⟨(R u107 Z2240 107),Z5782,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3090 124),(R (R Z7180 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4492,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u88 Z1669 88),Z5249,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨Z2435,(R (R Z6264 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3352,(R (R Z7316 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R Z7457 u30 30),(R u65 Z31 65)⟩,⟨Z1126,(R Z4734 u8 8),Z1126,Z1126⟩,⟨Z1967,Z5449,Z1967,Z1967⟩,⟨Z2670,Z6834,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z237 65),(R Z4001 u8 8),(R Z7697 u30 30),(R u65 Z237 65)⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z4862 u8 8),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2098,Z5697,Z2098,Z2098⟩,⟨Z2867,(R Z6985 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z558 107),Z4222,(R Z7845 u64 64),(R u107 Z558 107)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5007,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5813,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7218 u30 30),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4528,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,Z5271,Z1770,Z1770⟩,⟨(R u49 Z2502 49),(R Z6448 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3462,(R (R Z7349 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,Z7494,(R u65 Z70 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z4773 u8 8),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2017,Z5473,Z2017,Z2017⟩,⟨Z2731,Z6869,Z2731,Z2731⟩⟩,⟨⟨(R u87 Z332 87),(R Z4026 u8 8),(R Z7737 u30 30),(R u87 Z332 87)⟩,⟨Z1407,(R Z4884 u8 8),Z1407,Z1407⟩,⟨Z2178,Z5726,Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R (R Z7004 u30 30) u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4284,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u87 Z1603 87),Z5032,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2317 109),(R (R Z5966 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,(R Z7256 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z982,Z4564,Z982,Z982⟩,⟨(R u107 Z1819 107),Z5297,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2520 113),Z6550,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3525,(R (R (R Z7368 u16 16) u30 30) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z149,Z3854,Z7578,Z149⟩,⟨(R u88 (R u87 Z1237 87) 88),(R Z4795 u8 8),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2049,Z5495,Z2049,Z2049⟩,⟨(R Z2784 u126 126),(R (R (R Z6918 u16 16) u70 70) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u88 Z398 88),Z4063,(R Z7767 u64 64),(R u88 Z398 88)⟩,⟨Z1430,Z4937,Z1430,Z1430⟩,⟨(R u43 Z2222 43),Z5756,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7064 u16 16) u80 80),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4350,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1621,Z5202,Z1621,Z1621⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6178,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3263,(R (R Z7297 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u88 Z1022 88),Z4607,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1867,Z5352,Z1867,Z1867⟩,⟨(R u113 Z2553 113),Z6638,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,Z7442,(R u65 Z19 65)⟩,⟨(R u87 Z1082 87),Z4676,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1918 109),Z5397,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2647,(R (R Z6771 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z188,(R Z3974 u8 8),Z7627,Z188⟩,⟨Z1306,(R Z4848 u8 8),Z1306,Z1306⟩,⟨Z2085,Z5672,Z2085,Z2085⟩,⟨(R u87 Z2833 87),(R Z6949 u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z512,Z4190,Z7812,Z512⟩,⟨Z1500,Z4993,Z1500,Z1500⟩,⟨(R u43 Z2244 43),Z5791,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3094 124),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4496,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5254,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6278 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3373,(R (R (R Z7323 u16 16) u30 30) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,Z7464,(R u1 Z36 1)⟩,⟨(R u88 Z1136 88),(R Z4740 u8 8),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1981,Z5455,Z1981,Z1981⟩,⟨Z2677,Z6844,Z2677,Z2677⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4006 u8 8),(R Z7703 u30 30),(R (R Z269 u8 8) u14 14)⟩,⟨Z1371,(R Z4868 u8 8),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5708,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2875 88),(R (R Z6991 u64 64) u70 70),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z586 u16 16),Z4232,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1576,Z5013,Z1576,Z1576⟩,⟨(R u45 Z2300 45),Z5827,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3143 109),Z7238,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z930 u90 90),Z4536,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1775,Z5278,Z1775,Z1775⟩,⟨(R u113 Z2508 113),Z6501,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,(R (R Z7354 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,Z7517,(R u1 Z91 1)⟩,⟨(R u87 Z1193 87),(R Z4777 u8 8),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2023,Z5477,Z2023,Z2023⟩,⟨(R u62 Z2748 62),(R Z6891 u70 70),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4031 u8 8),(R Z7747 u64 64),(R u87 Z336 87)⟩,⟨Z1411,(R Z4890 u8 8),Z1411,Z1411⟩,⟨Z2202,Z5733,Z2202,Z2202⟩,⟨(R u62 Z2952 62),(R Z7012 u70 70),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z616 u80 80),Z4312,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u87 Z1607 87),Z5038,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2322 109),(R Z6034 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),(R (R Z7264 u30 30) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z992,Z4572,Z992,Z992⟩,⟨Z1837,Z5303,Z1837,Z1837⟩,⟨(R u49 Z2524 49),Z6562,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3563,(R (R Z7374 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z165,Z3873,(R Z7587 u64 64),Z165⟩,⟨(R u88 Z1243 88),(R Z4803 u8 8),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2054,Z5505,Z2054,Z2054⟩,⟨Z2790,(R (R (R (R Z6923 u16 16) u30 30) u70 70) u80 80),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z440 65),Z4077,(R Z7773 u30 30),(R u65 Z440 65)⟩,⟨Z1447,Z4946,Z1447,Z1447⟩,⟨(R u107 Z2226 107),Z5762,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3037 107),Z7097,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z716 78),Z4356,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5210,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6214,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3299,(R (R Z7301 u16 16) u80 80),Z3299,Z3299⟩⟩,⟨⟨(R u88 Z1028 88),Z4626,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1875,Z5359,Z1875,Z1875⟩,⟨(R u113 Z2557 113),Z6694,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3617,(R Z7402 u30 30),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,Z7447,(R u65 Z23 65)⟩,⟨Z1095,Z4693,Z1095,Z1095⟩,⟨(R u109 Z1936 109),Z5408,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2653 u60 60),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z192,(R Z3983 u8 8),(R Z7688 u30 30),Z192⟩,⟨(R u26 Z1315 26),(R Z4852 u8 8),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2089,Z5679,Z2089,Z2089⟩,⟨Z2843,(R Z6961 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z542 107),Z4206,(R Z7822 u64 64),(R u107 Z542 107)⟩,⟨Z1514,Z4997,Z1514,Z1514⟩,⟨(R u43 Z2251 43),Z5797,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3099 124),Z7194,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z776,Z4512,Z776,Z776⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5260,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2483 u80 80),(R (R (R Z6290 u16 16) u64 64) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3385,(R (R Z7327 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R Z7478 u64 64),(R u1 Z41 1)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z4744 u8 8),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R Z1991 u70 70),Z5463,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2708 113),(R Z6848 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z315,(R Z4011 u8 8),Z7714,Z315⟩,⟨Z1389,(R Z4872 u8 8),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5712,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u88 Z2882 88),(R Z6996 u70 70),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z590 u16 16),Z4240,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1584,Z5017,Z1584,Z1584⟩,⟨(R u45 Z2309 45),Z5839,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3151 109),Z7244,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z934 u90 90),Z4540,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1781,Z5284,Z1781,Z1781⟩,⟨(R u113 Z2512 113),Z6514,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,(R (R Z7360 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R Z7530 u64 64),(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1229 87) 88),(R Z4783 u8 8),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2029,Z5483,Z2029,Z2029⟩,⟨(R u62 Z2754 62),(R Z6906 u70 70),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4036 u8 8),Z7754,(R u87 Z343 87)⟩,⟨(R u26 Z1415 26),(R Z4900 u8 8),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2206,Z5739,Z2206,Z2206⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R Z7026 u64 64) u70 70),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u45 Z633 45),Z4328,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1611,Z5046,Z1611,Z1611⟩,⟨(R u109 Z2326 109),(R Z6074 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3239,(R Z7282 u64 64),Z3239,Z3239⟩⟩,⟨⟨Z999,Z4588,Z999,Z999⟩,⟨Z1856,Z5317,Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R Z6585 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3570,(R (R Z7383 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z174,Z3877,Z7593,Z174⟩,⟨(R u88 Z1247 88),(R Z4807 u8 8),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2061,Z5656,Z2061,Z2061⟩,⟨Z2815,(R (R (R Z6928 u16 16) u70 70) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z459,Z4084,(R Z7777 u30 30),Z459⟩,⟨(R u124 Z1459 124),Z4954,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2232 107),Z5768,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),(R (R Z7144 u30 30) u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4470,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u88 Z1653 88),Z5214,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6234 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3314 u126 126),(R (R Z7305 u16 16) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u88 Z1032 88),Z4633,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1880,Z5365,Z1880,Z1880⟩,⟨(R u49 Z2579 49),(R Z6714 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3632,Z7413,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R Z7452 u64 64),(R u65 Z27 65)⟩,⟨Z1114,Z4706,Z1114,Z1114⟩,⟨Z1956,Z5445,Z1956,Z1956⟩,⟨(R u124 Z2663 124),Z6795,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3989 u8 8),Z7692,(R u1 Z201 1)⟩,⟨(R u26 Z1322 26),(R Z4858 u8 8),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2093,Z5686,Z2093,Z2093⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6968 u70 70),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4214,(R Z7836 u64 64),(R u107 Z551 107)⟩,⟨Z1518,Z5003,Z1518,Z1518⟩,⟨(R u107 Z2272 107),Z5803,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3103 124),(R Z7201 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4520,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z5267,Z1755,Z1755⟩,⟨(R u49 Z2491 49),Z6342,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3433,(R (R Z7343 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R Z7485 u64 64),(R u65 Z63 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z4750 u8 8),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R Z1995 u70 70),Z5467,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2718 113),(R (R Z6855 u30 30) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z328,(R Z4019 u8 8),(R Z7729 u64 64),Z328⟩,⟨Z1395,(R Z4878 u8 8),Z1395,Z1395⟩,⟨Z2155,Z5719,Z2155,Z2155⟩,⟨Z2887,(R (R Z7000 u64 64) u70 70),Z2887,Z2887⟩⟩,⟨⟨Z599,Z4256,Z599,Z599⟩,⟨Z1599,Z5024,Z1599,Z1599⟩,⟨(R u109 Z2313 109),Z5856,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),Z7249,(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u87 Z967 87),Z4556,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u43 Z1792 43),Z5291,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2516 113),(R Z6532 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,(R (R (R Z7364 u16 16) u30 30) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,Z7552,(R u65 Z128 65)⟩,⟨(R u88 (R u87 Z1233 87) 88),(R Z4791 u8 8),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2044,Z5489,Z2044,Z2044⟩,⟨Z2779,(R Z6913 u70 70),Z2779,Z2779⟩⟩,⟨⟨Z348,Z4054,(R Z7762 u64 64),Z348⟩,⟨Z1421,Z4928,Z1421,Z1421⟩,⟨(R u43 Z2216 43),Z5749,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2999,(R Z7034 u70 70),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4340,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1615 87),Z5193,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2330 45),(R (R Z6098 u64 64) u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3258,(R Z7292 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z1009,Z4600,Z1009,Z1009⟩,⟨Z1861,Z5321,Z1861,Z1861⟩,⟨(R u113 Z2549 113),Z6622,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3589,(R (R Z7388 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z178,Z3881,(R Z7600 u30 30),Z178⟩,⟨Z1280,(R Z4838 u8 8),Z1280,Z1280⟩,⟨Z2076,Z5662,Z2076,Z2076⟩,⟨(R u87 Z2820 87),(R Z6935 u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u26 Z479 26),Z4098,(R (R Z7786 u30 30) u64 64),(R u26 Z479 26)⟩,⟨(R Z1489 u30 30),Z4958,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2236 107),Z5774,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3083 124),(R (R Z7175 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z738,Z4484,Z738,Z738⟩,⟨(R u88 Z1660 88),Z5218,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z6257 u16 16) u30 30) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3328,(R (R (R Z7311 u16 16) u30 30) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z1039,Z4652,Z1039,Z1039⟩,⟨Z1885,Z5374,Z1885,Z1885⟩,⟨(R u113 Z2604 113),(R (R Z6722 u30 30) u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3641,Z7421,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3658,Z7438,(R u1 Z14 1)⟩,⟨(R u87 Z1071 87),Z4673,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1890,Z5385,Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R (R Z6766 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z184,Z3886,Z7612,Z184⟩,⟨(R Z1302 u90 90),(R Z4843 u8 8),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2082,Z5667,Z2082,Z2082⟩,⟨(R u87 Z2828 87),(R Z6944 u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z500,Z4108,(R Z7807 u64 64),Z500⟩,⟨Z1497,Z4965,Z1497,Z1497⟩,⟨(R u107 Z2241 107),Z5785,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3091 124),(R (R Z7182 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z750,Z4493,Z750,Z750⟩,⟨(R Z1674 u80 80),Z5250,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R Z2456 u64 64),(R (R Z6266 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3357,(R (R (R Z7319 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R Z7458 u30 30),(R u65 Z32 65)⟩,⟨Z1130,(R Z4735 u8 8),Z1130,Z1130⟩,⟨Z1970,Z5450,Z1970,Z1970⟩,⟨(R u124 Z2671 124),Z6835,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4002 u8 8),(R Z7700 u30 30),(R u65 Z239 65)⟩,⟨(R (R u26 Z1333 26) u30 30),(R Z4863 u8 8),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨Z2099,Z5698,Z2099,Z2099⟩,⟨(R u88 Z2870 88),(R Z6987 u70 70),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z559,Z4224,(R Z7850 u64 64),Z559⟩,⟨Z1572,Z5008,Z1572,Z1572⟩,⟨(R u107 Z2277 107),Z5817,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7220,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z883,Z4530,Z883,Z883⟩,⟨Z1771,Z5273,Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z6494,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,(R (R Z7351 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,Z7495,(R u65 Z71 65)⟩,⟨(R u87 Z1187 87),(R Z4774 u8 8),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2018,Z5474,Z2018,Z2018⟩,⟨Z2734,Z6874,Z2734,Z2734⟩⟩,⟨⟨Z333,(R Z4027 u8 8),(R Z7739 u30 30),Z333⟩,⟨Z1408,(R Z4885 u8 8),Z1408,Z1408⟩,⟨Z2180,Z5727,Z2180,Z2180⟩,⟨(R u113 Z2937 113),(R (R Z7005 u30 30) u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4292,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1604,Z5035,Z1604,Z1604⟩,⟨(R u109 Z2318 109),Z5986,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3224,(R Z7257 u30 30),Z3224,Z3224⟩⟩,⟨⟨Z986,Z4566,Z986,Z986⟩,⟨(R u107 Z1827 107),Z5298,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),Z6553,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3528,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z161,Z3861,(R Z7579 u30 30),Z161⟩,⟨(R u88 Z1238 88),(R Z4798 u8 8),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2050,Z5498,Z2050,Z2050⟩,⟨(R Z2785 u126 126),(R (R (R Z6919 u16 16) u70 70) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4064,(R Z7768 u64 64),(R (R Z401 u70 70) u80 80)⟩,⟨Z1444,Z4940,Z1444,Z1444⟩,⟨(R u43 Z2223 43),Z5757,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7072,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u109 Z663 109),Z4352,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1625,Z5203,Z1625,Z1625⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6194,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u124 Z3295 124),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z1025,Z4608,Z1025,Z1025⟩,⟨Z1869,Z5353,Z1869,Z1869⟩,⟨(R u113 Z2554 113),(R Z6650 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3614,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z7443 u64 64),(R u65 Z20 65)⟩,⟨(R u87 Z1083 87),Z4680,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1924 109),Z5403,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2649 u60 60),(R (R Z6773 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z189,(R Z3975 u8 8),Z7628,Z189⟩,⟨(R u26 Z1309 26),(R Z4849 u8 8),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2086,Z5673,Z2086,Z2086⟩,⟨Z2834,(R (R Z6950 u30 30) u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z519 43),Z4192,Z7813,(R u43 Z519 43)⟩,⟨Z1501,Z4994,Z1501,Z1501⟩,⟨(R u43 Z2246 43),Z5792,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3096 124),Z7191,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4498,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5257,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6280 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3375,(R (R Z7324 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R Z7467 u64 64),(R u1 Z37 1)⟩,⟨Z1139,(R Z4741 u8 8),Z1139,Z1139⟩,⟨Z1983,Z5458,Z1983,Z1983⟩,⟨(R u49 Z2682 49),Z6845,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4007 u8 8),(R (R Z7704 u30 30) u64 64),(R Z270 u8 8)⟩,⟨Z1383,(R Z4869 u8 8),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5709,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2877,(R (R Z6992 u30 30) u70 70),Z2877,Z2877⟩⟩,⟨⟨(R Z587 u16 16),Z4234,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1578,Z5014,Z1578,Z1578⟩,⟨(R u45 Z2301 45),Z5828,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3145 109),(R Z7239 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z931 u90 90),Z4537,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1778,Z5279,Z1778,Z1778⟩,⟨(R u113 Z2509 113),Z6502,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,(R (R Z7356 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,Z7525,(R u1 Z100 1)⟩,⟨(R u87 Z1194 87),(R Z4778 u8 8),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2025,Z5480,Z2025,Z2025⟩,⟨(R u62 Z2749 62),(R (R Z6892 u30 30) u70 70),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4032 u8 8),Z7749,(R u87 Z340 87)⟩,⟨Z1412,(R Z4893 u8 8),Z1412,Z1412⟩,⟨Z2203,Z5734,Z2203,Z2203⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7020 u70 70),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R Z617 u80 80),Z4322,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1608,Z5041,Z1608,Z1608⟩,⟨(R u109 Z2323 109),(R (R (R Z6038 u16 16) u70 70) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),(R Z7271 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z993,Z4574,Z993,Z993⟩,⟨Z1849,Z5309,Z1849,Z1849⟩,⟨(R u49 Z2525 49),(R Z6568 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3564,(R (R Z7375 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3874,(R Z7588 u30 30),(R Z166 u8 8)⟩,⟨(R u88 Z1244 88),(R Z4804 u8 8),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2055,Z5653,Z2055,Z2055⟩,⟨Z2793,(R (R (R Z6925 u16 16) u70 70) u80 80),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z446 65),Z4078,(R Z7774 u30 30),(R u65 Z446 65)⟩,⟨(R u124 Z1448 124),Z4947,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2228 107),Z5763,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),(R Z7098 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4365,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5211,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2360 109),Z6218,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3307 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z1029,Z4628,Z1029,Z1029⟩,⟨Z1876,Z5362,Z1876,Z1876⟩,⟨(R u113 Z2558 113),(R Z6698 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3618,Z7405,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,Z7449,(R u65 Z24 65)⟩,⟨Z1101,Z4694,Z1101,Z1101⟩,⟨Z1939,Z5414,Z1939,Z1939⟩,⟨(R Z2654 u60 60),Z6782,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z193,(R Z3984 u8 8),Z7689,Z193⟩,⟨(R u26 Z1316 26),(R Z4853 u8 8),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2090,Z5680,Z2090,Z2090⟩,⟨Z2846,(R (R Z6962 u30 30) u70 70),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z545 107),Z4208,Z7828,(R u107 Z545 107)⟩,⟨Z1515,Z4998,Z1515,Z1515⟩,⟨(R u107 Z2269 107),Z5798,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3100 124),Z7196,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4514,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,Z5262,Z1731,Z1731⟩,⟨(R Z2484 u80 80),(R (R (R Z6292 u16 16) u64 64) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3388,(R (R Z7328 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,Z7479,(R u1 Z42 1)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z4745 u8 8),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R Z1992 u70 70),Z5464,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2712 113),(R Z6849 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z318,(R Z4012 u8 8),Z7719,Z318⟩,⟨Z1390,(R Z4875 u8 8),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5713,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u88 Z2884 88),(R Z6997 u70 70),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z591 u16 16),Z4250,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1585,Z5020,Z1585,Z1585⟩,⟨(R u45 Z2310 45),Z5842,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3153 u126 126),Z7246,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z959 u23 23),Z4550,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1782,Z5286,Z1782,Z1782⟩,⟨(R u113 Z2513 113),Z6518,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3500,(R (R (R Z7361 u16 16) u64 64) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R Z7531 u30 30),(R u65 Z118 65)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R Z4784 u8 8),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2032,Z5484,Z2032,Z2032⟩,⟨Z2757,(R Z6907 u70 70),Z2757,Z2757⟩⟩,⟨⟨Z344,(R Z4046 u8 8),(R Z7758 u64 64),Z344⟩,⟨(R u26 Z1416 26),Z4921,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2212 43),Z5742,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z2975 124),(R Z7031 u70 70),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4330,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1612 87),Z5047,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2327 109),(R Z6078 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3241,(R Z7286 u64 64),Z3241,Z3241⟩⟩,⟨⟨Z1003,Z4592,Z1003,Z1003⟩,⟨Z1857,Z5318,Z1857,Z1857⟩,⟨(R u49 Z2529 49),(R Z6586 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3572,(R (R Z7384 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z175,Z3878,Z7595,Z175⟩,⟨(R u88 Z1253 88),(R Z4808 u8 8),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2063,Z5657,Z2063,Z2063⟩,⟨(R u87 Z2817 87),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u26 Z469 26),Z4088,(R Z7778 u30 30),(R u26 Z469 26)⟩,⟨(R Z1460 u90 90),Z4955,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2233 107),Z5769,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3079 124),(R Z7162 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4472,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1655,Z5215,Z1655,Z1655⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6238 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3317,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u88 Z1033 88),Z4635,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1882,Z5367,Z1882,Z1882⟩,⟨(R u49 Z2588 49),(R (R (R Z6715 u16 16) u70 70) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3633,(R Z7414 u30 30),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,(R Z7453 u30 30),(R u65 Z28 65)⟩,⟨(R (R Z1117 u24 24) u30 30),Z4708,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z1959,Z5446,Z1959,Z1959⟩,⟨(R u124 Z2665 124),Z6808,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3990 u8 8),Z7693,(R u1 Z206 1)⟩,⟨(R u26 Z1323 26),(R Z4859 u8 8),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2094,Z5687,Z2094,Z2094⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6969 u70 70),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4216,(R Z7839 u64 64),(R u107 Z554 107)⟩,⟨(R u78 Z1548 78),Z5004,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2273 107),Z5806,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3104 124),Z7205,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4524,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z5268,Z1756,Z1756⟩,⟨(R u49 Z2495 49),(R Z6346 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3434,(R (R (R Z7344 u16 16) u30 30) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R Z7488 u64 64),(R u65 Z64 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z4768 u8 8),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1996,Z5468,Z1996,Z1996⟩,⟨(R u113 Z2719 113),Z6861,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4020 u8 8),(R Z7732 u64 64),(R u87 Z329 87)⟩,⟨Z1400,(R Z4879 u8 8),Z1400,Z1400⟩,⟨Z2175,Z5720,Z2175,Z2175⟩,⟨(R u49 Z2902 49),(R (R Z7001 u30 30) u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z605,Z4270,Z605,Z605⟩,⟨(R u87 Z1600 87),Z5025,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2314 109),Z5859,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),Z7251,(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨Z970,Z4558,Z970,Z970⟩,⟨(R u43 Z1801 43),Z5292,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2517 113),(R Z6534 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3517,(R (R (R Z7365 u16 16) u30 30) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,Z7553,(R u65 Z130 65)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z4792 u8 8),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2046,Z5490,Z2046,Z2046⟩,⟨(R Z2781 u126 126),(R Z6915 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u88 Z385 88),Z4056,Z7763,(R u88 Z385 88)⟩,⟨(R u26 Z1424 26),Z4929,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2217 43),Z5753,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3011 43),(R (R Z7036 u64 64) u70 70),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4344,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1616 87),Z5197,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2331 45),(R (R Z6100 u64 64) u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3260,(R (R Z7293 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R u88 Z1016 88),Z4602,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1862,Z5322,Z1862,Z1862⟩,⟨(R u113 Z2550 113),(R Z6626 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3591,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z180,Z3882,(R Z7601 u30 30),Z180⟩,⟨Z1292,(R Z4839 u8 8),Z1292,Z1292⟩,⟨Z2077,Z5663,Z2077,Z2077⟩,⟨Z2821,(R Z6936 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u78 Z486 78),Z4100,(R (R Z7790 u30 30) u64 64),(R u78 Z486 78)⟩,⟨(R Z1490 u30 30),Z4959,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2237 107),Z5775,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3085 124),(R (R Z7177 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4486,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u88 Z1662 88),Z5221,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z6258 u16 16) u30 30) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3337,(R (R Z7312 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z1042,Z4656,Z1042,Z1042⟩,⟨Z1886,Z5376,Z1886,Z1886⟩,⟨(R u113 Z2605 113),(R Z6729 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3652,(R Z7422 u64 64),Z3652,Z3652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36574 ok36574)
