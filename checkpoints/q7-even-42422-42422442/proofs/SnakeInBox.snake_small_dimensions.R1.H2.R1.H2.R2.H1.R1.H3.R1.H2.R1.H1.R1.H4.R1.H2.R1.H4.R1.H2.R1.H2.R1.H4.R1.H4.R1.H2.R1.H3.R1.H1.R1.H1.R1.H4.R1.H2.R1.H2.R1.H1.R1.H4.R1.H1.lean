import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s37255 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408159) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 116558836432926) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 950363986120392742) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 12349489202) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315234853) (lf 123159127523406) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035271) (lf 6272631650169745866760) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 8781587017975575740452) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124972175) (lf 13087719478) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 7527136372163099492404) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 8707610877302113878028) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449976937) (lf 9002866888664269963312) (lf 7449976937) (lf 7449976937))) (node (node (lf 954862087250813074) (lf 8264852992934283558928) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076626847213796245654) (lf 116010825875464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 96766955749396) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980599027))) (node (node (node (lf 1597579) (lf 3260715) (lf 1597579) (lf 1597579)) (node (lf 3691323431) (lf 102266124582956) (lf 3691323431) (lf 3691323431)) (node (lf 1613893) (lf 855781791305809970) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 129755123646526) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1006739467) (lf 3359083) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693907596) (lf 6863008537417445982238) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8560262142083443753096) (lf 7010555456314998652936) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108541542600) (lf 7010564480006927826982) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 26939175837705) (lf 15033720928) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929061900174174208146) (lf 9298023804341949300790) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436465225) (lf 9002803818478277361676) (lf 5436465225) (lf 5436465225)) (node (lf 7852679219) (lf 936849889508851762) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159239) (lf 9297996761853464100880) (lf 12282159239) (lf 12282159239)) (node (lf 3959840795) (lf 1071972719187050508) (lf 3959840795) (lf 3959840795)) (node (lf 1728663) (lf 8707655917696434176020) (lf 1728663) (lf 1728663)) (lf 16980549853))) (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 138550545711156) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 1062965523690389572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 134156391448686) (lf 1892547) (lf 1892547))) (node (node (lf 42334217707533) (lf 3408249) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228210703) (lf 900818886352863272) (lf 4228210703) (lf 4228210703)) (node (lf 100344827939109294114947140) (lf 9003056017858387312648) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 828759099868315690) (lf 16040943787) (lf 16040943787))) (node (node (lf 792713258540826760) (lf 123158389325864) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702322573461) (lf 9298113878533520130106) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912858316945) (lf 91268994875406) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104664576213) (lf 1062977067757174888) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 972861642219094152) (lf 102264782405656) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389140539) (lf 950356288330924052) (lf 8389140539) (lf 8389140539)) (node (lf 14564368585) (lf 127554355527716) (lf 14564368585) (lf 14564368585)) (lf 3187075))) (node (node (node (lf 4765048839) (lf 3490121) (lf 4765048839) (lf 4765048839)) (node (lf 26941055131685) (lf 109964048269376) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 8559919828922833928200) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 7674638258362913259556) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046280383705464964) (lf 107212047712272) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477585) (lf 1135017065582231592) (lf 4362477585) (lf 4362477585)) (node (lf 121509793800333) (lf 107761535320076) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 9003056036550084984874) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46730922074117) (lf 9297843639466133225488) (lf 46730922074117) (lf 46730922074117)) (node (lf 11437512784544503480342) (lf 9298086864632337252424) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728707) (lf 828759097989267470) (lf 1728707) (lf 1728707)) (node (lf 2023667) (lf 9003074071839315427408) (lf 2023667) (lf 2023667))) (node (node (lf 10551960965571011592206) (lf 9297996766251510611992) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 14161674320) (lf 4362592311) (lf 4362592311)) (node (lf 104576584825608356753915930) (lf 104465013653546) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293453)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 12080021544) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223028272) (lf 1062965521677123622) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 129754318340146) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187370119) (lf 3318163) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390292621) (lf 138553498501216) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 8707601867903835865096) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 8781713118765142343716) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600770206283894702214) (lf 12886237248) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92487031319405306755432466) (lf 9298059832039456702516) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532717199) (lf 7674611223571009454092) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449944113) (lf 9002893910262034235440) (lf 7449944113) (lf 7449944113))) (node (node (lf 2080579607) (lf 918813493921382416) (lf 2080579607) (lf 2080579607)) (node (lf 101717107974297) (lf 1062965519663857672) (lf 101717107974297) (lf 101717107974297)) (node (lf 729111) (lf 114359142055956) (lf 729111) (lf 729111)) (lf 2056427))) (node (node (node (lf 1089541) (lf 3162419) (lf 1089541) (lf 1089541)) (node (lf 126456052375714) (lf 113261241024556) (lf 126456052375714) (lf 126456052375714)) (node (lf 97926681115941660810297348) (lf 1071972721737187378) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101272273) (lf 127556503011396) (lf 15101272273) (lf 15101272273))) (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 4228259883) (lf 8264961087021922041886) (lf 4228259883) (lf 4228259883)) (node (lf 13893214411) (lf 8707655911099364409352) (lf 13893214411) (lf 13893214411)) (node (lf 15638233288) (lf 1044936279760633894) (lf 15638233288) (lf 15638233288))) (node (node (lf 10035389090457605750796) (lf 16912769148) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3557187605) (lf 9298167919530025418806) (lf 3557187605) (lf 3557187605)) (node (lf 5436465169) (lf 1062950676525318156) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 8707718984583891894322) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261056275853262868) (lf 7527172381168909221904) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015911211163) (lf 950349690858405902) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108004269683425430) (lf 1098979474081218580) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 2056431))) (node (node (node (lf 11074117765) (lf 3506497) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331929608) (lf 112162400469046) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8412670172895966150788) (lf 1071972723750453328) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 7674593222366639472676) (lf 1925283) (lf 1925283))) (node (node (lf 9887797121270329483274) (lf 3506553) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7449600039) (lf 837769590141796392) (lf 7449600039) (lf 7449600039)) (node (lf 100344827939109294114897932) (lf 828740406157099020) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 8560081977201117233194) (lf 1941613) (lf 1941613))) (node (node (lf 936845489248256136) (lf 864793393975787578) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702322458773) (lf 8265042170506912530496) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 104463134605326) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664461493) (lf 8781587032269226901566) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 972878684850651272) (lf 113259898847256) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362510381) (lf 1062965520469164052) (lf 4362510381) (lf 4362510381)) (node (lf 14564270233) (lf 96768163708966) (lf 14564270233) (lf 14564270233)) (lf 3285391))) (node (node (node (lf 13355786375) (lf 3359055) (lf 13355786375) (lf 13355786375)) (node (lf 3020251173) (lf 123158187999296) (lf 3020251173) (lf 3020251173)) (node (lf 44535120437257) (lf 6493920521460625080328) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 9002803831672416895012) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 13087473688) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 1135030259721961512) (lf 3288703017) (lf 3288703017)) (node (lf 8117504253868195217548) (lf 130851279847436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598572) (lf 8707664940288851722288) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10182981059645284720658) (lf 98965710602256) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 135802102669491) (lf 8265096220299510841420) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 8560081961807954444302) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 9003083094431732973676) (lf 16577781943) (lf 16577781943))) (node (node (lf 86441664369572064459407374) (lf 9298086838244058185752) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148511) (lf 16376291444) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810587) (lf 129753781469226) (lf 1810587) (lf 1810587)) (lf 3490065)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 13422362664) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953526449) (lf 116010826203184) (lf 12953526449) (lf 12953526449)) (node (lf 16980353229) (lf 13960151120) (lf 16980353229) (lf 16980353229))) (node (node (lf 110511187435657) (lf 3473761) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125901) (lf 900806791724859422) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668971721) (lf 828753600028393480) (lf 128107668971721) (lf 128107668971721)) (node (lf 860263) (lf 8560054953404329705510) (lf 860263) (lf 860263))) (node (node (lf 927828394254614662) (lf 13691543628) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 102816485367955) (lf 8265096207105371308084) (lf 102816485367955) (lf 102816485367955)) (node (lf 1071971074416656526) (lf 9002776796880513089548) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7315529777) (lf 9002947953457562779696) (lf 7315529777) (lf 7315529777))) (node (node (lf 10268893331) (lf 7379508356586416799760) (lf 10268893331) (lf 10268893331)) (node (lf 864792845495992472) (lf 14161117196) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 974871) (lf 6493992585651732906004) (lf 974871) (lf 974871)) (lf 2072701))) (node (node (node (lf 4630585349) (lf 3359031) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 100067638165556) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713432342661) (lf 127557510299752) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 129756331606096) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 3288653839) (lf 7822338308443889827870) (lf 3288653839) (lf 3288653839)) (node (lf 15772246155) (lf 8707664918298619166728) (lf 15772246155) (lf 15772246155)) (node (lf 7449960491) (lf 8707745999584586399782) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697059469) (lf 98966985670696) (lf 114908697059469) (lf 114908697059469)) (node (lf 7852171301) (lf 9298023806540972556346) (lf 7852171301) (lf 7852171301)) (node (lf 53331750395921) (lf 8707800028486463782924) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566579) (lf 1044939579503476798) (lf 8389566579) (lf 8389566579))) (node (node (lf 84122774184073) (lf 9298086833846011674640) (lf 84122774184073) (lf 84122774184073)) (node (lf 855786745484361882) (lf 950363984509779982) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973385241) (lf 91270471270436) (lf 5973385241) (lf 5973385241)) (lf 1958079))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431499) (lf 138550679928886) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893181639) (lf 1071986467847127148) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 9002758795676143108132) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787531) (lf 3375485) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567661961230) (lf 954865381221548072) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 130305886871693) (lf 6272559594774731063308) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389500973) (lf 8707664936990316838954) (lf 8389500973) (lf 8389500973))) (node (node (lf 10134659219) (lf 918841539252813888) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 7822347334334842257472) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008921229322191048) (lf 130851414065166) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1135041812513980596) (lf 8707800059272789360708) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3959676955) (lf 711652306692849688) (lf 3959676955) (lf 3959676955)) (node (lf 1423172670513905708) (lf 14161330214) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 778315) (lf 114360350015526) (lf 778315) (lf 778315)) (lf 3514795))) (node (node (node (lf 11208417415) (lf 3539279) (lf 11208417415) (lf 11208417415)) (node (lf 7315234859) (lf 116561655005256) (lf 7315234859) (lf 7315234859)) (node (lf 99135164195684672269221896) (lf 96766150443016) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 1044936279626416164) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789794827) (lf 327715) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362477609) (lf 8264961099116549947444) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898083468) (lf 828752500785184780) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413527748780) (lf 1044936280431722544) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117108257235091) (lf 109960827043856) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 9298167936022699835476) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771141) (lf 8707745986390446866446) (lf 134704738771141) (lf 134704738771141)) (lf 1693418338862825560)) (node (node (lf 104464276177038) (lf 94568603549726) (lf 104464276177038) (lf 104464276177038)) (node (lf 106115691405471) (lf 116010826104868) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 12349472816) (lf 2056395) (lf 2056395)) (lf 3293461)))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 15033172008) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 614467) (lf 1062965522348212272) (lf 614467) (lf 614467)) (node (lf 778271) (lf 16376070260) (lf 778271) (lf 778271))) (node (node (lf 900803497552822404) (lf 3195235) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739076749) (lf 1134993975837786142) (lf 130303739076749) (lf 130303739076749)) (node (lf 7969930299079227113608) (lf 9002758780282980319240) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 860233) (lf 7674638259462424887334) (lf 860233) (lf 860233))) (node (node (lf 44531361898509) (lf 14227767331) (lf 44531361898509) (lf 44531361898509)) (node (lf 133602945163411) (lf 8264979114614571089974) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523156041) (lf 7674638245168773726220) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657385143260282928) (lf 8781713125362212110384) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10671546515) (lf 7379535378184181071888) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 116010825908236) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 9002749779680795328532) (lf 2023641) (lf 2023641)) (lf 16980599029))) (node (node (node (lf 2483200005) (lf 3244349) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128487) (lf 112162266251316) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377247941) (lf 950373883335802942) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 130857453863016) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449485327) (lf 9298167906335885885470) (lf 7449485327) (lf 7449485327)) (node (lf 59928820162629) (lf 8707745983091911983112) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 8781695105466144456742) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316510998665) (lf 109964249595944) (lf 97316510998665) (lf 97316510998665)) (node (lf 101716973740181) (lf 8265060181606887161914) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436416017) (lf 9003056020057410568204) (lf 5436416017) (lf 5436416017)) (node (lf 7852433461) (lf 1044949475108126800) (lf 7852433461) (lf 7852433461))) (node (node (lf 119307280490633) (lf 10200875032) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126002723126591642) (lf 1098994317085540366) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 729161) (lf 12349374500) (lf 729161) (lf 729161)) (lf 1843393))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 1053936882281627786) (lf 113262180548666) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893165191) (lf 76974940848136) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 8707628904894762926116) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 401453) (lf 954868679756480552) (lf 401453) (lf 401453)) (node (lf 130306960662733) (lf 93467883945996) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127639757) (lf 9002866885365735079978) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013756563) (lf 954873085252239432) (lf 12013756563) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 7600977402648716738632) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 696403) (lf 8707601871202370748430) (lf 696403) (lf 696403)) (node (lf 2023543) (lf 8707908152260916215888) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 9297969744653746339864) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 1728696) (lf 1564735) (lf 1564735)) (node (lf 679963) (lf 134151559610406) (lf 679963) (lf 679963)) (lf 3326217))) (node (node (node (lf 22541666230281) (lf 3473749) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288702989) (lf 116561923440716) (lf 3288702989) (lf 3288702989)) (node (lf 99135754527527676485861384) (lf 127552476479496) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9003074085041038983332) (lf 8560172045895129923620) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87420906365067) (lf 13087637548) (lf 87420906365067) (lf 87420906365067)) (node (lf 12886352044) (lf 7600896326860307644468) (lf 12886352044) (lf 12886352044)) (node (lf 100949364644900102929465358) (lf 8707601870102859120652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909391) (lf 7231979457584931782704) (lf 909391) (lf 909391))) (node (node (lf 117110136316053) (lf 123154966773776) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322675) (lf 14161084424) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704470204565) (lf 8781713106670514438158) (lf 134704470204565) (lf 134704470204565)) (lf 8389615731)) (node (node (lf 352291) (lf 105563719991326) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 1062965521542905892) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 127555160834096) (lf 1810525) (lf 1810525)) (lf 3473689))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 123155906297886) (lf 1466531) (lf 1466531)) (node (lf 864796144299327646) (lf 950367284655325222) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8389369941) (lf 104465550524466) (lf 8389369941) (lf 8389369941))) (node (node (lf 79791760605869319544422404) (lf 3490135) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 138552290541646) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 6493992579054663139336) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 8707908128071660404772) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955787) (lf 12482723875) (lf 113810124955787) (lf 113810124955787)) (node (lf 32439284441139) (lf 7822284277342989189172) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967695) (lf 6494019602851450667020) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976913) (lf 7674728336952530599984) (lf 7449976913) (lf 7449976913))) (node (node (lf 954862087049461892) (lf 810727101253877776) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 950363984107126792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 97866467393556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599019))) (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 105564659515436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 950367285460631602) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 130854635290686) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2885787659) (lf 3244397) (lf 2885787659) (lf 2885787659)) (node (lf 1062944631225090188) (lf 7084369466302363254814) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 7231916385199915925512) (lf 1663051) (lf 1663051)) (node (lf 15638249700) (lf 8707664934791293583398) (lf 15638249700) (lf 15638249700))) (node (node (lf 44531361882121) (lf 15033172035) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929061901273685835922) (lf 9298059833138968330294) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523123217) (lf 882806691430170636) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 1044936280565940274) (lf 16577896691) (lf 16577896691))) (node (node (lf 6715326495144419672198) (lf 7379562399781945344016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8254873651) (lf 1098994316951322636) (lf 8254873651) (lf 8254873651)) (node (lf 2023623) (lf 9002803822876323872788) (lf 2023623) (lf 2023623)) (lf 16980484317))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128457) (lf 102266795671606) (lf 57727649128457) (lf 57727649128457)) (node (lf 7822338331541218279556) (lf 1071972722945146948) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 6272640672762163413028) (lf 1892515) (lf 1892515))) (node (node (lf 9887652990688889487364) (lf 3424633) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449600043) (lf 918833285130780712) (lf 7449600043) (lf 7449600043)) (node (lf 100344827885064449117683724) (lf 8781713103371979554824) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846250155) (lf 7010555475006696325162) (lf 16846250155) (lf 16846250155))) (node (node (lf 936828446616682632) (lf 837764099630121004) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973625493) (lf 9298167921729048674362) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085573321) (lf 93468018163726) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104664576181) (lf 1099005864776204392) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 972878684850667668) (lf 105563317338136) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 3959857197) (lf 116010825973780) (lf 3959857197) (lf 3959857197)) (node (lf 14564368537) (lf 129753378816036) (lf 14564368537) (lf 14564368537)) (lf 3195139))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9597689991) (lf 9597689991)) (node (lf 3288703019) (lf 112163071557696) (lf 3288703019) (lf 3288703019)) (node (lf 44535120453641) (lf 8707493781512778776584) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 8560081973902582349860) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891648401546) (lf 837748699420712976) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 532529) (lf 1008918473160097832) (lf 532529) (lf 532529)) (node (lf 130305886822541) (lf 114358605185036) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 9003083058147849257002) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801155093) (lf 86871082516496) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091763) (lf 8265096218100487585864) (lf 105015777091763) (lf 105015777091763)) (node (lf 1990867) (lf 7010555459613533536270) (lf 1990867) (lf 1990867)) (node (lf 16577880247) (lf 8781713156148537688168) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777399830) (lf 9298023787849274884120) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356211743) (lf 15570985064) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 107763548586026) (lf 1810643) (lf 1810643)) (lf 3326221)))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 12214255656) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691389105) (lf 1071972720931880998) (lf 106115691389105) (lf 106115691389105)) (node (lf 16980386013) (lf 134152364916786) (lf 16980386013) (lf 16980386013))) (node (node (lf 84122371432581) (lf 3375457) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304007577771) (lf 810734797835272222) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906181) (lf 8781388844198808289288) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 9003074047650059616292) (lf 15503777959) (lf 15503777959))) (node (node (lf 927820697673220230) (lf 13087801408) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816619602099) (lf 7822338320538517733428) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532684431) (lf 8560054939110678544396) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449747505) (lf 8560226095687728234544) (lf 7449747505) (lf 7449747505))) (node (node (lf 3691192343) (lf 1008885487810969616) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719513) (lf 1071972718918615048) (lf 106115288719513) (lf 106115288719513)) (node (lf 680007) (lf 127553281785876) (lf 680007) (lf 680007)) (lf 2056379))) (node (node (node (lf 872488965) (lf 3227955) (lf 872488965) (lf 872488965)) (node (lf 126455045701766) (lf 116559775957036) (lf 126455045701766) (lf 126455045701766)) (node (lf 97926681115943859833552900) (lf 1098994319501459506) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709823844560) (lf 129755526299716) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 11476770955) (lf 3375473) (lf 11476770955) (lf 11476770955)) (node (lf 3288686607) (lf 9297978755151535980574) (lf 3288686607) (lf 3288686607)) (node (lf 15772262603) (lf 8781442887394336833544) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 1062950678270148646) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605750792) (lf 16912449603) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7852171315) (lf 7379562422871689527354) (lf 7852171315) (lf 7852171315)) (node (lf 53331750395977) (lf 8707718963693170966540) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 8707908135768241799218) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573011789929414664) (lf 7600959357463881646096) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528610987) (lf 950350790370050062) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288981) (lf 8707800032884510294036) (lf 6510288981) (lf 6510288981)) (lf 2056383))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 113261912113206) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 1062977069569114216) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 8560036937906308562980) (lf 1990851) (lf 1990851))) (node (node (lf 9887797121270128132100) (lf 3539321) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7449403407) (lf 1008906378532012072) (lf 7449403407) (lf 7449403407)) (node (lf 114912724082885) (lf 7674485122781442850828) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501035) (lf 8781442906086034505770) (lf 8389501035) (lf 8389501035))) (node (node (lf 936845489248239752) (lf 878307492936286266) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 828761849185206420) (lf 9298059838636526469184) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 114912724066449) (lf 114358739402766) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664330421) (lf 8707908142365311565886) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (node (lf 8389140533) (lf 1071972719723921428) (lf 8389140533) (lf 8389140533)) (node (lf 1008925627771322520) (lf 12349390886) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3293443))) (node (node (node (lf 10134610055) (lf 3440975) (lf 10134610055) (lf 10134610055)) (node (lf 24741897609229) (lf 138551351017536) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 90169080578056) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 828760198977306660) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080514063) (lf 107212584583192) (lf 2080514063) (lf 2080514063)) (node (lf 4362477613) (lf 8265060173910305767468) (lf 4362477613) (lf 4362477613)) (node (lf 8707800064226900869260) (lf 134149814779916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 9002812845468741419056) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10182981059645083369476) (lf 100065222246416) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015777091751) (lf 9298113888429124780108) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 8707655914397899292686) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1693418338862825560)) (node (node (lf 87421510402190) (lf 8265096191712208519192) (lf 87421510402190) (lf 87421510402190)) (node (lf 4228341791) (lf 950350791846445092) (lf 4228341791) (lf 4228341791)) (node (lf 1728715) (lf 130853293113386) (lf 1728715) (lf 1728715)) (lf 3522833)))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 13690830888) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624272048) (lf 950367285326413872) (lf 106115624272048) (lf 106115624272048)) (node (lf 1135030266232471756) (lf 15570763880) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 684626317392527492) (lf 3490145) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390243469) (lf 918821190502776862) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035209) (lf 8560036922513145774088) (lf 128107132035209) (lf 128107132035209)) (node (lf 860261) (lf 9002776811174164250662) (lf 860261) (lf 860261))) (node (node (lf 1187857) (lf 13691805772) (lf 1187857) (lf 1187857)) (node (lf 133603213615283) (lf 9298113875234985246772) (lf 133603213615283) (lf 133603213615283)) (node (lf 1071971074416623758) (lf 828759097855049740) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7047094321) (lf 8707908134668730171440) (lf 7047094321) (lf 7047094321))) (node (node (lf 10671562903) (lf 7527082309176361648144) (lf 10671562903) (lf 10671562903)) (node (lf 101717040857240) (lf 950350790235832332) (lf 101717040857240) (lf 101717040857240)) (node (lf 103367511432038938879508502) (lf 6567779561946705330196) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8389566573))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 102266661453876) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377215173) (lf 129756533555308) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 130855843250256) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 7449485351) (lf 8265060166213724373022) (lf 7449485351) (lf 7449485351)) (node (lf 8634004080183119200394) (lf 1044936277747367944) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 109412288176133265261412394) (lf 8560226090190170095654) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 97316511015049) (lf 100059182333987) (lf 97316511015049) (lf 97316511015049)) (node (lf 7852171285) (lf 7822320309438543102010) (lf 7852171285) (lf 7852171285)) (node (lf 5436448785) (lf 8781587004781436207116) (lf 5436448785) (lf 5436448785)) (node (lf 8389566565) (lf 936856486981271620) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715094462613) (lf 9298113855443775946768) (lf 101715094462613) (lf 101715094462613)) (node (lf 1126004372998078634) (lf 950367283044712462) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288969) (lf 93469494558756) (lf 6510288969) (lf 6510288969)) (lf 137455464202430))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129205167038635) (lf 105565599039546) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503794375) (lf 1099008065611399276) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 6494019616045590200356) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 3391869) (lf 112711552835723) (lf 112711552835723)) (node (lf 11142328850567661928462) (lf 1008908577555300392) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 121510062301381) (lf 6493920523659648335884) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 1044936280029069354) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 954870336271843392) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296204436) (lf 9298086860234290741312) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1008921229322190992) (lf 134149948997646) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1135041812513849524) (lf 9002947964452679057476) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10671579283) (lf 819738698689347608) (lf 10671579283) (lf 10671579283)) (node (lf 11658900736126495391788) (lf 14161362986) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 1007711) (lf 127554489745446) (lf 1007711) (lf 1007711)) (lf 3178761))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 123158724870216) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754491495030974873608) (lf 12349145096) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443547845) (lf 1062950678135930916) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080497671) (lf 1335336) (lf 2080497671) (lf 2080497671)) (node (lf 3288670225) (lf 9297978767246163886132) (lf 3288670225) (lf 3288670225)) (node (lf 61028197556239) (lf 7231862344203410636812) (lf 61028197556239) (lf 61028197556239)) (node (lf 1957999) (lf 1062950678941237296) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 112159850332176) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 950336496316022792) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771093) (lf 8560226076996030562318) (lf 134704738771093) (lf 134704738771093)) (lf 206716105719896)) (node (node (lf 855771350710796430) (lf 98966650126366) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575611) (lf 950363985986175012) (lf 12953575611) (lf 12953575611)) (node (lf 1663131) (lf 104465416306736) (lf 1663131) (lf 1663131)) (lf 3375385)))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 16912449576) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 1071972721602969648) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 107764890763326) (lf 1843297) (lf 1843297))) (node (node (lf 900803498022609030) (lf 3260771) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 792728653582860428) (lf 7527082316872943042590) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8560226109437932765320) (lf 8560054936911655288840) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 860201) (lf 8560081975002093977638) (lf 860201) (lf 860201))) (node (node (lf 26939175854089) (lf 14228414548) (lf 26939175854089) (lf 26939175854089)) (node (lf 6863008549520194945170) (lf 7527136373262611120182) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412365) (lf 8560081960708442816524) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657385142991847472) (lf 9003074054247129382960) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 12282159251) (lf 7600896307069098344464) (lf 12282159251) (lf 12282159251)) (node (lf 4228341811) (lf 950367282910494732) (lf 4228341811) (lf 4228341811)) (node (lf 1777815) (lf 6494019607249497178132) (lf 1777815) (lf 1777815)) (lf 16980599021))) (node (node (node (lf 4630683653) (lf 3277117) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 113261777895476) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 1044951124778221630) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 134155988795496) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (node (lf 4228210727) (lf 819754091852234792) (lf 4228210727) (lf 4228210727)) (node (lf 44535388872717) (lf 8560226073697495678984) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 9003056034351061729318) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697043081) (lf 112161125400616) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025331) (lf 9298077849736501100602) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223377) (lf 8781713105571002810380) (lf 6510223377) (lf 6510223377)) (node (lf 68727329300565) (lf 1062963873617641552) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 119309428007061) (lf 94568200896536) (lf 119309428007061) (lf 119309428007061)) (node (lf 9224227823600260169882) (lf 14161182740) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973286937) (lf 104464611000356) (lf 5973286937) (lf 5973286937)) (lf 16980385985))) (node (node (node (lf 4764803079) (lf 3408201) (lf 4764803079) (lf 4764803079)) (node (lf 8633913990596238000266) (lf 116560715481146) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503777927) (lf 6124949611188743929864) (lf 15503777927) (lf 15503777927)) (node (lf 7315693637) (lf 6567833613938326896676) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477609) (lf 1008911876090232872) (lf 4362477609) (lf 4362477609)) (node (lf 121510062301325) (lf 96766418878476) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639725) (lf 8560226092389193351210) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7748434236364146507923) (lf 1008916280780783688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 8265060189303468556360) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 942163) (lf 7674611224670521081870) (lf 942163) (lf 942163)) (node (lf 974963) (lf 8781695128555888640080) (lf 974963) (lf 974963))) (node (node (lf 12550627467) (lf 9297978751853001097240) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244535) (lf 12751364158) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007691) (lf 96768432144426) (lf 1007691) (lf 1007691)) (lf 3178765))) (node (node (node (lf 40133852274697) (lf 3490133) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315267629) (lf 123158993305676) (lf 7315267629) (lf 7315267629)) (node (lf 114912455614661) (lf 129751499767816) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 8707745998485074772004) (lf 6912794663) (lf 6912794663))) (node (node (lf 113809185431691) (lf 12080930868) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879678096) (lf 7822257255745224917044) (lf 11879678096) (lf 11879678096)) (node (lf 100949364644900102929432590) (lf 6494001588452941152268) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 7674701315354766327856) (lf 16040943823) (lf 16040943823))) (node (node (lf 117110136283269) (lf 138548129792016) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 950349690455752712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 9003074035555431710734) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8389615723)) (node (node (lf 417827) (lf 109961766567966) (lf 417827) (lf 417827)) (node (lf 105015911309471) (lf 1071972720797663268) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321749) (lf 129754184122416) (lf 6510321749) (lf 6510321749)) (lf 3490073))))) (node (node (node (node (node (lf 90119) (lf 3473695) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 138549069316126) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 950373881725190182) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 114361155321906) (lf 8389369933) (lf 8389369933))) (node (node (lf 84122371432583) (lf 3359067) (lf 84122371432583) (lf 84122371432583)) (node (lf 7315234829) (lf 123159530176596) (lf 7315234829) (lf 7315234829)) (node (lf 119311039013061) (lf 828752500516749320) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911047) (lf 8781695104366632828964) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124955783) (lf 12483584058) (lf 113810124955783) (lf 113810124955783)) (node (lf 92484965266054652776169490) (lf 9298023803242437673012) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405532717255) (lf 7010528436916257636364) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449976881) (lf 8560172052492199690288) (lf 7449976881) (lf 7449976881))) (node (node (lf 954862087250813060) (lf 819734300642836496) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653868811560468630) (lf 950367282642059272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 12349243412) (lf 729159) (lf 729159)) (lf 16980598971))) (node (node (node (lf 1597587) (lf 3359023) (lf 1597587) (lf 1597587)) (node (lf 127005875298439) (lf 109962706092076) (lf 127005875298439) (lf 127005875298439)) (node (lf 55531042054213) (lf 1044951123972915250) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315920) (lf 134153170223166) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 2885804043) (lf 3309933) (lf 2885804043) (lf 2885804043)) (node (lf 1062946280693858444) (lf 7527091324072197799966) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302231115) (lf 7674638242969750470664) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542600) (lf 855785095410728998) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44533509398541) (lf 15033983072) (lf 44533509398541) (lf 44533509398541)) (node (lf 1482805) (lf 8265060179407863906358) (lf 1482805) (lf 1482805)) (node (lf 6510223439) (lf 936849886958714892) (lf 6510223439) (lf 6510223439)) (node (lf 16846332147) (lf 1062950679075455026) (lf 16846332147) (lf 16846332147))) (node (node (lf 1253401) (lf 8265006115321614434320) (lf 1253401) (lf 1253401)) (node (lf 67623924949035) (lf 950340894765252622) (lf 67623924949035) (lf 67623924949035)) (node (lf 1630359) (lf 9002812830075578630164) (lf 1630359) (lf 1630359)) (lf 1139548161054703836))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 10920940892388331929636) (lf 105565330604086) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8412634141899923931268) (lf 1098994320709419076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 6494001601647080685604) (lf 1990891) (lf 1990891))) (node (node (lf 9887797105876965343236) (lf 3449251) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449436175) (lf 1008905279020367912) (lf 7449436175) (lf 7449436175)) (node (lf 100344827939109294114947084) (lf 78074720927756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 7231916403891613597738) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674638247921714299016) (lf 837768497676632116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702591025317) (lf 7527172407557188288576) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912858284177) (lf 96766553096206) (lf 114912858284177) (lf 114912858284177)) (node (lf 134706483601589) (lf 1071986466035187820) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7969822186296669536392) (lf 109961363914776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389091381) (lf 950367283447365652) (lf 8389091381) (lf 8389091381)) (node (lf 15101272265) (lf 130852890460196) (lf 15101272265) (lf 15101272265)) (lf 3227907))) (node (node (node (lf 10134560903) (lf 3440973) (lf 10134560903) (lf 10134560903)) (node (lf 26941055131661) (lf 113262583201856) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 78074452492296) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 8707655926492527198244) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891447050372) (lf 837748700024881168) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 401425) (lf 1008919572671741992) (lf 401425) (lf 401425)) (node (lf 130306960629901) (lf 127552744914956) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 7674647272159237783600) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182836929063844724740) (lf 9664004112) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957927) (lf 9298113886230101524552) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 7231916388498450808846) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 9003074085033454960744) (lf 2023655) (lf 2023655))) (node (node (lf 10551960982613777399822) (lf 7822320290746845429784) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 15839420524) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 114360618450986) (lf 1810635) (lf 1810635)) (lf 3440913)))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 12482723880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575609) (lf 1098994318696153126) (lf 12953575609) (lf 12953575609)) (node (lf 14832804045) (lf 12752191550) (lf 14832804045) (lf 14832804045))) (node (node (lf 110510650499205) (lf 3408225) (lf 110510650499205) (lf 110510650499205)) (node (lf 95119232770189) (lf 819741997224230942) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 6272640657369000624136) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 6494019617145101828134) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927828394321764490) (lf 13423108168) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 100617462112403) (lf 9298077846437966217268) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071971074416656582) (lf 8707628891700623392780) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7315726417) (lf 8707800048277673082928) (lf 7315726417) (lf 7315726417))) (node (node (lf 2080563207) (lf 1134986279256391696) (lf 2080563207) (lf 2080563207)) (node (lf 106115288703129) (lf 1098994316682887176) (lf 106115288703129) (lf 106115288703129)) (node (lf 974919) (lf 129752305074196) (lf 974919) (lf 974919)) (lf 16846315707))) (node (node (node (lf 1409359877) (lf 3277107) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 123156845821996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 116011228921918) (lf 117111747322053) (lf 117111747322053)) (node (lf 876645) (lf 134153572876356) (lf 876645) (lf 876645))) (node (node (lf 13624254603) (lf 3408241) (lf 13624254603) (lf 13624254603)) (node (lf 7449485355) (lf 7084387480700872769566) (lf 7449485355) (lf 7449485355)) (node (lf 13758980235) (lf 9002803816279254106120) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 8560145025396877279270) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 16913031292) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 7527136375461634375738) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 8707745985290935238668) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 9003056040948131495986) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261056275853262856) (lf 9298059812248247402512) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 102816351084699) (lf 950357387439915022) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 9003056024455457079316) (lf 5973385289) (lf 5973385289)) (lf 2023663))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 3959791659) (lf 116560447045686) (lf 3959791659) (lf 3959791659)) (node (lf 5302198343) (lf 1071984268823871592) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 8707610890496253411364) (lf 1990819) (lf 1990819))) (node (node (lf 9887797121270329483268) (lf 3187075) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7449600015) (lf 1135007169977434152) (lf 7449600015) (lf 7449600015)) (node (lf 114912724082829) (lf 8559928838321111941132) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 9002803834970951778346) (lf 8389501029) (lf 8389501029))) (node (node (lf 1204243) (lf 1135009371618508858) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319140) (lf 8265060184905422045248) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709085556881) (lf 127552879132686) (lf 123709085556881) (lf 123709085556881)) (node (lf 134705544077493) (lf 9003056047545201262654) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2080595987) (lf 123155503644696) (lf 2080595987) (lf 2080595987)) (node (lf 8389140525) (lf 1098994317488193556) (lf 8389140525) (lf 8389140525)) (node (lf 761931) (lf 104464745218086) (lf 761931) (lf 761931)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 3457359) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 112163608428616) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 91268592222216) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 9002812838871671652388) (lf 16443613413) (lf 16443613413))) (node (node (lf 43432789811215) (lf 10940039198) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288702993) (lf 7379517383576880857140) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132620) (lf 6272631652368769122316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930401964) (lf 855785096081817648) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10182981059645284720644) (lf 102264245534736) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015777091735) (lf 9298167931624653324364) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762089264516544363790356) (lf 936849887092932622) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 206716105818216)) (node (node (lf 104464276209814) (lf 9298113859841822457880) (lf 104464276209814) (lf 104464276209814)) (node (lf 4228309023) (lf 950356289404665892) (lf 4228309023) (lf 4228309023)) (node (lf 2056403) (lf 134151828045866) (lf 2056403) (lf 2056403)) (lf 3178773)))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1138823) (lf 1138823)) (node (lf 810742502000967812) (lf 13825065000) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 950373882396278832) (lf 565315) (lf 565315)) (node (lf 794719) (lf 15839199340) (lf 794719) (lf 794719))) (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577765) (lf 927828389891735582) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906121) (lf 8707610875103090622472) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047258153) (lf 828759099599880230) (lf 7047258153) (lf 7047258153))) (node (node (lf 9346855575561) (lf 13825761358) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816619585683) (lf 9298167918430513791028) (lf 102816619585683) (lf 102816619585683)) (node (lf 1071970524325265550) (lf 7010555458514021908492) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1657385143260479568) (lf 8781695110963702595632) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10268893319) (lf 9297969740255699828752) (lf 10268893319) (lf 10268893319)) (node (lf 105565532897432) (lf 950356287794053132) (lf 105565532897432) (lf 105565532897432)) (node (lf 1777875) (lf 828752501322055700) (lf 1777875) (lf 1777875)) (lf 8389501021))) (node (node (node (lf 2483134469) (lf 3506487) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 105565196386356) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 130856045183086) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 134154378182736) (lf 1925349) (lf 1925349))) (node (node (lf 11476885643) (lf 3506545) (lf 11476885643) (lf 11476885643)) (node (lf 4228259855) (lf 9298077834343338311710) (lf 4228259855) (lf 4228259855)) (node (lf 1679437) (lf 1062950676256882696) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 8781587019075087368230) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059465) (lf 100066497314856) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 9298059835337991585850) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223433) (lf 8707908114877520871436) (lf 6510223433) (lf 6510223433)) (node (lf 8389566549) (lf 1044942878038360132) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094462601) (lf 9298167898639304491024) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998078618) (lf 1044951121556996110) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794713) (lf 96768029491236) (lf 794713) (lf 794713)) (lf 2072801))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 837764100167843978) (lf 109963645616186) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13490512007) (lf 1099009165123027054) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 828755800930730020) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 1135009369000722472) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 90169349013516) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 1062950678538584106) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 1135014321366990912) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8265096213702441074752) (lf 1499191) (lf 1499191)) (node (lf 1008921229322158224) (lf 6493992582353198022670) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1103514964915290292) (lf 9003056050843736145988) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671579275) (lf 1008889885857480728) (lf 10671579275) (lf 10671579275)) (node (lf 1423205655862738988) (lf 14161412144) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 680011) (lf 129753513033766) (lf 680011) (lf 680011)) (lf 3211529))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288703013) (lf 138551887888456) (lf 3288703013) (lf 3288703013)) (node (lf 99135754527523827993837576) (lf 104462731952136) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547813) (lf 1098979475154960420) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794823) (lf 1597480) (lf 43432789794823) (lf 43432789794823)) (node (lf 4362477585) (lf 7379535397975390371892) (lf 4362477585) (lf 4362477585)) (node (lf 100949364644900102929465414) (lf 7674584201973245181964) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909419) (lf 1071957878195994672) (lf 909419) (lf 909419))) (node (node (lf 99516071190661) (lf 113259361976336) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642841255) (lf 950337595827666952) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330671253) (lf 8707908115977032499214) (lf 121510330671253) (lf 121510330671253)) (lf 206715971502168)) (node (node (lf 303139) (lf 100066161770526) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 950373881590972452) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056347) (lf 107763951239216) (lf 2056347) (lf 2056347)) (lf 3408153)))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 98967589650476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 1098994319367241776) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 114361960628286) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803498022609028) (lf 3309923) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1062946280693907620) (lf 7600869293167915466782) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262138234951729288) (lf 6567833598545164107784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047028777) (lf 8707655927592038826022) (lf 7047028777) (lf 7047028777))) (node (node (lf 44531361898505) (lf 14228676692) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929061901273753084066) (lf 7822284278442500816950) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436465229) (lf 8707655913298387664908) (lf 5436465229) (lf 5436465229)) (node (lf 1657384043480219696) (lf 9003083061446384140336) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10671546503) (lf 7822257235954015617040) (lf 10671546503) (lf 10671546503)) (node (lf 4228341803) (lf 1044951121422778380) (lf 4228341803) (lf 4228341803)) (node (lf 1728711) (lf 7674638249566820237332) (lf 1728711) (lf 1728711)) (lf 139105067245805))) (node (node (node (lf 4630814725) (lf 3309885) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 116560312827956) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840311429) (lf 950373883738456132) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925351) (lf 130857722298476) (lf 1925351) (lf 1925351))) (node (node (lf 42334217674763) (lf 3252619) (lf 42334217674763) (lf 42334217674763)) (node (lf 2886000655) (lf 837768490630152232) (lf 2886000655) (lf 2886000655)) (node (lf 59928820162573) (lf 8707908112678497615880) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 9003074048749571244070) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844559501) (lf 113260637044776) (lf 114910844559501) (lf 114910844559501)) (node (lf 99517816152213) (lf 7822347331036307374138) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858317001) (lf 8707529813608332689422) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727329169461) (lf 1071971072872398928) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119309428007049) (lf 98966247473176) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362559541) (lf 950349691261059092) (lf 4362559541) (lf 4362559541)) (node (lf 729113) (lf 107763145932836) (lf 729113) (lf 729113)) (lf 16913268928))) (node (node (node (lf 2617368583) (lf 3424585) (lf 2617368583) (lf 2617368583)) (node (lf 1053944578863022218) (lf 123157785346106) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8486430125394151096454) (lf 6493884492663606050824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 828759099465662500) (lf 7315693605) (lf 7315693605))) (node (node (lf 774698310208405636) (lf 10939924496) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288670225) (lf 1135012667535654952) (lf 3288670225) (lf 3288670225)) (node (lf 130306155323533) (lf 12349177868) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 8781587021274110623786) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 1008919579315667022) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 7822347338732888768584) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 679955) (lf 8560054940210190172174) (lf 679955) (lf 679955)) (node (lf 974951) (lf 9003056057440805912656) (lf 974951) (lf 974951))) (node (node (lf 837756402512576650) (lf 7084387477402337886232) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362592315) (lf 14161526846) (lf 4362592315) (lf 4362592315)) (node (lf 614427) (lf 97867943788586) (lf 614427) (lf 614427)) (lf 3244301))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416781) (lf 138552156323916) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 130851011411976) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 8560226089090658467876) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365063) (lf 13087703092) (lf 87420906365063) (lf 87420906365063)) (node (lf 105564995944592) (lf 9297996781644673400884) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912858300559) (lf 828753600296828940) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 8560145030894435418160) (lf 16040911055) (lf 16040911055))) (node (node (lf 810731505810817156) (lf 711647908646338576) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651925158) (lf 950350789967396872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 90169885884436) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8389615675)) (node (node (lf 1351843) (lf 112160789856286) (lf 1351843) (lf 1351843)) (node (lf 12819325111) (lf 950357389050527782) (lf 12819325111) (lf 12819325111)) (node (lf 6510321741) (lf 130853695766576) (lf 6510321741) (lf 6510321741)) (lf 3522841))))) (node (node (node (node (node (lf 155659) (lf 3490079) (lf 155659) (lf 155659)) (node (lf 29140078370853) (lf 11543085096) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592305) (lf 1044951123167608870) (lf 4362592305) (lf 4362592305)) (node (lf 15101305045) (lf 127555295051826) (lf 15101305045) (lf 15101305045))) (node (node (lf 110510650499207) (lf 3391835) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390292645) (lf 138552693194836) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 8560027915313891016712) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 9003056033251550101540) (lf 16040911015) (lf 16040911015))) (node (node (lf 711647915559436422) (lf 13087752250) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 92487031301390908245950482) (lf 7822320306140008218676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 113813078204559) (lf 7231889365801174908940) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449944145) (lf 8707746005082144538672) (lf 7449944145) (lf 7449944145))) (node (node (lf 1237015) (lf 837748699420753936) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 1044951121154342920) (lf 106115288719541) (lf 106115288719541)) (node (lf 974937) (lf 104463537258516) (lf 974937) (lf 974937)) (lf 2056435))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100066766635142) (lf 112161729380396) (lf 100066766635142) (lf 100066766635142)) (node (lf 97926681079912863791333380) (lf 1062965522482430002) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 114362363281476) (lf 15101305041) (lf 15101305041))) (node (node (lf 9597722763) (lf 3342701) (lf 9597722763) (lf 9597722763)) (node (lf 3288686631) (lf 7600878300367170224158) (lf 3288686631) (lf 3288686631)) (node (lf 7181279307) (lf 8560081958509419560968) (lf 7181279307) (lf 7181279307)) (node (lf 15638249672) (lf 936849888703545382) (lf 15638249672) (lf 15638249672))) (node (node (lf 44533509398537) (lf 16912449571) (lf 44533509398537) (lf 44533509398537)) (node (lf 3557187621) (lf 9298113876334496874550) (lf 3557187621) (lf 3557187621)) (node (lf 53331750412305) (lf 1044936278015803404) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 1098979476094484530) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261021641035644936) (lf 9298023783451228373008) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015911276715) (lf 14161133582) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023575) (lf 1044936278552674324) (lf 2023575) (lf 2023575)) (lf 2056439))) (node (node (node (lf 10000375941) (lf 3473729) (lf 10000375941) (lf 10000375941)) (node (lf 10920940888539839889416) (lf 109963377180726) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8412670170696942895236) (lf 1062965524495695952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 828753601907441700) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228177935) (lf 1135006070465789992) (lf 4228177935) (lf 4228177935)) (node (lf 100344827939107644646129676) (lf 6493893502061884063756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 7674638261661448142890) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936845489248256140) (lf 1135006073083625524) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134702591025301) (lf 7822320312737077985344) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085573265) (lf 12349194254) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104664461525) (lf 8560226103384309628990) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972878684850667656) (lf 112160387203096) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389091373) (lf 1044951121959649300) (lf 8389091373) (lf 8389091373)) (node (lf 15101272217) (lf 134151425392676) (lf 15101272217) (lf 15101272217)) (lf 3260675))) (node (node (node (lf 11208302727) (lf 3457357) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416811) (lf 116561118134336) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874309) (lf 6493893499862860808200) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 8781442902787499622436) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891648401540) (lf 878307490117713936) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055115281) (lf 1008922871206674472) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854109071898132676) (lf 129751768203276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598604) (lf 8560090987698906873904) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10182981044251920580612) (lf 94567664025616) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957911) (lf 8265069198701746569292) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 7674638246268285353998) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 9003083092232709718120) (lf 2023607) (lf 2023607))) (node (node (lf 10551960982613777367054) (lf 9298059816646293913624) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228341815) (lf 15973638254) (lf 4228341815) (lf 4228341815)) (node (lf 2056413) (lf 127554758180906) (lf 2056413) (lf 2056413)) (lf 3457297)))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 12885426216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575601) (lf 950357389721616432) (lf 12953575601) (lf 12953575601)) (node (lf 16980353237) (lf 13154844740) (lf 16980353237) (lf 16980353237))) (node (node (lf 110511187370117) (lf 3440993) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125925) (lf 837756396002148382) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 6494001586253917896712) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 7010528451209908797478) (lf 1908841) (lf 1908841))) (node (node (lf 927828394321764486) (lf 13423370312) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133602945179827) (lf 9298086853637220974644) (lf 133602945179827) (lf 133602945179827)) (node (lf 936862535504150670) (lf 8781415867995595816972) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7315726385) (lf 8781587024572645507120) (lf 7315726385) (lf 7315726385))) (node (node (lf 3691241495) (lf 6862999522521609830416) (lf 3691241495) (lf 3691241495)) (node (lf 105565532897460) (lf 950340894631034892) (lf 105565532897460) (lf 105565532897460)) (node (lf 581655) (lf 134150351650836) (lf 581655) (lf 581655)) (lf 16846250171))) (node (node (node (lf 2483101701) (lf 3309875) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 138550008840236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 116011631575108) (lf 125907840344261) (lf 125907840344261)) (node (lf 942181) (lf 127557308317776) (lf 942181) (lf 942181))) (node (node (lf 10403045515) (lf 3441009) (lf 10403045515) (lf 10403045515)) (node (lf 4228259879) (lf 8264979101420431556638) (lf 4228259879) (lf 4228259879)) (node (lf 13893197963) (lf 8560090965708674318344) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 8707718977986822127654) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316511015053) (lf 900827138461597726) (lf 97316511015053) (lf 97316511015053)) (node (lf 3557072917) (lf 7600923351756606799930) (lf 3557072917) (lf 3557072917)) (node (lf 6510223437) (lf 8560226075896518934540) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 9003074055346641010738) (lf 2007157) (lf 2007157))) (node (node (lf 1261056275853246472) (lf 7600977371862391160848) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 138001260109995) (lf 116010825924622) (lf 138001260109995) (lf 138001260109995)) (node (lf 729173) (lf 8781713109969049321492) (lf 729173) (lf 729173)) (lf 2023615))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 123157516910646) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 98531217785703672605851654) (lf 1099005866588143720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 8781397866791225835556) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743115) (lf 3219847) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142112670088564097038) (lf 864793387331960872) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 130305886871749) (lf 81373255860236) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389501005) (lf 7010564482205951082538) (lf 8389501005) (lf 8389501005))) (node (node (lf 3422724115) (lf 900827140743299136) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319124) (lf 9298077853035035983936) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709085524113) (lf 129751902421006) (lf 123709085524113) (lf 123709085524113)) (node (lf 1135041812513980628) (lf 9003083069142965534782) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2080595979) (lf 138548666662936) (lf 2080595979) (lf 2080595979)) (node (lf 8389042221) (lf 14161313828) (lf 8389042221) (lf 8389042221)) (node (lf 761883) (lf 107763280150566) (lf 761883) (lf 761883)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3490127) (lf 13355835527) (lf 13355835527)) (node (lf 3020251149) (lf 113263120072776) (lf 3020251149) (lf 3020251149)) (node (lf 99135754527527676485877828) (lf 93467615510536) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 936849888569327652) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301739535) (lf 13087522846) (lf 5301739535) (lf 5301739535)) (node (lf 35737416572945) (lf 7822239241346715402292) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854107422429315212) (lf 6493992581253686394892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 936849889374634032) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516071190675) (lf 105562780467216) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505339063) (lf 9298113889528636407886) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 1098979473678565390) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 206716105818200)) (node (node (lf 104464276209806) (lf 10603528222) (lf 104464276209806) (lf 104464276209806)) (node (lf 106115691405495) (lf 950357388916310052) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 97868346441776) (lf 1728667) (lf 1728667)) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049378) (lf 14227767336) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 581699) (lf 1044951123838697520) (lf 581699) (lf 581699)) (node (lf 778319) (lf 15973417070) (lf 778319) (lf 778319))) (node (node (lf 900799099506311300) (lf 3539297) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577741) (lf 1008893184392364062) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769540) (lf 8781397851398063046664) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258185) (lf 7010555472807673069606) (lf 7047258185) (lf 7047258185))) (node (node (lf 26939175854093) (lf 13826023502) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213631667) (lf 7084387493895012302902) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 7231916387398939181068) (lf 1712209) (lf 1712209)) (node (lf 1657385143260479536) (lf 9003056039848619868208) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 12282175639) (lf 9297978747454954586128) (lf 12282175639) (lf 12282175639)) (node (lf 105565532881048) (lf 950357387305697292) (lf 105565532881048) (lf 105565532881048)) (node (lf 1777863) (lf 8560027921910960783380) (lf 1777863) (lf 1777863)) (lf 14020088513050675347548))) (node (node (node (lf 4630618117) (lf 3178813) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 109963242962996) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907571875973) (lf 134154580066420) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990885) (lf 129757942218856) (lf 1990885) (lf 1990885))) (node (node (lf 13624500363) (lf 3539313) (lf 13624500363) (lf 13624500363)) (node (lf 7449600049) (lf 8265096195010743402526) (lf 7449600049) (lf 7449600049)) (node (lf 59928551710789) (lf 8707718961494147710984) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 8707908129171172032550) (lf 16846266603) (lf 16846266603))) (node (node (lf 114910844559503) (lf 100060054863912) (lf 114910844559503) (lf 114910844559503)) (node (lf 101716973740197) (lf 7822338323837052616762) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750363153) (lf 8781695091172493295628) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566517) (lf 1062957276547874884) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094446217) (lf 86871619387416) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004372998013082) (lf 1062965520066510862) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288921) (lf 97867541135396) (lf 6510288921) (lf 6510288921)) (lf 2072769))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1006706695) (lf 1006706695)) (node (lf 1053944578930204834) (lf 112162668904506) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503843527) (lf 5239505895649074839560) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 8560054952304818077732) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787525) (lf 3441021) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288702993) (lf 900825483422728232) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 91268860657676) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824868412175078228012) (lf 8707718980185845383210) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013723795) (lf 918844288233209928) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 9298113881832055013440) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229187940496) (lf 8560027918612425900046) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1135041811574325428) (lf 8781713136357328388164) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12550660251) (lf 1134990677302902808) (lf 12550660251) (lf 12550660251)) (node (lf 1423205656265392172) (lf 14161428530) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 1007699) (lf 130853024677926) (lf 1007699) (lf 1007699)) (lf 3293449))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 113263388508236) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877768) (lf 114358336749576) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 8707718976887310499876) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301854223) (lf 11544059948) (lf 5301854223) (lf 5301854223)) (node (lf 106114751766673) (lf 7527109350565335220276) (lf 106114751766673) (lf 106114751766673)) (node (lf 100948774286038799349235726) (lf 8560027917512914272268) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 909415) (lf 1098979475960266800) (lf 909415) (lf 909415))) (node (node (lf 117108257235077) (lf 116557896908816) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841239) (lf 950340894362599432) (lf 105015642841239) (lf 105015642841239)) (node (lf 134705007206549) (lf 9003056021156922195982) (lf 134705007206549) (lf 134705007206549)) (lf 2056315)) (node (node (lf 319523) (lf 102265185058846) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 1044951123033391140) (lf 12953575607) (lf 12953575607)) (node (lf 1126020867216195738) (lf 114361021104176) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3424537)))) (node (node (node (node (lf 1335435) (lf 3244331) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 100067101294636) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 116010826219570) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 127556100358206) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3342691) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 8264952079822667284510) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769480) (lf 828759097586614280) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047028777) (lf 9002803832771928522790) (lf 7047028777) (lf 7047028777))) (node (node (lf 44533509398543) (lf 15033172003) (lf 44533509398543) (lf 44533509398543)) (node (lf 8929043885775664726162) (lf 8265006136212335362102) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412361) (lf 8781442889593360089100) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 855785096216035378) (lf 1990771) (lf 1990771))) (node (node (lf 12282224791) (lf 8264979093723850162192) (lf 12282224791) (lf 12282224791)) (node (lf 3959840811) (lf 1062965519932293132) (lf 3959840811) (lf 3959840811)) (node (lf 2023635) (lf 8560081965106489327636) (lf 2023635) (lf 2023635)) (lf 16980549869))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 123157382692916) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377182341) (lf 1044951125180874820) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990887) (lf 134156257230956) (lf 1990887) (lf 1990887))) (node (node (lf 42332338626565) (lf 3375481) (lf 42332338626565) (lf 42332338626565)) (node (lf 7449436199) (lf 864790088797028392) (lf 7449436199) (lf 7449436199)) (node (lf 59928551661581) (lf 8781695088973470040072) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 9003083055948826001446) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559497) (lf 123156241842216) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702322573477) (lf 8265096210403906191418) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085573325) (lf 90169483231246) (lf 123709085573325) (lf 123709085573325)) (node (lf 112434676543674628493180980) (lf 1098992670636671056) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 828746454143238280) (lf 100065759117336) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362559533) (lf 950350790772703252) (lf 4362559533) (lf 4362559533)) (node (lf 15101272277) (lf 114360215797796) (lf 15101272277) (lf 15101272277)) (lf 3162371))) (node (node (node (lf 4764852231) (lf 3457353) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 138550948364346) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 828739306377019400) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 7231916400593078714404) (lf 7852564549) (lf 7852564549))) (node (node (lf 918813498284261508) (lf 13087408144) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 401449) (lf 1008916274136809512) (lf 401449) (lf 401449)) (node (lf 130306960629957) (lf 104463000387596) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 8781695107665167712298) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46730922074131) (lf 83572547584016) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437512780695877238806) (lf 8265069196502723313736) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1745107) (lf 8781415869095107444750) (lf 1745107) (lf 1745107)) (node (lf 974903) (lf 8781713142954398154832) (lf 974903) (lf 974903))) (node (node (lf 1302559) (lf 8264979098121896673304) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 14161576004) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 12349423658) (lf 1007643) (lf 1007643)) (lf 3260685))) (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (node (lf 3020201997) (lf 116562057658446) (lf 3020201997) (lf 3020201997)) (node (lf 110514274869385) (lf 6125057697579801018376) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 8707800041680603316260) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431687) (lf 12215148598) (lf 113809185431687) (lf 113809185431687)) (node (lf 12886352016) (lf 7379562419573154644020) (lf 12886352016) (lf 12886352016)) (node (lf 131405666967751) (lf 8560036924712169029644) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407344877774) (lf 8781505959779352690736) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 954846693886673028) (lf 6715326490739862650896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925142) (lf 950356287525617672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 93468420816916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2072827)) (node (node (lf 1368227) (lf 113260301500446) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 116010826121254) (lf 12819325087) (lf 12819325087)) (node (lf 8389402717) (lf 134152230699056) (lf 8389402717) (lf 8389402717)) (lf 3359007))))))
set_option maxRecDepth 524288 in
private def p37255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x236c43e8592a1971d843b2864ea19320dc1ea50c790ea10222bfc5c30afd43161938db89097213442550c385c21022436c8b310d9430603d81aca17f224c44a884920f542f61c681bea1771cdc3b74f7b8ebe3dea7decfbd076d3df61ff8f7ca17305e42bf50b78b7242d634c87728c3b16cc29a861ca16704047c750b1815a009a857c58d08ed42b63358216a1570fd4855806303e142ae1fa9071208a074c01350a98b4e429e1f88f7ca0fb210442488db112a1ffc449907d03c540762af901ca14b41940c4889703c620264268808a14718242a6862a9067231441950a1911e427e46287f6a13b210442488db112a1ffc44981e30b9e1882839c61503a2187c44588db03120fac8395075a0ea1ffa84dc5030dfd42663c487870c9d425e2b187870e5942563c583ff0f65424e080850ea11f157c8475091889616a2847c60d0afd42362af857ea11710b42bd50898cca1ba2843c4a309dd42162af857aa1072254449508182aa0c6a82ec18920b902760ce84550b51026e04d800b013941fe30c80eb03cd41f62c48620a0f70b8c204507986160ec283bc30b076941d646d888aa0e71ffc0f1507187ea41be0cf81eca0db075407c81eaa0ab16c42ac905490eb224c44a88488feb15642d8818902c606a43f987f511b623543ff887503c6173c2b7506b86160dfa834c1d71efa0ed40cc819f063d419e1fd819f1ef941962db8620a0c7114424f506191aa234a82fcf930add417630c83df03a2078a82dc47920b321d442dc8d510b521de4628876a0af15642d5856f1f263dda82ac56f035221d446a87f4a0a7065c0e14807912a201a828c76f209f224c44a88c8a09b1ffc46d8840a097065c3b3837ea0930f8c706504783263df2822c1d503d9083601e820ca0871834216857ca08316f40d6503f81563eea345c68b0d1216a2116c1ff0d1608b280dc1ff071e0dcc2d4868b203540f6322864902b20c8281dc8c9207322543fd50378156037281ac829101540ce33985790ead40c633286a2a05f199c351400383ea0c14001820ea05b04bc06e502b8d7602ac148825a81cf02d42fb40e381c600340734ff387a220367f9880ca0531aec12b502184064082813c6730ea1409634188a6a047203c1e9883b915220ea810c15506823f1280fc7ef1152203a80ec6070afd406e039822aa03302c412c501784060cec393831e90ab222442a50158cca3f82268c0e509a213942fb501388a6127a808c6af0dad102e20582fea01f1154013500d8146032a805c63f0c6e1a8a804c4150ad210a2803c2030c7a19141178017064540161018015003a08bc31f8322a00705540c1420b83ea1984198820aa003028408b80c29fff17042d4422d80e608b27ccc04f1f313ff635a86e89ff7076c0ec80269ff3236c45f47bf8f7e00227fbc1d907691f0e3e180089feb19c43744ff3917a20e27f8c6c30bed228e45e88a28893106c27184489fdf17042bf4fed89be133c2fb4829919a20a245dc5f109d91f3639f816b0f9a22ea7f2cfe510513fae20d84489fd301cc2d44fe7882a10ac39f8853117322a445c4fe5919a20da453c06d045522661138229002a18f412e48178c62205c46788988f9f1f3c4534815919a20527f1c1fd00a219dc10d4fe18cfa1a8a44fc6310f9e227a7efc41d00de142c342845c9fbb1b9c7edc6b70d7217da112c64f004e089432780270ed206841c14fd9803a09441904fd78e4e1d427e6c1fd1fae086431986351f993f5e005800d045618f412c4fd58d061a8a7e9c6bb04b120b60a783048f931f244164fd1903a1f6a7e7c41b00a219dc22247f18836014433b84468f9b1f343f8481d919a20727e6c22b002a0962278c59b070513ae27885e509d53f2e36b80cb1f9322943f0c8890fc11f06019841b014607e41cf814f049e20743e087db0fda032c0b584b50ace11227e3c7dd117a21427e2c72706413f0e0fe80510cee08627e0c8bd10193efe32e8039041d3ef60588fbb8d820962378c6070b7e18aa376c6ed0c6a1bc2087c8db0ffd04360868015021d26ae393833f0ea926a64d585390a5a26a24d5cfbb135214744d54fbb8a6614a45ac49af8a5a1a647ac49a9935e14844d44d9786620ccc6cb4fb9816e17da7dbc0b10d7609727dac7731f6710247d8c8c3118a2112548c6990d362a420d5c58f03553ebe4638fad9166217a354c5c50a9e18aa353c6a90c661a9a7d5c55f0b7e16a2643c2390462321a7d4c53f1f4f12a42874fa583ee07d40fc8e428917122c23e85a89f471b0437f4fa18d8609627cfcf9f0e261c447a04f9f9de21c347794f9d87721e3e3c7878d0c9d3e6e7c181f309430754013449b8942165c24d4f99883615e433984488d7b1afc35e85f69f2f17240e24f958b92071a7c9c88d1f23235443a486f83aa02e23e8c7d110dd3e3e22884a90a7a143a7c6c4510a86143a7c5c7850f493e263c5872b06413e1e360825c9f0b18fc322872b0dfe1eca1d9c7ff11b61fca0e4c6c50bed06fe0e4859b037d0ec61d985f507613e0e0cc81d303e51b7e33386a08db31b6436f864e9f0329741df8a2c9eff1b6c370864e9efb075c0f64f7b86060d727bcc5bd0edd3dd61f18f749eef18542d585fb0c413dd60c781e29ee7185429d85b70c493dc62db861c815b02a405685f69edf055418f4f6d83ea08327b5c04701bd) (ReplayFast.packedGroup 6 0x1fd2106c663041922261008898910f08048144885846e321a441c01f1fb120b60fd882c8c4b07d47df41e58c320792184c6150c490c1e0fd8306860b07ec184424f83f60c120fcc1f9049d109e20a842688531054214442b882a10aa107c1f5041d13de30b84f68adf15642b7456b8ab215aa311c6150c4507a630c81e883c318640f041e78c32079a27dc61709f513d630b84f489f3185c27c420983ea082242cc89510b11fa644a87e890c3225443047c5917a1f123e1c8cf0f85219e45988668fcf22cc3f3481b9166206a2c9c8c50b252066462881890ff2314461486391aa21fa42bc8d510c51ace46d86b28bc3236c2f0482591b6209241fc83f10ad113e444844e8faf22243eb47ef91521fba3dfc8cd0f7d1ace45086b28c63226c3184881913a18c22f0c8850bc121fe44385e08b2722042c948599106164a3e3c87f0b25113e42c844e80131f1c00447c58f8a0022111c1f70445187630a861ca367063c0f1c61903c5187e30a861ea363007419051af86761c9c0ab8367063d422e2e0860d211546b60c981ec9ef31d7c7bc4f758c323dd2891c60f2245459e2e49166a103080c840501984024062453c1ff114d40fe100903e9f6f08047db49ab8cea26aa7e2c2031f8946463438fa29f4308047d04f8984063e227c3c2011f0d08760fe821c843707f410d444188361102223c41b088d1cb62b1872c82b715940ad421783fa085a10cc1fd043108560fe8214845f07fc117425584020952115c1ff045508a60ff8228844f07fc11345838abe160a2bec55f0af916062af85808967107c25944438836110a222c41b0889117620e845c84bb080412e42578402095a12dc20104b5096610082588643080c190432384060c8a18fc203063d0c6e101831a863b080c18e4f6f84063dba885c5c523210fee1fd910aa12f1d8484b502b840240aa812c1ff20493f361438fcca35706440e051a988a616a28d3c1e10bba13da8d2c4510a8a127a8d1c18b1ee316dc30a81ad21423dc28d0c4a909d9467e8368026a33b00fc049519b8cce1d3c31f86a2a333062c1b051238abe1d1c891515382c6454a2bdc69f0af5462e22885a8a293070c0e3817121b5419603b8421093123662b48c1c91470bcc38d485191462142449c71b10bb452442e484d909a236242dc85b10c51a9633586a490bf416423747f78c2a4194449888f112a231446487f722d11fee86e87748af7157c03f85bd231616442c681ad0ff21fec459889510be232423a877508421cbc2bd5197a1ba1dc28cac0f901fa009a8b4c5bd00fe1a7c8b451938b8e1ef28c8c6090a9218aa8c7c49b0932199c34086a28c431854310518d8ebe1dba8c5c55f0b7a1a7c8c587730b1e231c46488b3112a217c3fd8475034e10840ae857ca31716f403f869f231306b481d8772a30f182429f84e6a30b23043b550f5871205e487a51838c3206240f151818a3e453a8bfc5350e3542b60fe90aca2fb1bcc3d9517b82ba42328bcc5890ffd45de1c48df0a2eb1e0c3c0864ea2e7150427351718bd217d43d2516f918a21728b6c5bb035945ae44a87fb034d45a68a881aca2cf064c04881c0a2cb0f84204482b917a20aa8b1d04f0ee545862b285a8a2bf0b7c77850878e2a13d43649086a2bb1a6c8adc46f0b1a1dca8acc40121c1424e22885452125455e3af8772a173170c85c515581ae009a2b6c5590ad9454e39c9054a1d7186487547ff8c321024420884511b623143ff88c303c645462c88772a29f113423b514d8e3a452e4619149918a22ba8a3c1fd069945163cf84eaa287108c2375133869a44cc1a747cb801222243e5512587fa4492852c619214942e63a590b8a2830ec489fc1db1f7708047dd513d8cca193a89dc189035144e61188df08aff157c307857ea26f01e40d651358ab205742b75133809a0862898c1bf0382065c1c7512f8b9202440a58149014e03940258047093244b62d281c0a24f3eb43fc487ba24e231a426c89510f51fae42687ea8fcb427c3f24c9780de042a645ccbf191608d464b486991b621a283bc78520ed3f4e01f80dc835f08047e941a7835e16240d347fd8ffa185c27c884d10e144ae4188840a117157c84550438abe410a894c04b01b9449e38d88b1916622c2892c30b2221447e3af8893112a232488f5123886615ea890c43d00a5447e34d87729fdf157c307874b1fdd3ef63b38fbd2129411e1ff9046a23b20c4445511b9082102288cc53b0e3542e62af860f2171445e1108360a22b0b6c20448279166209a889c18b06be08ec0d651118712412a87cc55f2171234e87c88d29f7b1e2c1fe81d71f7a442a87dc5bd21f5443e86e876ea21b05ec0b98026a217067c884c1d703e5441e34c8476a20b16942d1837ea207183c3d25101895217da87fc5f309dd43f60b88026a0a316d47bb873920a143ee0d4903b0edd43e646a88c086fb0bec209437b86f6169c1be50f7a15e1daa87ac19721e7170c0e150f18bce17a41da50ef8ab21cd42b750ed8d321c6a875c1e3209b413420450e98a060432873c5c3211d439617a812aa1c717a483750e18ece1eca86fc0911f2943767c888c0a1b7022c0428026a1b31ce43b750d78d9e26ba86ac19f0bd2434e20081eca1a33fe41ae483191b620c2867c8c10edd417e2ac85fb1eee1ce482f50cd8ede3fe67fc883090fb)) (q (ReplayFast.packedGroup 6 0x146c994c4a509f14c9e18f83b4a64b1cbc87d531b9ef64c6c91d532383b20c7a8ebc19d23ad27962d785b913c94c860c5818913e94c7e93d8772a21f1cd48875197a32e15ba98ec5bd00f647da887d10f0ad53dee0c78f7aa637201c41a48678c02108c4335319864e35f27bdc3e91ef54c5e3af889ea62b1e243d9424d86060932989cfc10fb93b3e14d8fb7054909361f3824d1d9d4c4639b87351621340e988827504d209fc6815311a62233bc1378e52a623098c13c8cec834705440d1530f8c7e1d52986cd2104de3b32985c04d043b19d410e49eb8b6a27aa984c04f1fd527ae2d785bd13d5120624884810b514c1e340867f0b514c1642b84c4901b20341eb4e0b9c164bbe19592eea60719c414c821ca45f17ec91752f1831606a2705d2f11c154c0639c8601245d4bfe211856ca5fb1a648ab52fb8ede4be6827861ea5ef16f443f909f0ee616440d452f5876a3e841d852f3801a0962978c3271b8d4bbe1988db6a5db0a440d752eb808e0a92974c2530c9d227e2d787350c0648ba409c89f102527b639c873713d94b9e6628c6502423512955d2ab0c414af69698496830b063c95e4181830a003c0c052e5a47e13ea971c7350edd4b861d9923aa3bf16b48ef52df8092037296ec0b1004d44fe185878b254a1d9c1d8913f0f653fd635d8ff4a5b71a0c0d0822aa5b31c9c3aa52d78156096296ac35d10621fca83fc18920fd4b4e0228feaa5a3107c2fb52cf8cea1d3a966d1b72597413c7bb52c980fa04aa963c8970fd604aa962c5fb0c3d4b0e39a9204a5831a3c38d52bf80f61a6490752bd87da41fa95dcf7725730fa40e8888b021e46ca95bc69b05e601e412452b58d8a02dc12c506b8b3616641f7906aa5670fac0f252b180920872957c66d255b1ad432752aba09e3de2954c0791ee14a9e4408855084d4a9618592a38f160ed2950c07924c2232481c81aca53f3f1c213523981da48e427c529d81da078294dc1d107d6460a94cc6cf144d4a5e1f68a1ea52b01e48d15293841e4a4641f8812a51f1bf437d864ea51b19bc222528b83aa040c0f5528990d213da943c45d0b514a16468879690cf15ac43384c8a507465c2b552818efa178293fc87f0ee549f6031810aa4f7216446452798cce1b7c93bc63f0ea149d625684eea4e7420c31047258e4a1d42938c195012d49be05380dca4db1e2c3d9526b9c320cc46dc52698efe1e92933c54524cb11442865263832e071a930c69b0ee9497e2ed84c4a4bb21fc8b79148a4471b3c91184c0a4b712942f052598b32169c0e052578b4e070a92ac5f309d92f465e78bd1046a2f8a8eec5fb0b5614ac21191dca4a703fc01351e1a3c215ba928c4470cde13b2927c06d045d493634f9156a49748843d2524987fa1eca87bc07d0d3e43da923c3170e5947c68b7887f23e1491633b8feaa48738bc6e882351b7d49062d381c6a47f21b4448523d8a36415a3fdc7fb0add48ee1f481d1236548e62ee81e0a46f11442a95235893210842b6523388421cbc84252318be21e923fec18901da1ff40d4505b8846180482d856ca45f443c2b7522d80961112915c56b109b21343cb5229a13e230a913c44d01da230c8b78476a44b1314911c5db0f2d1cf630181630e7a15ba900c5bb0e5e160c210920108e148862f884eea43f011404a521d90da201289ac72f2269486e2db8163239148660d492178b221dba90ac045007e13aa894c4e7014e44a2909c4ab0c9d484625584e6861f1d8c187872c8f8f156424f849b089610843e38f910ad5483e8fb903b22ad483600e817ca41700fc27452098cce1b7c8e9c63f0e9d416682c856a8337066c8e9520781623eea461c80310d6230a902d1f720763de2901c6cd0f2d48062c781aca3ff1084275517b8e5e45ea8fec6bd0a1212ca8fdc4510a1d47e625684e8a3ef062c0d651f58d1a42628f9c045088547c639a91ef8d3243da8f6c58d0ed547ae172812aa3d319b437451e7895617da466c1a11199478e8f18872a28b422c2169144a3cb043c44586209f273e4c2b551e3821e07828f0cf91111a18828efc4230ada1304433c86710f147262fd8739239147762b68f91111a187a42fc6010846217c2b651db8df2476627a87150fa31f4445a485b88de216c26051d78332009a8eac6cf0e31474e186815aa3a319cc22250dda1ba15aa8e7c4a90a191d5e37980e9089a13ea3a9c7570c6e1d4a867c5b10e6a180c2b790551f22164486744618ebe16c42ac87350c063de445f88c110fa3e44230856aa39b177427b51cb8bf61cd48e4c61f1f2615ba8e3c19902b54716343822ea3871af437f51c1874617828dfc7cb110146f63348444a29345243b551bb8d9e1c528dcc69908f1421e43f90872156108439785828f7f1efc3f651b78e6a3de28dac0510cee08728d3d04f061145262c6846ea1571a643ba509d91160c22843d16f10fe1a648ad507d8b7a0c22839c6f909e9415e25284f4a0530c2c1bd4fe7a10a3f6602784449f7f19a422047c58f8a1f723eac44d01ee230a3e1c02d02be02043e187d49f0b0104022857c990f068446dc0690b51235637c8718919f01342c048cd8336009a462c617210d1f0619487c09187185c8d348bd8b864522459c19f215522a630a909c9143185483e489d8cbe3f9a44dc7291f0922662db9072912b17ec82b47f58c32) (q (ReplayFast.packedGroup 6 0x47f2a3dc06908fe1172a3cc1d70f0a18442fb547783ae07aa8f5c07b23d551d670684071be151ce03f885c9927106c20e86410c72170464954718c8218e4351546f871a104aa36d0610f2d461e20d841f230d518e2df86072109517e20d841f0c1215342734e4f8836107432086390b8a153c649c6a3092d322e6498c8b04760904727539f8a96518a75cc41b0c9618e42e1857d210a05e43a8484d8e6a2132725cf591e161c147ad4c93997e3ae41198e8498ff17f49cf488598fe517c4428e4b047a324aa35c41b083a172424e5469a6723e52a33c205050234321d4c3a90bed51962b0841d28bb1d9ca2e546388361074a30c0910b921262a2fcc7f194e398c1198e9aa8bb065c2d4545b833e0e0a375c28b0dd551661fb904a9ff33fe47bd485d8a42453c42e871ca8af03ec257850e909b180c426856ea3ab14cc8ea54558c0e15f2a29c579088d068e0d18151001605f28e5c5b5239551462de875f0316455c45f883106bd513e1a9866d06961c9c3a74449809619bc224544d8016512e0068110a8930cf41da544784aa095c006943ca5db02ac97654458c7a0962a21c8a9081151063358218a87f01249cc543d8c6a0862a1dc0ab04a950e6335943780920862a1ac683045150ce3908304a86308fc13b8a06a85f00d48c4542d8d060dac114542b83a2460aa14c66b284f010c10c542581021f5c40854238c7a1baaa10c569150d507e2b48a2aa83b00d40509189a81a083a183c721029e0c1a81ac1892311093e1279035041d506e343822887af0f5c061883d8fc220f2a0cc06d044d505e0208096a82b019c115541380ce089aa08c0670d0608aaa07c0ef01d62a528e0c45f0aa10e861d091c0a81b4c4c061540b8456006c32754098c6a0972a03c067280b1a1c115422380b2088aa01c0630221500608980dea7ff019c01353fd8712071a9fdc6dd0c9d4fe60588f86a7ef188c18485cd0b0a13da9fac5b506114b162d592c4a7e71e4c50d53f18d0e229a8afc03504113d3e058806d02213b6634d915e86b70d6c7808ecd05863c721adc35b1e9e0ab476c435b85520adc771435986b616441ac53ef847e090464f53ed8362068a9f5c34d0af20d2a062c037084e3f1c06253e9805e3db29f3c07300da143a9f2c6bb0516406284dc6b50d0e426a9f1c4891f9d4f862e390a2a7bf171c0e153dd8e4e0c7a9bbc03f025a4dda5acc52f16b12d6e28e852116b52d66292853516b14f6e35a86e6a7b3108c2968f50a7af123c3348045088d219e2d68866a7ab16cc28f861ea7a7054c0578026a7a316cc9ae53cf8b660c229e6c06d26c54f2e0cf83f503e14f262dc869924b94f1e2e1808b02ee07029e2c25704ba02ac15253c3808a19a42478444a7833cec777870f1e714efe35d8671051e1baa9dec69b0d322b7a9ddce3d1bfa1c3c71c53b9851a012407253b78d32243a9dace71196608cc754535f8b6a4d7c18453b3916222429afd35f11214ec630786111fd54e3622f86a0991f06dc0be4c838d362842560c699158131fe641823f0472090c63f4c839906090411a8c8e99074e3464153af8cea0d143aa53ada75a098c13a8e56a75b398c1348ec8a7574eac68d827519ed4eae13f82791cc54ea663c8dd3046637029d3c69b140d39661a9815506453436686826f04fe3962686cd0d04d233e29d2c12f027a143a9d1c00d003a05fa9d0c00b002e05fa9cfc5b50a5e4bea9cec02100260392695d39d1dae09bc695539d84e20a14682539b83ba17da9ccc671043125764ae85350a5e255a4aec95b0a42257297cc7eb112d1dc62da92f90ee14e5e110869b1d594e5633a8216a72725b40608a56a723012410a538f8d82095a9c6c23b1c894e2e2da869b22c618829c4c3e7044237329c3c01d03054e16056925f01b94e0e8428182a70319c410b537f808e060a927c687249d4df627c85cd0c3d4dee2fe861ea6f30fe444041058bfa14bc30f4103820a040c0135377814e037a9bac72f21154dce05580dea6e316dc29b807b061242848fb536f809a160a9b6c04d00a215f29b5c6410c8e1bfa9b4d1630c3d4d9e33e86a126cb18d437f5363845e1d9434387b28b27149451d4417805a460c0f385d9039e073402b859302d6105c3df517b90fe427c8bd51a78b6a14d48d390b4a6c307dc0fd835ea6bf22c438c52ab8b6a17fc3c992aaa60b4c1444645d58baa13d29aec5ff0c3d25161018201076225129acc80510da200c30c9358a6b716f434c807b035a449c23c535981da11342c985d509ed06a62de81a8a6af16f495f517b8b7a3de48bd81a8a6ab19b43a85351a10a4d448465353a11a42140aa9351809e05f29a7c5e70bd20eda9a6c68b045d4d2e2aa90430aa54d262d2819d0a1e4d1e2578026a68b17cc0f950438b82410a981c10f1062079c1588360a5fb18f4350525f808e012c2be51958b7a4bf2440d335232a128699a81f103de067425044a780924c0a227c7970182497a02dc5d5094a129c43e888100b6113a9a1c5b70c414d0631b831ca67f37bc1cf8ddaa67b0fc40eb83b4a677075c0f753398b36169424e533788b203fc28753198a4a292a6dbc6450ea9360e6c183292631360e6c1832f1b6d4cd60e9819903d947862fd91e0a6674a4421351c783a6471a998c3e9031e3dec0e88835100e07a2997c1d30bed4cb62818552a657) (ReplayFast.packedGroup 6 0xac420450d187c6434296ac747211943463af818921a20ccc19592d5035143463af81891ef24344a91559785c25332acac7470dc21e92ac9c6990a5a1c6aac8c51d01ee534a93fc71523b222bc2c6927ea2971db48a58714ab1f129443485e10b16415aac6c63b0c9a1d42ac5c14b0a060502ac4c04929e549de3199276ab0f1a7c7095585865e39d2ac1c6390c961d42a94c6332a51560631d86430d4155fe31c86410d4155f631d86430d4555ee0539574aaf3172404b557785161bb2868c32921a155d60318106aae70e0c1bd8763064155c60fe93eaaadf1a9c714524580a24912ab6d543163155ae3f2812aaad30884a2855678c6a18f435155658686558e026821aa06b01e481a556189261a9a72cce590699557e34d8e12aabb0554190555b8ed21d8c7bf55598a5a5322aabd30720615556113822900e21a2aaa9d1bd24f2518aaa8c5bf203a4744a2a554f89123e14222554d8e0a3cf2aa5c0b704b9552622a8ffe899307f4100829a8987130c2e684c8aa8f16642cd8380aa8b103c706554380f21a6c907554187e6104a560c69b158146f624391bcaa7f045c0f0553da9e22322a9dc8c1291554e60aa8339063d54de0aa83b4aa6b16bc8774f459de63d143858f3a8d7319bc35c86e6aa6721fc3ba55318ce2086aa97c6bb0dcd54b633392770d4554ae33286a12a5318f437355278d760972a92c5990b360dfaa91c18921f5548631a86450ea1547e07684f6aa07540c9aa551d80c6024aa8dc6cf1c7d546614c86ecaa2f18d4322874eaa2b19d4a89c293286d54467a08e73048232d27f2cfe507a1543e14a86ecaa1b0a7431a93c4aa1719cc942c04b1fd50de6a81867a86ef0de41bb85a8a5031df49409284aa130a5c37655078e4e537aa82c66d0cde160aa81c6370c8a1b9aa80c5331c6153fe1fb8412a50318649404b638b5e16e45b154fd80ee05228b5d16b119153ee28d937aa9f303fc0a448d391a61dbaa7bc0ab01c1494e07d9252a9eb09441db54f38cea086aa78d039227553be08781848cf719b43a7463186ba0d84182867b0c6153b63af887f10663de41ae872f06020d3aa75d09f291953a622c8514a9cf053c18252e1a5c25232a72c4511ffd538e2da85fd0e723e4a577c7350e6e2bba278c59909e1113e39a844e85af03ac16b8128a43316d4310888f10fe427c90c54e1820207ba91bc49d246e126a431c45128ad12de8308f910c0a16bc39a856b096e218a7c9c52b08463e4c30f54df8cea1d42a6ec66d29b74f6c98a86e6a9b31e2c7dc83b6896f12dc3cb46d580ce08ba227d06110ae181436a844ea9af1a7c23c4db78c6a36daa6ac1fd069520962fe9342902b44ec85093428fcf01dc0ae905a8fa73e140e042d385e20bd44c642cf9162211a0c6c73524c1030639c9260817f03ac29982e307ca533420485890b22063c0c68841108a211c087882510fe1f9c0f28773216e04a409581cf0d361a4406080bf01061f4c40a881d04460b4c16786f503f14c0637c94d30fa21c628a9d3010b22454a8eac5330df2534c3e891d4a9a71be499454d18016003408354cf8b8a150c83154cd81d60f94a65d04d03cd45e60e883df22f23d42a64d14d0ee544ae204912b06b93d861f18189240a3de445f88cb021e212c0f3811b08113d460e883df21d536ae7b08dab0ad23d428a9c60122a50ece1ef818928560ecc82054c78b7a1dca81ac5bd20693c96706839d1bbd234e46987969dab3b541cf8f24960b2c1439b873516052c16582873916ad3ca660c8ed798961c246284ed19da23b5c1cf8f289da30e741cd8ed0a98b10742b085a8a98717f430e54c18abe183c3bf80aca97f033c06a8026a357170c0b891aaa97b14642958a80a1bb16bc86e54bba0621994a1154b9862252d2a5bc5950b420702669cd210ad2334aa5ac19102b552ce2ca85a10385495e2cc9256a963065403a54af840607fc1c0512d8b2e44b2a56c45500e951ae048947128d552ae24f8499295319a47f554a780c600fc04b50d98b5e4362a52cbaf0b51218e2ac860110c5528e48d891d004d416648088ff004d320e34c8c828f9316e430284230e6a416423746318f9218c29fec19727f91db63b685870ee9416e296869920b5498630085af294521ee39c85af05e21a6c43d9260a9471a6421190dda1ba1dd2940c1d1250143363af90cd1ef521362d7884ca9430d4c1a587270645527e0ca8089038147ee2a291faa93b1d9c3b0831ea9371b3c34c852d094a11348ec54998b8a150c31554978c0a108c88753018b7a058c980549583e207bc2cd85e90c55524e2cb862aa923151c31585970b36143c2f981eaa91f180497f540b83fe502a9e0c75f27153e7e7cf93c0a7274e4c510548d8b7a44da902c5bd2409522e2de9260a16b16cc85a520f8b7a483a8e4c5b52391416e2d6905a90bf16b442f50ab8b6642aa375c6bb0dd52d6e2928b5aa913199c7f05487833207aa952c3fd254952162de9156a3ef16f48fb54538ce6514a9f6c06527d94ee605593b8a907010c10a49e58b7a2792869c0b104a941ae1c3906a8e7b067c86945b18b621cf2106c1f5041952060c990a6a8ab16fca2a530b86924c2a891c5c12245425e1899096a7bf0e2c0cb93dea68f144c2888459268d51fe30e8535112222c438e4fff8abe3ffaa3ec51f089a13d28fec5f70166)))) (q (q (ReplayFast.packedGroup 6 0x3041e582d30fea442c4cb93e112c21a644d68753136257245a08739090126c61de89a0935b0f2c16980c10fea442c4cb93e10c12171c31589610a2e57e442295fc932f442c4b085b90d32265c4d683bd0eda27845a088c902c653c24d6c739077a2d024cbd10b12c21bc428b854d077a2684b0a89e092c30ef459a47f5877a2cea169c3cb0fea171cb08910b27c2182431585170a7e0b4c3a989ed12c21a644d683d9132e0bd47da84090e72211443f876c932f16e430c89b3132e26c42ac875f031e57724d6c9610d32276c4d6884505ea21fc7da8b238e721db24f6c3fd0ece49b437989ed0d32120439c89b316de2b8617a844d01da1ff24f6cb6510f62b82169c2d312c257e442289db07b241ea4edc6992bea26b62dc8619132e26c43af83e3031e11345ed931e92c356ac4d68b6129962c8a169c55f07fa1d9c0cb926d0b521bcc7ef82d312c21a64afc960692c31a9c4d68b6115c203b434d8d4c8ffb1c6c3e884fa8feb0f2c202961113b61d4c3fa83911c321ce44f690d1164d1fd61e5878b2c22442c4ed875307fa1d9c93686f30ffa1fd4304862b0b2a1014716852112c21ce44f68b6f031254f625485f713d3072c4f3c3e505c643aa4b0c3971c311fd64f38b650e720f943fa47fd93ca145c2a6853f0ffa1a644b082f50e3622d4457903910fe1db4199913b13d925864d9953d12c11ff64f289e7135a2d845b281890e72058c82a85cd0ff9276e304910b0de2145c2a6853f2c26276c868896113ce4d644f449db9646265c4ed961583124d6ab09c6f10a2e16fc1fe876724da1bccb09960f8d32583ab09c9e72b6226b2b08c3cb018229f2a9ec73902c654f43b6560fabf222bcb06c2e30e354d6607685b90ebe0f8c0c7935903cd48a60c49228ac17058c86756098dfe49b2b03c8af0e35485e2c49216abc31d9c0cb926d09fe16a2060d5e1148257840609603878228caafec3bd2bea2682813c57d204e4232af0c0c12aa70f2caf740c1818257b2a91c75f2bc10306afe952301821bc430386cf2c0625a4aa995f3a99a28c2aa9d5fd01821bc430395230d9e580c4b482f50a2e0ff43b3926d0de61c6445588692aa6150caf98a3aaaa71bcc0609553146d58160758d48ac07145c2a386a9147628dcb00c4a5089a1a648ed55ff87ca0792afec3cb2a4557ee7ef85a8abeb0f948615523aa462902aa9c6990de2145c30385bf096a57e4afa88af203a4214ac9804f080e554c70f5523aa4657b2afcc6990b7221fc919858d216d57ce0769328aa47030430395f314a2063c1f1875f2bf229d485b88bf1196043c418884b2a4557e6354959712f557ce1fe876724da1bccaf955f787ca387aaf9c0c10c0e16fc37884b52be629d434c95f5203a42147e7804f2aa638ec1988dc0abeb1a6439792770eda1b7c4638e1f1162101cac955f38a2e1aa42a1897b15060bd4076932910e2212c1f2840895f70f0457d55f18a3a2a0a060c0c12be20f041e58a32abe3030452095ef877a297aaf6c4050f7938b61f28e1c8183030471683cb147938b60608a8689031a9c71d40c18ea6030439a8481096a0f2c51b84231c5a110433486991c7557ae3538c831c7503062408a7501822902240c481147a12041e58a86abd3108424d4481890257a439a8601079626f40c486cf2b4957a65209153139d12062408a3d0796120454355e78a3a2852240c4810e6a18043a995e72bd228c4367818f2b4957a639a8be90b5e17240cb87672316282451d86cf0a3a4532af3c3cb09031d4c24095e58e722902240c4812bc710141c78e1889032fa42e481972bc62b1c3b3918b0d362c3c71d851d090238d2af1cbe914360ff43b3926d23161bcc541851d10f557861f1818f2a45577e1ec84089f6b2d9459385b90d321d7c7da54cb87c6063c07694caabb3108caec55dd889a4c7a8a6c2f10d364532aedc60108461a6443c55d98b5e18042b555d7832a55228a6d14d0ee95706ae085f6ab9b1cd45a15311ab9a4c4458a51a98ed246a2a7bc28d29ed57563b383fd24d9574e34d8fb322ad21e62dc8878aba303dc27b55cf88a21514a5555cd864a4c4439c8b70ab971d243a1864e9f6b0f8c7da55c985ea1a648bc55c781760a6a941c5af25054bfe2969142a09b07441ef904d03c945267e792ff088921e62b588791f223eb44609148ab8b1a6c3b655c39f661dbaae0c78b29b20edcadfc6c5096556f6469876f2b77177c45f810f1ee95336170818f29993efe2968699096a108c7df55b988c24b0aadbc3670b5156d62df901cab6717142288543093156c60c49596a01f107480744c78f2e176c26352ff8cde0a72912c85720c2489293dc53305ca4c02832c5590b7a41943b7844b24f5217e300869925fe217c7c8858d118242daad7c2fd1bf54af62a184510b8a4af4a6750658b7a1dbc46088c91f2240e42b59065035956b64359590a46721fc8b78775246611baad5c2f5135956a63538e2eab4f211420455a587ca0b8c20490eb1086177ca36522980f603b4226922920813efe7138fbf1c5d478e42695350bbe478aad1c547266d4d6e9ad81652b43108481dc72f28c505962de807b0d3206b481d876c80bf017c0e681cf00121fbc0b2559f85e21a6c8bc47c38f86105aacec3390771119623287c2ab371d943d9559987c61fcc84f810f10622114a91c1e706c2) (q (ReplayFast.packedGroup 6 0x3d844b595b912e13d860c481651ec2291a5b2ca7112ee4afc5264b0f8312442c2a68b0f16ca180c39a901d148e1d7c1f192c32b8601dc1e682d515c2289280ec69921ba1dd44649039208211a47164b65831229c4526869907c62d9490788bf119601dc087884b1f6b079c20480e905aa052271cc663041d235e46b8e39137e53344af4e39a21627943b383fd139627144af926d0e6a1a6429c82f50de61c6ca9988ae91af442c4f2854d2146235c4e589bf0e6a1d7c1f182e32b852cf691495a90a7e2cf2586d0a30b3616642cb85950a9a18242548aed0dfa568ca2b87b10f5217dc0ee830d1619235e2cc859707fa235c93684a90dfa2f6c2874e2d9c6a48247174bdb8b36166418588a70709235e2cd859907fa0c2c93688d707092c1e88586f10a9a2c1c1e08bdb0312145c52a935b12d92f6e0c486f10a7e15342df860922162dbcacb85bd031218644b5897112ea1d7c8bd8699089a200c98f85d91ee92dbe8858b0f87fa1a9c64195f6960f1bc429f854d0a2e442c57e89c9138a257c076844d05ea1a649ac87fd137e1bccaea48d7a3220ec2469c1db1ff6443421d8f85160d02fe05f8619138e06242de88d714f2180c39a88d314921d7c9618f6108c225cc5878a6c9617171483248d391ae29e439a83c103122c2c5b786a911a52dbe52b80c106160ff48784b0b94da1a643b688c92072410403f8a1291af06242df860711ae29241f1917b108a41ea46bc6f10a2e181c2df83c114ae06243b383fd24da1bccb078a6d0a9e234eacb8972817f02fc46983c10d9e062430288d717b6296a46bc5bd03121bc446b959712d9235e28b85470a9e296452a84a50d321be493f48d3817e16f430288d716161b3c5b78e2d0ebe56c44bb873511a63de2716c6cf031218147164b6f817e235c5858b6f0b8a1b3c0c486050a9e1aa42f185e51c5a101471c87b124ca0e54aaa8dcb1c220884af34e39880a0e548244e2d949a2f6e39a95a496df10143538b6096cb1d7c8c690b70e6a29c25b0c395166b320c7094b0f8b8a153c8324b0b818210143b383fd061649b436792a521e20ec42f785f303b62c3c58594991f4654a471082ff080e37ea585c1df16162cd431585970b36143c1c28b4180da041a59ac6290a0613fc2d48b351c2a55dca3a4b35880a0dc435382ff1906374c6a682b11bf12c3e36783fd0ece49b418586a91616151c37e95a30c56166c586c22b07092c2e7d1952913d31a9c6418e3691af0624378851713d21b3c46b8b0b2b2e25aa06fd25f01bd2c2e37885170c0e16fc0c485470a9e2c2a46bc6070b7e0624302917b1006219446b8f750bba177c26095a10f2d2c2e5258a47089a57e407b88c293d3062406089e925492c2621a8f8524be2c1e9b68052817f02fc57ec3c1138102fe367860501822bf44df875f07c6063c05f895f160e272c2d787352b79234eadd88d2817f0e6405f4b078de2145c30385bf0c321aa42a389c5139216e434c95f9089a200c98f85d903c52bf61fe830b07620f941718e212aee37ca57dc30b254a0ec41008ffa95f316d44b04af782ba180ca9a4af58d3e1db24ecc7350eda180c2dc88c1118e3e447d69535229e057403b81c0932b148438d498f94fa25ec231d3e1139d0b4e06c84ea834704dc78b40c185a6068c4c78af30ebe0f8c0c78463162a16d4454840901822c4c7bb93031115030616981a3131e2bcc2318b150b6a26c4397875f01822c3484591a71611118e16981a3131e2bcc0c7875f01822c3420286192216182458485b9132a1bc43158b130b8e15644ec83910d32483c7088463263d265628b854d0a7e26549ac8b0e931f263caf64ae181b2052a4c7c2d30346263c57e80c1161a442c584869913270b8c8bc498f85a6068c0608b0d22162c2430487670f160ff493686f30d32263c31585950b8e27640c489932a7a2c3a4c9cb090d321484ad4498f8a2e153429f899515c22c3a0d1c1a32bd9231622688c483470b4c0d1898f13261cd457d499381820b4c0d183e5131e1d4c4c98e250f62390437c8aed07822be2576c6090a7e524c8e7498f8de2145c06082d30346264c885854d0a7e0b8c1e08af5131e2be434c89ed81d61be422687fc93270f0457b499185c6510a0d1d5ed07ca1e2c1698993034627b4885873513222bbc58382e30ebe10247d890b693231824885872f0abe1bc4a31854d099617dc0e582e3132216e434c87fe93db0b4c0608a388347264c0d187532bc51b7e29f862a8347030416983e5132628e4304910b0f16077c2af86f10b7e153429f86df0f6227b4abf958124f2423c84289db09961a8402785f7260e3fec0ca81a293db077c08689910b721a643ba8d4d1c72232c42582b90811264657694cd13211b7e0ef810d1c4a352493b86df1c3e1a64075899093c3153c378499387ca0b4c06083fd13261cd44f689e09587171c31549eda2161cd44f68b070d321a9c70f49ed8e5e1bc4a3184d50f2638824f0c72f16161bc42df901d28c6013c8de8e1f0d362b0a4c9c3fd0ece49b41f282d3018238943a992772a421bc437f853f0a8e140cb02899293b710e4a3149b3880e1c6a4d6c75f031e0d7441a9083100e26b24d8d18d117e23240879083135b3dd44cbc5cf0c410b4e16995ec8e4b1d4c2f885e70e4a10e433684e692c317fc31047f58bfe12062da92fa85a7) (ReplayFast.packedGroup 6 0x483e3af9209a2ae45e645f8831214943be877818d22f143be3de9153005245e42d787350b8e065c3028a61012207040ae90ef1f2223048df876ca3c71d9c1fe926d070a46441dd51bf8d36283a8bcd01d0052299a8a9c4b70052270a8a6d283117e108443e844b093145068d58026a19f14bc5078a45223e187a852c18f07da445a832c66f0cda421282dc7372319414e9e08a44a0931484226904181ee2d9280fc04702fd12de25b802914d53efe438880903c138b6afc95ac97b70fac70f4afb87fa2bea586c8692b212c2e1fe92a50616450493644b78f7a062401481df096e1824851910b0a9a16542cb85bf16161cd453086991c5a148453284a915da3ea437e87b10f5203a42fb81cb03c220044018f9110fe16c4a428a35148a2f6c5864b0ba14616fc53344b78f7a00a480e8a670e6a298c585854f096d2c2e80f852d14c112de3de8029203a299c8a98a35096e294c7df8b0b0d521d7c2f492a51489407601487bd0de2145c2a78547203a298a80fd5db14c112de3de84b70a8e153c28b802914c600a480ec6cf14c2580453244b780521ef43788a670e6a1df40e880290c32298c50784b72a753efe0c68a609f4f16f43af931e9f1b410c1a3908a961716f40c486190c0a299c39a9497161629827bac5411f4d3d863af91a69b17283c3fb89c296df0fa44f64b5d8c7a1ba259ec5350a4a2d72599c8c921062be2587cfe309dd2c1e2a5842d09d12bf63a2830e93db17fc85249e9870e53fa4f2c2f7082520562ff881493b322c438b456dabd215b242fc52d10bd26760318026933716bc97149998b7255624c8c6052445263e2dc924c81832a1c53a842314f901860ec94b880530b8c060806103a200a48bc88730d362b32426d25109d1030603080c1109a0e240cb82e322f237c420282ff21be320a426c06100520b8c8bc8f5103122132493c175037d2396347876c90e70f8c0c790ea909b1a6c4eb44658a9a1bc2030d5ed109a00a403081a514a21d7c1f1818f2b2e263c171840910822114087886910fe079cac890b701d22a0c53a94990bca3e32030c02901820c9430c83e5139e24ac4938a51031216f43af95972b3244ec82082e3081243ac42088450bb2073c087883110fa21fc20b836100c2521411d8464909b00a4060887307ca21344e785bd14360bc434d87ff03964a92471d10b14f9235e02480ab051a234ea1e825890e7449452f484d8052297a409c5b512c2225c425888b1062043ca9147ed83c206b407494fc8eeb1d3421c85828c5f12a42a084ec886f195c107442582ba4bda014c40500521ef207ac5b501e30f8c05fc18f1321017e1788a16805303c405f81a501820c94014805f0c5e171c9fe819702d205741e080f514ae442c30493e114aa18ac4b686990a7214fc4ec8a5881eb1cd41e080770b5e1b3c82d8a55012228343f6896c80530f0407a80bf0b8e1824315853f0a2e442c06080f1086e00a45218a5912da4d6452a40f581e210941e080f1018202fc21b8a4307c6145c52b8a0d0d9e03d2014c029084b1bc421240298a9e0f0452d93e10b8e0694192860702f25544846800f26da1d1419180288c5f0f045214437a1ea10961e08a5a81e3030419280bf034a03c402f85c7084a442c30493e10c56145c29f91251496291c4f6896a884b030419280bf034a03c4212805f8e6a180c2d785590c321d7c1f1818f231a443c44f88bf082a00ec087883110fa3dd40f3936100bd109605f80c10ace16bc39a9125079a1e2c2e38a4911fe287c367842502ba10dc31585e90c5e1dd4048896b14161fb6299914c8eeb05bc0ba94ab0b4a403c0e382512b3918be2b38fbf148d10de301953510e621a4367884d0bb61cd428b95db148e153c2a1896b149603b427b858f23c51096060912511fe292448085c7084a145c296851d0a6618ac5238a4b12d617942f4949f08a24994a2b809129720f943d887ad004e1264710843729b510962d7914d141505a61c4905281e3030405f85c701e244945268169221618249f08a710c5625dc28b853f26b229fa167d59712ed05a606080bf224a29341f18a790b8e1b3c0b485170a6614b428e862b12ee29c453f85e5012256cc8d292650cd21ec49ed8e2082d329e436780f5142d057e37b86f5102503d6178869b08120b3c38e40f1818202fc2e3855f0de2181c0bc90f501e2152475c9455211a1e2c26b84cb09aa17dc0ec83cd01ea070c0ca88d3040655c207ac1a5064a405c1a286a7190627a47038d8b1b82053c312901f02d103c605f80c10c0e3ae419281a5073205e437886070b8e515484686732a9e06fc87a91ab202e07040ca8187068a1e2c01486a9086a0f34acb88dd12ce3fec0138251077100a6aa886a7190600a47038d8b1b8205b41e6814f0fda1fbc414880f060a18bc10740bf817e442c58389e511ae2c3c57e83c1133a1cd43018189221603c480e899881e3433c0af81610e6a180c2ac83c10312186428b853f16661a640b288790eea238c472899b084a2304464887f089a418442c88c30eba1d6c07a80f1237e1dec3658796966706248858999ab2e26624ced10b1666267434c8539167927b634c82f513d92d9637c87fc961f235c8858b0713ca2bf41e081890a9a442c52d86030e6a407452a4afd95fa235e8858b0713ca030446b8b0f16de2d9439a81890c32))) (q (ReplayFast.packedGroup 6 0x117c18b84b710f6320c7da8611113a264c506489d913a15ec3fb807f0bf60ecc8684317817e0c5c1cb845f0d4e2cd218bc4b7017e117c2e5860f0b3616643bf874b062e425c7c586a716c20ff4585830b0f661b8436d83850d0e502a18bc4b7017e117c2e5874b064a159c3c886a7190657ac43d83171f6a150480ec5351c5d3ed67da89b91426283441283df20ea50aa7dac89d0fee01fc2fe83b314ad2276acf89c0862f0c5c25a87c690f7273452e8a1900fe0eca3e3c5b90a6a4f3c447887f22de1dcc2c6875b08de11dc018889c862f117c2a88e2f297a2d6453d40bf896e1ed405f406182de0182079c1410296151408840f1ab9e03ec7c740bf817e077c25b80f30f8e03c418b8a4f07c61d7c0c78921124a024443d8a3f0fda2104422810f106221fc0f3836121b203a407b821f150a2a0430791ab135a15142288f8f0286515ca5894bf01c921ee0ef8317149e0f8c85c8a850b5e1afe50c901d2ba50c5e2e480910f0a065c9fe83fd0ece0c5c0e08a19147e49b454286bf0de6060c43d800b001a013c02385170932050c2288110817f03cc3e380f11f6a02fc2da905f87ca0b8c20488491152420c0c790ee817f03cc07884b70f8e3ed485c80be935b17240bb8b08817f16d41f280bf135a1fb44228849115221fc84192170c421cbc87540bf87ca02fc5184fb58b92024425b8785032e4ff41fe90df0382057418b86bf030601342da8fb51412417c50b4fb587ca31d45ee8dbb203608cc6e646bf8ece15940a981552316478a18bc19707fa1d9c590926d0b9251943c2855f2246183c7ff9549278e462c2298ffb0d7a478c18b864e81e329cc07986bf010a022c3e384b701e244947da9153832e1d9c1fe8b2124da1e142af860f0b8651942d48ffb0d0a117428285f68d7f1afc078c5b501e2291a35fc7c701e612dc89286bf1f6b29c49658a71146e28444d8c7392b891afe0cb83fd0ece2c8489285c323564f1c4d8946503821a9c35f4b21840607fc1c246bf87fa1d9c936855f0b521a147ef860f0f0a2c840a1854108ba01cc1c283170db21e943a394530c9e1afc2774b218ece157c2d494c101b2009c10a807305f2221450849b187fa1d9c936855f032e170c2d48fdf28ca4f1c30787851362050c0a494c101ca0a5c14487a507622c843a0874704064a3c5ac4b218d4e320c71749b18b86157c1fe95e10aa10e861d0835c914305040a580e90a2e13da3e3c7c714ba567c50c47c7964203cc25b87c71f6a22841de89b0a1d717f48458a48936316d487585fb0bfa28f45188a3926ea26c2875c6211116043c91d8a309143024485c90eb114143be7bb8a4c9143074487788a1247621cc1df810f05aa222c5708f77145522861ef81d1149a17ec4508409077e0b545708a1ea1df292495d8a78a1d716d42fe86211116043c91d959f14153ed63e380f30b9202449fe83bd2b3e28223e3c4b701e61f1c7da89ad14853ed625b80f30f8e024451990b921d643bc4458897021e212c52b854b07ca290c0c78fb4a1df3ddc52d50eb896e03cc2da85fd0c42225c425888f10fe222c41887c707ca1024875818f0ebe0d843b98239141943ae1788ac88f8f16d42e48091032e07040ae90eb0f8e417c52d47c7920a1724a328767032e02442af860f23564f1c7ff95492316112c01394c121de1f1c52b50ef94b212d42fe8621111621a45a584a52ba143ae04885c927fa28ca866c5af0e724332868c5b515a20b7c34d87ed07ca1ffc42485cf24e51f0e3e1889096432c845abca55077a28da590c0f3096e295453983df03a242e453889238bf622843f6491fa7661c6a3e1c8b116a503ce25b87b501e5073e3a595b481e72c844e690ef164203cc1f28a3f21a22d5c52740f3a1de0c9459085bd0312044c30c83e505c643ac20481cb039e210442292a5123e248c0878831213e293c0f3913b035a1d7c85280f30f8543be59089cd1642062417190eea29b1d0492351038a96051a877cf5114b940761788a189643278c80e8b2107ca16d45ab87ed1152063c4df4b5787fa0e5c7064b2193c62d5c590501d93c62c845ab89c1077a26f24d6c5b507c626c419589ac96af12dc4cc8b569c5b1ec470e4b578b6a3ddc31089cb0bfa1d2c84589c696a71a6c178871a96a3080c10083b095c3152c5704b4f8e96440a5a5ca590a36295a590ca73138a278e0c489992686173c4f34999912e212c3f6c3e520f51dbe0c487ec896f00a43b78add00521dbc25b8b210ebe26645ab85af0d3648223f3c75f22f2263a25bc76f005226645ab84b713c61ef49f085c7169e18045a88b4b24c22c149fe87e702d12d460cb8b570b5e02442e493fd03822b74582815d0ff71a6c3fd4b1d9f5a2242583c46f1f5e42da4ccc0290ede12dc4f187bd27c22d3c378854716a6153c5a585170c0e170c716476f8ede26648a94ad980ee05740df4999a7c21ef23e3c4ad160d1dbe0148a630f7a00a48a990ef13321cd43b7926115b11dbe39a8605148a02442a785af0ab2171c30c818f0ebe1f1c3b7868f22992b664cc901d00521b3c39a86a715ae1a6c71d83791c6d2666877901d00522c745a88b4715b21a64367875f05be26625a8c7bd0d5217948a980910a9e00a480e90ef163a2b6434d92230b0a476c5a89265299e56cc37e92298cd21a8a8edc6cf0a3a12948ed52238d36) (q (ReplayFast.packedGroup 6 0x188a27cc0ed1f7e13e28edc0ed0a4e514c31183d911161ecc08788690de6476aa49c537279d514e2938623239a222aa1ec69d28fd50ae15095310535502e0c290750c45359e20f841b09dd332e66581211acd4df62b28563063d4d663f9909f021e223c9ac5375a47e13da9b0c4a929d14d6e29d9294a6b34d0c2e79182902b16dc40a51cd90d2043c07681e703ca163c8e653258b6e2582431c54510c546e621191b8a63f0124a7b513b8b6a44ea981c59b07094bee2cf926ca3cb17f48f2885ea5c70f8c20452d18e8e1e92967c4ad0171227644e87430c9e1d2444e52cb8ac24b427a8c1891ea14b0e967834aa57f14ec18449a38a6a14ec4d152bb8d0a1bfa959c6990e2949fe2b18754862b0c54a5a5279840653527cbc0891f2d49ce15c81e6a4a31504926c4a90a212c9e37287a495e713ac276857924612bbe5778b270e722bca924c7ef10a5491e2fd856aa48310ec2be5239a08640848455235a086422c0ae9324884b16d434c887b0a6a223c2129086a4671bcc38c51dba3b6149c91c51eb81da47aa8f7c07b23dd482607586f923d748e48edc58f09f546fe07591eaa31f01f4653517f8e6a1daa8aec3eb13d9217e0e8885ea1d712a429e9264a19f01ec0955041a9de222a80ec5cf0c3d3d86402810f10da222c9be485f81d64aca3fdc31502b503c605f876f10be4f84534885f1ec2150428b80f1017e1a6450787fb14c93d86078869908be1a9c80e4b478e724b1482790aa968b32ec73e82331d651fee22682df208112de34c947e81e312dc078885f1636152c3b78b45168d12de3b7885f27c202fc534876f163602442e48197038205740788b45017e28d453387fb141d03c63b78b1b012217249fe84b710be152c5a293e1017e18648758a4514d217ec0c780f102ba1d7c2d78559141e46fc8be931f1182112c7c8923481e316bc48493e114d202442e493fd148a45442a5939f293e44b4507849922fa10c44648027210603c4962852514c92d1e2e48091071e44c486f85a5032212642188182968b217c05f8b450a9629825a2c76f0b86217c58d8091211610b48c74b1b817e298256bc5a1032a42c255fc4570b51217e25b80bf10be1ed4534485f817e298c05f861b10be2b5c58d8abf29c6299a580c69f0ee52afe2da8b01160614ac2fe84230c3e223c43f916f22ba2afa58dc61b15ae02fc5a28b471ec22c6a5a3c5b50bfa186c56b852b0c3e1dbc25b860f111e170cafc4b45896e02fc3b7861b15ae183c2e181970abe1d9c2d4844b0d32298c2da852b0bfa187c44785c324652c3698386a295ff1694a55804f09312b5e05f8a69017e1dbc56b809114c12b5e56b80bf14c51fee2da85fb0e721fea56bcad7017e17f42da90ce95af217c2fe80bf161a2b5c42f852f0ede1724898815d017e2bfc8e48a3495ff02fc5334ad78b6a2bfc56b8b47168a1ce4877c61f169b413cae24b0d8ede065c2e187670abe02fc530918b0bfa16d4532852f0c3e2b6e586888a90bf02fc3b784b722fe43bc42f87e715b52c7e2cc924090bf2d3485c8b550846117c58f838910be06fc56d808b0d3e110cab7485f969a42e45aa85b902ba217a8bfd0ef0b721dbc25b80bf22fe298c295937b111e21fc4c78a0ea2ff476c85c917f037e01dc2dc845f168a1a64531937b111e45bc23c842314cd476e1c48a44a2ff057453191dd14cd45f634d9156a2f31d7c8525151832205bc0e050ef8ede12dc05f90eb0b5e298c5348a610a5e4dec447887f237e02fc3b780910b924ff48ab8a44a1d742e453350d987d62c5a868c0ad01c9414e84685830b823f3a7dad2f7111d362e2fd81630e7248625a2c5350a5e2d123e3c66f1fd51dbe05f876f237e283c1cb84b70f8e298c30887b514d2384c353854b1c2214945328451239e12a437e901509ce10bc35147c78efe1ed44e190d114d11dbe25b87b5017e29a44e185bd237e283c25b877f21a2298c3e38a670bf63ddc6c5888b111e2244530810f10fe427c458948b0e5e414c308877f0ece1dbc52983fd1f6a4a941858f8b03b60ec43728fba8edf152c0c481d1285607843b783d901d20b543d98f8f0de62994292871a8f8f298c8df83250f22159c3a5908b14c21f1caf550d18bfa14bc41293c11122291445882df11321c6c52986f31f6943260aa905f809a060a3ffc5b907ca0b8c3ff4fb58ece49225b0c04f28a52cd629a85b90c1e421a585c84921064f3a4d9c7671615264e5268423149121ee29a83088ffb165c28747c39052432218bc69922fd078e2be91d1211902fe05f8317096e078c3e187fd0f0a117c3538c83234e14d43ac93cf07fa224470f87b311621bcc4d941e3862e02fc0f184b68ffb3d8450541e383c61f0e3da8a1883c716e422f8c83141a14d40e883df279e222c447810f10fe45440f1462f8c220364372862e8d7f113429087fc862f0c5c25b80bf0d3e117c4c986a71c261afc43d838e8d7f1ed43bf85b9217244943e1905f0d7e293a3e1d12507b20f8c52791a70f861d648be4993862e12dc3da877f017e1a7c22f86a71c262cd41c787671326297417885350f864f3c37988970f66212caef47c38a6a1f0c9e74b2390fe2c8a59ac69f08be1a9c70987b50712567c52e8f6114850c5e25b87b5062d227618786d90f490c5e18b80bf08be1a9c6418b6110f70ff4afb4317817e) (ReplayFast.packedGroup 6 0x465c3af8b2915e20f1458c459381220bdc5708771127a51ac2c98195032252fc54d814b0a8a065c3db88a0953717ec2fe8a78914316d417b814b0a2e187c2da888f10fe2a6c445886905ee2a745058a4b1492293434d84a50e6a47b44504a9d911e21fc3af917d1336285a54dca1b22fa29422c9c09105ee17240e0859301aa013415280910b9207042c9800b009a0bdc06a800d05361aec54ac09101e6520412e4593952a18d404882f715c217243b895cf0382057486f838b071a060c00e856502a612cc17b8ae10c362a6c3c886130bee1e2c2c98a3d078a296a2c9c7910b26472a54dc7b7153656ec528459395362d2c1e28592952b437c1c680910b9207043b882f715c24c2454a8453093a4c1c2b28182952b437c1c680910b9207043b881830716005c117821b01220bdc57085c903821dc498490df07160e3435188850936145c3db95bb141524f63b8809105ee2b842e4863b0c8600440118feb12620e3449d8183038124ee04886a3267124c604886a328d11dc604882f70ee2278449881fd03fe190c31d893f0d462212498c77103fa07fc321863b0406024417b8ae10b922a541c6838b0d464694442893d126224d449d851d0ebe17f49778480952b07f40ff86430c76080c7ca81bf02f21a8c99c88851f32382c4984771a8d602448d5855f05ee2b842e4952d01aa033ca5f900f200e06540bc90df071656f43b891230c1e56ac7cc87832aaa0654048855f0b9252b40989557093d1e0e14e87a51f161e0c12e477181220bdc8d5952d297e2a4c0ca90df0716401c0bc89e115c21dc454a95b9153a17f42da95bb14a2292c51880f7094a1cdc30f87f5111616349444a9d94fa28e452487370ebe1fd254ac091235654b4a5f85c901aa033c80781950a2e127c24c843315292a6e53e851b15052a562af8b0c8ee3024417b91ab2a5a52fc54985c9200e05e406a80cf201e065486f95bd071602ec4f0855f15c256b43b88517029212640368f99152a2aa454f8ab9152e088439b8e9f1ca208f464c4a9593fe146c4fe477181221dc4549c54529f11dc650187710bfa17fc53e4771952a2a6c5498aa50ee22ad254acaab260a12945538a9d152a1dc63af87370d361dc2555c5b51556447c54c55ad81fa5554a58552d812246ac17b8ae10b9205043db95ad071a54b4a1580b1201e56f415286bb0dce10cca949031093956f67f1821b0cd61272adcca89147e2a0453d95b9143156ee2da95bb14fa286c88fd11f26f556ee2da875f0bfe1fd430f8737111e282443f917cab731cdc37c86cf0d36452aa96c0910b9210d49e381770b0254b499c55ad81220bdc0a081bf02f256b2ad9c7370fe956b6aa09576a6d316d49b455ab8122172424c849d02621a8c34194b0a17b024485e53058d9e4c1431152f9a5f204a26decdbd1b7156a6a9882a10429569616f8e96a1371ee484d87b7148228fc51885ff141216d48be88c92106187c29d852512d2040451d504f8b6a1a6430e904f0ed5568e0e381c300c601049e955a180865676335821aab3315942af8182a13741c40e9948103260e2c1fa81d503e255cc03681ff2b32567401395a10082071c2e38a3f290241c40c9838b07ea07540e981f12ae601b40ff95992b3a009cad08041163e013c023815d203a17d42f985e9213628e451b91dd1479426e27484ef21361ecaad0d07103a6064c1fa81f129020e2cab9925706fe0c8431f88a6ab3b192c00983210306495c1bf559983260fd40f8907103a652041c5957300da17bc2e195978d1608aa3e9c5c302ee1f4aac0c0d7029507a60e8818f07d207a2ab1c3492ac555de767804d2a62086c15086352a3f02c412e54fdaa3e53f2ab8c3ff03ae55be3c595c08b1316242c78476a79b075c3c59095240e0eda9b1d363279a06740f950f98b8643e2584c5c116113c9e361825a9ceb3c9c1938e748d6f1aec35b83b6aab314342888459020d553e34382f72a973eeca9ec015045554ee01980c2aa6b0d14a7955338142031aa91ce5d1ce208e4723551f84ea0a0413f8d1ca9fb53f413d828519dd53f6732827919f136f66f8823f1c2535f66e38d7d0ad236f2a7bc68b250d1efe361825682cf1efc0b354f183263e52a6ac5fd0a62188a27ac8ab116a21a48418623061217342c284f4a9a7054c0be50cf8a6e433aa65c40501e152461f0907a9f7f0404a4885e50bd2143c2d281ea90db0e2c86f44f98a4e21b44458fbf09f152f60c981f0a97311ac21354a7874e3e1a8c1c113134614e45a44d959b520cc46ca509d8d7640621d9c3df03a216d41d991831ea2043c093909ca93f48ec83a8af8a5874b0c1a751eba82a071a80ec19707163e5404788b2834306841bf4f6183ce07942c4901c90db21a408791ea900b20147b0886d0b0a13ea27cc6230612173427c54978bfe188a2e7d1cd1116173aa47c019003e041aa43c51d29a50c560ec8314a48f16ac9234b638b6a2d8a35cc4cf0d71514e2d6948ea70b04b4a5350078b92527a802c1d3290d1746362954a86eb0dd41d39005200e097202dc5d100b5421e2dc9086a693157c9c252a18b7a4a8287bc5b921ed47c62d691f088c3062c23047c184de1f020ccc199269148be2d7922ea4bb16e492e506996a241a290ec4ab0d8d173e076852728a60c242e785cd0b0a079490e951e89f3162427c4fbf8b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x50cc6d9825f2c2e013410a83431bbd585eb0b8c6f286636cc12f8fc31bc611ac018961b0d9235fcb038ded9f86378c32d80492a2a08546f683250ad2402442988b90f261cfc3908ddf066e3772b0bd6172c3709ec6ed5617a86636cc12f80430d92581c09c9616ac3301940da8092ac2f2ad406e54338d92584a816c14f28651f66053902c810720fc3ec8082ac0f581c66c827119cd58566d982711b85584e14082691bd158460db8396ac1f01149465607850a09bc6f4560592d21cdc4bd560184c63362afec25f0dd957de12f80e2abdb15a401d95eb829e1c8419687ccabd357a413e82731bb557a66f482651bf5099e66d8ce704ce3362af3c07b0a721a64204884522de427c2c4c589153d578e7e18580abbb05e4ada517b831645ea948c66308524a4410655dba60a505a9b7c05126dd574e44d8320aba31cf42fa9158ab9f475c2d455c987161d9c1c155c1889a148c27d4b0b96161022addc781183156e6382870f18991e063c98c1c861f1e0418751e18e6a47828d7cf7d07fe1e2c2d391af03dd56b60eb85f6ab571d043c28f6f07690bbe304853f09d104ae177812aa40317042c041a7a40205740d355a78c1e17daacdc51f1bed4be697c8622ab0b1e443de55778f6a00a2ab1d09f2b4d27b60e889eca49717cc2f4854b0862035c27444718c221b9492541ab835611c27ebc67507620cfc7eb4b0d8cd62c32aabc6752ac5551610181ff06f552e632a94b8aa5b075c3c583ff076d3ad676e82bd1d692d16a968e4904762d12a96c20504822d12a93c2292836566aa7cc6650dcd53d618583ef20520ec41a694f19f9a104a451c69b114552b62a9908b0aa951ae2b18320a8d3065c1c181c7038651660339416a897064c0f54b6581de2d9299cccdb022a31c2550c3e507c20f745504fc79f8e032a998c7670b514c160ca88da85070a0c32e918896bb18cc5ae5301aa2e47a295dc5a90d7a4aea56bc19115ad4bbe29c86991e1540d634d9034a54f16ec978529389161a9a944c10127954a160ea81eaa4e300f494984269b2b365419995849cd70cc47355249865639d28f6c1551ede0fbc19051eb8112023c40fc0271ff653d2127c6110dca3e2a001c003103e07e40008007049d000e7e0882b00052da65b49554a2bb064ca3b46f5a13e2a7a36fc19706fd1ace30486de8c630dfc3b491ea8bb307448ae43e3871651620e6c1890b7a18641f1875f25c621cc1e595c3108221242ec85dd0bbe07343998731021e20c442c863103ce0d8437a86cb057a1aca8f3d1e70c9d46be8fe87b2a23f447ca5e4c978b8e067c3b384010e7a4354a5e90450bde18ac2d48501192d465e039822aa23f568c0f650c1912e42064259490a03706540448f94a0073e140f14fbf8c0e3e14aa84e6d81a6036c0134e51a1c21d9c9f883849b4b10549534d999b3237c4131827b04f236926cccd991b720a04134827f1b4b38546ef92ed19b936666d28cdd04de0a146ef8e1527ca351c6cc95449b4b012410c86350ce2385413882851bbe4b5c66e4d9985820b1c6ef8fcd1b95364e25886c70bea02e2686cd8506663862676c487088132663538667235e0cec39386a3260e17043aa4b118b360dc45884b7197ba16a25b4c37120352d2e12f82f8967f19a49424b3b827a0bfa312c2810c492ce61cd839f1bc12cde0518b258d5e07e258ac66b1fa92c46116822f00e216a2136c26d0c492bc606e80a903d52ad600a800d012d2ace147942895632ac41978331064e3692558cab106520ccc7364ab19b260cac6cc442b8232336a19ac015001a024a05ecd0d050a09c46764009866a15a40fa865f082a2acc10780bd1562002205ec0bd085605aa559c569101e2ac63f7816a892312443534a9f8b76430254ac6cf05c64c024d6c19f0ece45641c186fd114d24f62a38fbe9277065407e81ea926302442e4860d085a410c2a589ad093205c480780d123f122860e19271037d10ae924842a8ee30d047b7429f802e007408540f3853e03cc498946b071a24f43b882f7081a0ec412882530b262a5406a8ffb2545164e00580170306401a14fc93128d60e2c1c6893d0ee2024417b8ae10b920a7c2c990070382064418f86370c7e191449d8fe31fd60a6c0068a948b27024417b8771127a24c41c6946b053e052c2a2814101e652041c58ae10b9205547b786370c7e1a8c984849d08aa512c0c1429f81aa400c54f40f3926251ac2c9893d0ee203cc54f815d053e0e2c1c687b915e22c443af889f0f6e2c5214fc93d126251ac0798a9f02ba0bdc0488ae10ee2164c06a829f07161034450888115661eec2a7814901d229245588b3b262e2cda558d3310ebe2ac444f8ab495672c945598b39219a2da254fc0910b92401c0e08191297d22861c6838b0f721edc54f93110c021a6c4504a9f96e20f1459f429f8f7228620abc31b2102055c0e040f38f6e024417b814b0a9e0504074893128d60e2c1c68593127a2b842e48b4b22ce401c89681c103222a7c14f95bd001a03ca14fc29f044e221214fc487153a014c96e829e953f2a7c54b4b4b81220bdc0a08931071a55da555c29b154f549c1524aa582a6077254fcacb158a4cc45694a9daa5240c2498c2f701223e540c8893d032a51aca5f814129e206fc3b88ae101e60034058818305360a8410987c712621edca9448a18b5e) (ReplayFast.packedGroup 6 0x1c147ae81a31aed354eb04892d00360084012801329461cd432586390e9e51940ef89170212237c0768d52ac2f1ee447c56098f6e23e6a3281df0c8e03c400d80210212245c32088df01da23e227cc6f909f1173e29385cea8cb51941d25591a8aa0d1ca31546591de51942d386470c820ffcb0454659efa23baa2fc7af03d94dae3af818b10f94bd684283490af94b2e19e833f0b054806a7e8a06a29f0d041a389e525e943b620d8013004a05f4ac18580874b0e944834b63a12a255e2d38f7c91d7517c5b1895691c323ac4704f499afe37ea4a8c7b912a13ad62db949110ea04122c3c51b0bfa161c2c6861f247e415a2e7c3e50b9d35a634e914e92af106c20f854d0c1213a247cc6ff11f104ae03c812a874b0e9448b80130c9600940108639003635a42da85250f6e24b42ff861f111e21fc4ab8eb52ce65194a51874f0b921cd4abf93b71c753ad649685b50bfe187c447887f00260094010801b11d23ad4a518735291623d275ac8e9125a16d42ff861f111e21fc75a88f50836522c3fb872f2402243a75ac8e90b6a24b42ff861f111e057447a869b25ed255e00980250042006c4ab90589ad324943dc83a496c7036437444f38b82183c20d8013004a13cc2be495d9a82350c15f8d5092b70fe48d6492f8bce1eca47cc6f91aa10e961d2891700261584012841d0042006c497852512b641644ae88f911d125760098025122e242c4978021003614944ad90590b6a0c24445810f20ba23bc1e096671259256e2da830912b3223c43f8957a2fa23d2497c3a5125e393c49249398326437a497c90b125e43b4492492f874a242c49785b5123a237c2e092bf111e21fcb3c85b50836004c2b08025083a008400d860f0afa4214397874b231a05f4a2e9058925f242c48b8013004a008400d85fb11be149417a8623112e212c1e0892d0efe24bc82c83db081124be3b389170bf6476cb3288ee91f31724a2e44f3acea42121d2c90b2cfa0e9427985e1a1720ef447e44f3acf659f41d2892511d2183c212890e874b59ec1d2890b122e1be44ae85512afe13cc34c936b1eb513ce4ae855112b625644ab92c5111621a448b93290732191c01086410036097437f83dd2b223ad47a4892f080208ba1d2c3a500260094010801b29450e9648785592cf6242cb3e8b632afe245cb3f85fb0a3e187c44588911162585cb3589170c220e6430b841b083e191c325802500421a64b4084ef09ce036409e813111f2096c3bf82eb2cde4b2c49c8ec91ad20c8c0e584f31dce0e942f056818d920b8ca3f566b8c22106c009841f00421554b355617acfa18441cc9616acff59ec492567d8f7a59ee876890aacf30f044964fa783163e9ab3bc41b00260094a2a94632ceb1d2c0be50ed87821ed449649398a4243b2475c93911d53ae63068eb8ace7158420e85c328b959c62e1860f0af959be32386410dfe5742b36c73512a54c2ea2a930b28c546168309184acd713a427386e501b959a62009467833e07c249cc07b00f224e27c9c5ab1f2539d659c8e02817b519c05e4e6b9cd639d2b30c7852cc1599e3bf96658c8e190437f9158acc7170c2be566183ae4b2a8f0c5b523c158ee3038eb8ac2f1dfcb0b56158b8658eab09d6132c29597e2f685a8a30316cc8c0565d81ae02340a5565b8c1e4212913c189244d5966336864eacaf0a1ca13517f8b5a1a648bf5655822e31629a0c38d21e705e48794e8fa682086a4a1c943140e0d5411083f92c3e3a3c6e64ea191360c7a747c3e707f23a3c99d8a209d1f288485493cc92870fe4503820103fe080cb2a89431d1e3a82b2ac2010406075cb29c78b077559463af9368ac9f1844880564d83d617cc849564b831601ec2dd9563aac606b2b24c75f05ea42dc7d892e2ac8f1ed45175645990e3e14049474380f61a6429c90b7118e23247d690390b110c3e3a1830eac870e0cb20d3cb27e25742b1fc845292158f69ab80beac7705e42c056398d3e42bc580522f8e721d7c91756378716498a318c30b0c6240a289fc3f3227d1f46226851905c61be4ac987d120ad44be3dc8a2295ff0f0451049e193c2442c2e3854f225e024420881c715fe06faad7c72f2bb902fe05f8a24aa030ffc99d40bfa2161ee405f86a90f6a1bb45118a2712ce0bd451786cf2b5d02fe3dc910b0c161bb45118a2f144e1b3c313950112ce58dc05f89f0ac6f442c30586ed144e28bc36786272a02259c49e8a290a3a38c2a7ac38729e9589eb1391f3037d53de9b6821ca44f16ec03d9226a5a719cc9694fe99fd253daaa8c025002605f4aa8532f8aca4cba0e4c1c907751dc63938770ac6b31cca098dcaa18b431470056338c7e1da4190837ea97300c4a5c563187ee0e0ab17cea9047e3a52b16c54b09d945b603f916cac5708f46d84e8f84420f9c1cf8e8e9d430884750561d84425872b14c36b2835589e0278442ac4b135494656238b6e062c89b4807906a201c0f441bb837606cc2d4562185be37e2b0fc2292832089c320800b094158761818ea187ce3a82b0bc021004a0774965556b80f655ac54f5433a1424bc26f6c18302fa378e2e190849aff09c4a1986c904be36ccb0b845f2c3a378c6ef9607009209ec6ed8ded042a0d0c6bf4ded807637b2804c03b20115876a198db32c37097c7e15617a86636cc364825f2c2e379ca1c9606ac2f)) (q (ReplayFast.packedGroup 6 0x2eac104868705520f5c407864f054a0e6441d866d07a20d44203837517610ac61588ba687af1a1ca9e8f8685531a1caa54213855209945e982010d82597410983d7178e50c4903828f2b8d0f5e13c8345066e0804360965d0abe0f5c3e18bb514560ac42b48fc317652ed62f685e3051e1e945fe823905622ed25feca1b05621e4c5db47c385622ee21ebc2010d82597419285ed0bc6481c9fc828f07321e941eb8c530e1e313a1ebc3d7184a309c11c93f287af09e41968829106e0f543c98be4842709e415491892c5209945e98345066e0c946068bbf17fa084c90393f9051e0e64604832d0f261f0a109c27904260e640198c0d17fa2eac19690010fc220ba109c03304f20c942f685e304264e3c7c38c0d17560a3c04f81170f4a30243c98a1b05b60f5a8c4c2a9066e09945e983250bde17b41da93f9042609e48c48c01177e2ff45d5840700660e6cb179000985b0e6c1ab8a4284271b0410085630ac21a1c3278213271d0aa6aff8c2d04ca2f4c16a8279080e0aa410086c10ac61584109864f0d0e0abc5ff55ff84ca2f4c10086c12cba30c4aff828f2c2d57fe36082010ac61584903938f175e0e9c158834f17fe19d4aff565d8ac6158433e866b0c9d571e3878bc8a8630ac45d25189855e0ac45d84be7979212fc5e24bcd922e281a154c41314450996b2e826517ce59bc19b82a904db1ec45f94265acba2f9c13280a3064a00d4ae3826d17860cecb3c8bcd0cc24622136c0350406099405183252cde0ceca1892ad2cf254ec3ee8fc104da083c3308c52acf30bcc5035431a8622f8ab3ac437041e1984627566f85521ec461655c7840a092c16a95c6acd700d40198bbca8cb12eca32565dacba2f5ab33cc370ad230bab32c661041d59761cf85ef0bda092c18083b9177609940518325141a0b7416d953b2c5f20f41e852af8ac6158495756178e1e30cab04c23917ed57fe343864eabdb0a9c5be4be7855a2f9aaf0c2ad17a557662138fe588be1a9a598c40707362cc2416cfe5105957262d08595038d56fe2b48b12ab33157c2b2905eab1f0d8c1db557f808a1f1aabdc45f01354ab633e92acaae719a424c53018f3e4c02aa8d0c71eed4ab62b185610cca4ab2a91c6b50dfd546e02395988cf71e7c33d499d807e15842b280a7133953b62ca85f684fb09dc13e8bf8a9b3097c17e4c3d897e30f2a32c4bd188150fe00d8021020d4fa683a885ea2d3167428385f69a5321fc84f91689a47349469484b91a45492600b801d020d39ae9248e6aa7ab199c3aa47cf8f9e1b5a316c62d03f14f3622f928c87571d9c20143a987560ea20bfc15502fd334e6698d16a54718d431985f109521bfc8704b1183ae4a8a473c2e305ca239a406c80d041d00e62d38b10801300e40044283806a0a0a9ddc3ff279905ae019816aa37314b48dc514d85ca4532887c603221d35de01e8d76a5e316f4978539f8a96597232fc65f2bd94a4601e9290a05b065cae44fbf8b7e3efa549c08715253e4e2fe8f929feb0a3c7fa432d865a40b2804c6b5211104b6096957a8c4b0cbc3124e4f8cbe40223c6c78d1c9d4a763c88028a4f7010ca9a526f852650e2920c299287d482605b95bea30f461c0884419914e18f480c44178c32105a02dc41900b52276308889ca3df16e48f75201831653b2112d5450449421e29a908695e7183c57951b98b5e46e28f1c5292411477e3c591e2a3ab0ff4af0514f8c2e563a8a6c0ef23a9443e2d7910e960316e458050bb8b7a42ea75cc0ef24f53aa60ed94d89d3318048ef487b8b6621ea727c7632299392638d93b32589391e01f926e9c83028c7e34d778cc64ccc1064d53809a0d0c10a4c9f9ce208ec7234431886a10c43094adb8c1a490255ccab915b6398411c8e7c95b708d41188f0a95733acc74c823f1c912ade55b8c911d2a090c7544ab7956e08dc11c8cb2956f327c11d8ef0922f2adc48b9522956f58bc7234917846208d477848f9842e085431a800d04b521de869887691d738c425f8e26918719749f448bda77622f438287091c6d22f66fd87011bf121de0f781d504a920260cf95728fab1e4c72046f5956e1cd455c43f187e2040499d45db8a9a525228cc183004e065445e44f781ee57fa1d2c8852401068e323863911d50446b04841b125a068c49281110e5e1cd4a31891c822323e43ea891728ca0e94b048111034624942ed86f501ee244c4878519089a23a40c484a50836008446184f710ee21c4aec8809123a07840f3945528c655440e583d9229d1bd60888913122e1f544878519089a5194b0481a3124a176c474818911be03b437a88c28fab068c492811112265824496946503be245c32380210c72006c3738e4f0d9e042446f80ed1a9d176e489892d0c8e192c31c963b0bb61d3c373951a8bb7106c39787370e6a23f4b0a891c8347245c0889465122616d456d94fa8223582449683a528ca245c20f85612c2e24940d188e915f20624445810f0222237c6a9929d0c1a072c3c585f68223585c49289170a4a5824b0b892528ca068c0ef89170042006c2ed890f0a96044407b8d4a8bb724b457c888b10d2043c47481890fa9068eb04892d2c2e24942ff9465122e004c3258025004218e400d8eb90e9e528c39a8d53273e243c28f93d511162234434906101ee243c22684fb09ee176c3cb93b72afe) (q (ReplayFast.packedGroup 6 0x70cabc81be96ef412c5b4838496eb19a4333908496631dfc520486d832e21b2158c2b10efe2cc45204b6b8bea1cf2598c78b2c060ac61e582b08f8b1dfc3de467b87ba2882203ca5b07be28021bac5c3204d0ac63c5877f2bdd0a0e01695ea84ef1594a354265a8ca30f4623421387120712019c283042609945e982010ac615842ce859f00661aec15884070cf60dd413b868d2cb20d4a33dc5630abe19ec1a84407842617b42cf87b2860f158c2af84068563084c2cf85ed04ca2f4c141803305621e7c1a983510f6609de2b1856504ed0ac633285ed0ac615942cf826d06a60d443d98277874e0d8c191426d8ac6157c3a74033864a00cc141966b04ee09b410488110fc2084c16a80bb054a0ac43e280bb0bc617ac2af87050e2231241838a27019a13bc09093d717151f1616a80bb054a59ac2af8c510e16311c3e293d705522e2425a812101991f162af8a2b0ac631041eb86630cce1d3c3c882e310190ac610982b11dad0c1e2af84b5097e310c154c66919d909b6141821317f609b43848bf684fb12248f9426d850609b410987c484db0a0c1098bfb04ca2f4c136868305662faa13bc277050609945e9827d04be084c5fd909d05510a0e13c82830066084c1328bd305aa281c14783071e5120b63af910e880f1e7c3a743d79792314c2b48c40860f0a0c158c2132b710a0e05d8283170200cc10982b117ce101c620855f142e15a4629834518650ac605d85e3050617ac5c084ef0066284a141c26517a60a3c0198279140d00ce109826517a6157c2ce859f050600cc11b827907ae0ac4598828f0d1a50a45bb9301060e2e32158c033056208c411b8b7b04262fecab0870b17e90f5e019823104260f5c3e2cbfb0e0a2fe21ebc03304260f5c1598c3487af00cc11c823704260d141eb85e30bda1e9405d85eb170213bc4168b890f8a2e32416c0bb0bc617ac5c084ef0bda1e942af882d1792314c620856914f25194ab08c46905b1f141598c548f8b1e4c53e8407897e1c14621403384f20a0c0198c0904261c14605403380660a0c5df826517a6157c1478fc318063fd43cf941f181900ce141855f17d609dc11f823d180e2df49eb8c03006612ecab08c0480670c945f58bbf0066198c107881110aa5762154c2b9175109b610085630ac209b2141c2a905060c9413c87c50d062daca098355105a2fc41b2836b17de101c5f9482d86aa08fc618836506d6309461d84078736101c4164b6b96d608fc11e8b8696d72dec1218bf68f8b0aa4109826517a650541148b6b0f8a0dac1ba834a96d72dac15b8bfa96d708f415b8b8a8f8b2fcc11e8b82855309945e982a90506084c3e282012a7a2dac5c588a705722dd25b5c5610aca010c9ff492b8f26313a3e2cb31048624ac13c803301760cfc1a28c1f186207ec0a7902517022ebc3e28c2e925709e401980bb125630dc6278337204a2e046158bb9188a07ec0a787c58142015c80084150f8924ae2f185ed0f4a02ec2f5855f07ae40945c084ef125630bc61996670f2612fc5b5492b8abe0cdc4958c2718461e4ca10492b824201dc01982d50176157c0fd814f125615a40a08976925709e46208bb30f26028402b900112561f125c0c5eb0abe178c92287f1090e13b21ebc3d718992cc610085630ac21aec338864e85530a0c109826517a6157c34182a9048630c46268345189e09e41eb828f1f8628ac2b48c3e87af1c1462542a98d060a0c109826517a60aa45c58b87170209e41a28b8d060e0a3c3808b88860f157c7e18a2b0ad22e12154c633042609945e982010ac2159402180670432009c14780b10552314415c8bb6855309945e98633008608642b085650402019c0138251111202c414785ed0bc60aa45d78337068a0dac1c38bad0f4a2ee45d8879316610aa61328bd30c66010c10c85610aca0804033802704a2222404f825f0506084c15482b918690aa61aa8325066e0d1408b953b0fba20ac15c8c29060e3152141c21304ca2f4c10083250ac215945e5828307ae1a0c5e3824316ee010c033802701620aa21ebc213179650545bb8243178e4094154c2b917490a0e10085630ac2157cb358bbd04ee08fc11e8bc716ee409434193d7174a2f1405081170cc6083c40887e1018e2f9c136c6bb2279084e1328bd30402084c141920727f20b5405d82a527e24ab41cc825f2cd60aa4157821304ca2f4c10082d5240e02ec9fc82a5255a59ac12f839927e20aa4158832504da1e441ea88391f82457c5f983a70f3e0d42158c2312c1109b615882132cd609945e9920704be4fe41cc82d501760a9410092ad27e20aa4192826d046208247f9820907ae12d4a9443d790221f8417080cc856309945e9820105aa481c10980bb054a4ab405892af1f460d4428194a718721c4c61d42a9864a0aa45f58209101e20ec1e884070f623002154d3f117f90a0e109827905620f5c1418ba9175608f4343941516e90a0e109966b04ca2f4c16a80bb064a028408b90010fba3f045da82a505522fac1418c08976b08049568bb5255e1a1c5fecbeb047e301a5dac32506a20d4cb3a8beb0f870d94a0d43d7856209e4109966b04ca2f4c360820105aa02ec19285630ac21f0c80087dd0fbe3f0441d915f17d61a1c15483d70c9e0a941cc866d07a20d44203837517e51f0e360820105aa0c942b185611752) (ReplayFast.packedGroup 6 0x3ffc9d04989858e351a4bec53b26bd202617b89648f774cec8538b632a5a06745d885031c2115de29d853915bd1426195850924d640845da450996720cae70090c506520cac6c295571c310b0e2078a0910121044161933520ce142414383b127ba30ca284c8090586419c99a841124d64f7458842c3901210444be8a8f18661eec5da82c30aee1e843a942c3882220244be8c33151e1eec5da8f991c1a0bdc12f82c305160a2412883af075a33742848b411a8e27bc07589648a1326245e78db10bee482416382c91a7e14246e249899c1e38546e584bf131235dc16382c90a72351c70b90e91c210b0e2088e0d1bbe0b0c15d8e171b964fc41608d46976b36e41978d848f7730cc39382f7050e555c5da8675269e3f5ca6887bb0f0a1d541db936d161217cc2cb85570a1e26a47084c339a1a49ac0aa82871fc601349a78dec951f20242088a8f24d60a4c14a82871fc62c3c9a79221076d2c9e3088b26951f20244be872718660eb43db94df151e30cc2f4897d0f6e05649ee880903b617bc5a880db0f725274aea95830ea649dca9086ff1ff62334a7284590b52170c50c8a11084a26e2587c5f30bd20a4c5874c3392fa1c9c40482f718660edc14582890f6e1ee43a987510abe183421c85f7220213ac9518771269530ce3c58808951f4d54151497d90120ec414582870512360c705897d21e21edc3c5903321fe0ed24bec80907620a1c705872f0822383417b87b70f7249dc0d0837b185e284c4be94d5111e21fc50585b523190686114822b0ece0682404c41110122a3c1438abd16732ce46868c319f8a003c5da4b39809a5574564c63704352af65068abb9cea2ce41ce8ddc9013383455e83e707d62aec4048a8a951f0bdc20889851862261c5648809151e1edc0758ad50e6e36e470c8d47064e49247e28e00986330c440487b707d60f1454c4c318f6e0f9c1e28acc95932b243af87b70f722b5456987370a761fd24c2c4111c19079607581d103ca41d49fa4809a66a067c0f888092c66229a4bec97d07da2612617ca9707da2b2a614c38d0135308604581be981b06547cb4c0b9de208f47384c078ebe43ea602cc030326256c1fc81f111ea23cc5068a19141617fc3af83c514120e3487995a3142e172439a904f1421300e4f78a0d1432527c5054c01a8ae28525fec60d24e92fee2e491a48e4b1a9c2e4809121be2c7c2d287b30cfa1a8c31a87250a8a1bfa5fcc5f30bd2035c2a0810109d201140a14bf5895245ca5f9c52f23752b6656c91b897e30b841f0912a97df427c900815d25e12fae34c85390e35214632d8bb310a21b5a5f3c7030e1637ea556c18102fe0d32551c259256a095c0ed85f684cf57a41334aa195422a8c1f383ed15592a8e86c8aa29797095c7548258979347f40f94bc58a762b7c2918ae4977f183c96a4bbda21a410a588c3ff16212ede0318503026a2ec25dac33f29e52ece32d8037084d2ec6058810a975f2ebc63b8d4b023637da5d7cbaf023e049c6324baf98e204746a24bad9bee31dc0908ce297570a547e14ba98cae09047b64ba58a5e27325c6c00b1fd52e2e3199422970f18442764b7b8c1a44021b6c36d0b511fee7fd88cd0ff523ae4758ce296d70fe4a70493b8e9a4232392d5730d4d0dd62a0850c863b003490642b19276467a076c31d0f161c941588b6b16f628cc4e08a5d01da2e2c52140ed970e1e2c5bd8a33063a0ac439289c10e6e17d44ad89f70f0e1dfc2f685e70ece0fdc0cb838b20963e24aae8017003a0dd43a98b8d14aa1724436918b12da296408480ed1add2e3639b86991e852e1e3c58b7b14660c74158872513822dac52e8b8b14862e1c2e486a697171cdc2ff875f209e120452a83cf0a762884079896c971316d439b8b85966646325bdcb8514121a6c5b58a3f0b6a17d41588725137a256c4f98b7b146e17245c3920f14612e1e3c3878b07ee065c1c5904b2aba070a5bdca0905be1a6c5b58a3f063a17d41588725137a256c4f985ff0c3a51fc44586d1106228748bc8a3107ee2dea5b7d3e915f12dae3dc82b1856228d45b5831c8e4b0ac43928b6f146a1ee451f4b85878a0c725b7c725063a1e2c5b78b83878a29725b7c7b9063a0ac45b5c78b16630f14529416382c6299a392c31d05621e2c3928a53078a28d2392c31d0f162cc451987250bb227ca392cb6b063a2cc43c58a331462216439289f290b307445b74725966228c43af818b034a1c943c3877f0bea179c1fc885903da1cbc2cd902702ba43ea598c31d0e6e1c942ff87870efe1e2c2f383c515f24864447815d10fe409c2e090ab14a921662fa85e703da4cd42cd93508e4b0c743928a3d0e6a2be4447887f29162822392c31d0f160f146c58a5a863b1dfc598831d139e1c9453a885915122e0c2f384248e4b1dfc598831d139e1c945c1c1810ea62a1c0b187391b1d1c963bf82b114d6286c18e89cf0f0e179c2e0902702ba1ee45448b8314fa422c39787250a9625ec03c916b29152e0e2de869b1f6a04125bec0ef150521663bf82b10f7229aa41ad31b14090c763d5877f0bea0ac4535895b140a1e2c52f8b310f0e17b42f387a70f722a242da83c3145e2dec30c8a5f063a29440c783e9060643343af8f7b18422a1c78f88350b860dd40d9909110b12dee3c3878b032e0e2c82584131f12557417b8017001e)))) (q (q (ReplayFast.packedGroup 6 0x378449986b520121ba470f86330cde1bfc70d89371b9a08d46bb84671c3a0af42818d48926f0fcc3c595271c1a0d941d8493387e61e2c499493587e61edc3c586711fea1ba46f086b51267575471182bf2a4e3732469c7b707e6234c71089331fea24cc1f988d31c423784920826f19bd24ce1f98dbb126609a46f0493387e636ec4698e2125da09fc66f48d387e6234c1408dba91a70fcc6bf825f050a337c02480ab11a521be33586a2902f1a0ca0a81e090130fdc81647f58a761eee1f581e48c63372c70982351b71168e635823518d90d5e03c9634858714ec9638f72857741ac0cb86308447182456141e1832e3e5435341b9881e10443dc87b703c206e440485a30592088c4eb89d513a614ec3af8e150f261fd2111c2f708221edc0f0840f0b460b2440482bb058624d45668933126e587c29d897d15f2223c84f887f0b7a485c70a8dcb0fea06b436586cd0eba1d6c40b822285871edc2078e0d1c2a0f9c9558ad50a761eea15dc41105861ee43db81e1081e168c1648809127e25045748acb2c3e1d7c0c593571b962b7c7068e1506ae0aec1f386cf0f2638046ef8ad315c648146038e1906260a1c1448251214e48d403b815d0e9e475c21780528b4706e440481e10f6e1ee4207841110de168c4c589d713a2274c8208af8931714ec9fa888b021e262c56681851531262e9fa888f10fe25f47bc8a0a92fb1e4c70a486f881e1044161857713de20243dc8a190b6a4afc445810f10be28320d0c1a106f515de81495d50616068634381a085931d9c0cf8307070506e620787b70f720b0c20881b921ea05e487981bf24f2064447a82c9143630143c591ea85930b0c20881b902f206fc2e1880903c21ee417b88a1007e011456d85570aee23ac50941b99012103c3db87b90586104416a81b9224a1e2c82382c90d4e21bc61793bd1c3d21be8238a171eee222c448810f1162286c8f0815d24ae49b4379886f030a282a437ca9122310b2647a8b5100c2406c8f581bf16a201840ae81750592250440f42c9942e478450d41b98f6e1ee420782c9205a065c183886f0b923e540b49407037223862f690e090df1a9c5068c8317b627ba183d5d127e207c2164cc05143507863db87b9081e0b0c20882f705aa1b2414a828b059207841a9815d060e2c7c0bc886f131626348f0897690df05e40ae8f2510de2ba45698ae7224a54b439a8c2f1c4921be4378ad50a7649b4379935e90df2be48f0889115a222c4936853b24650c1e20882c3052a07841a9828b0f6e1ee42078f25060d200637995d08f4f14ec38e430782ba2834a9694f5143626e418385a3985e3832183caf9111e427c9788a0a83c30b2414586c90f6e1ee420782c308220bdc16a866d03c21bcc9ed830710121e9c101872706821d3c8218f250b4654b4185941b10022384947940f021a4d2c5e28d4a900331d463782bb18d91e9e1d88abb0b4725f45694307837e0d041d88abb2222301456a41e18cda0b243db840f05861044391874f03c20b360bc81be83c31044161840f0f6e1ee4164866d060e1e9c1458297052a0bdc40481e106820ec455e41e190de19b4391874f0e5e49e44d4878b2a5a49b49a783b70b32169c2d18765039615f4818841b0842193c36e8a1b059a2c2424f8ffb0a2e01d4074880113de07840c4818f13a52006400810f10ae4184445949713222b8a166c4450aae15dca6882cc9353528499a895d9806286a437c66d0e461d3caa2876706f643841c194dd0682179c2cd85a5208615f4353841b23e91e9e33687230e9e0a2c14a82c308221e9ca939555044e1e2c2b9801729411e9eaea8f2514190b3663b8ce3022a352a164c7b7081e0b0c17b886f059219b4391874f059a07fca09941500ce43d4320952901360cd45de42cd8f6e0b24336840f10de1c8c3a7828b052a0b0c20882f7059a1e9c816817921e6495c0c8926d29411e9e19a951d2aea003c020952d2ba25282166ca8f0f4e37341668d408f4f2a3c165895c8e471e1c39187b2859321bc1458297052a1ee420782c308220bdc1a9834d02aa010410189ad0b32167c2d187a70ece1d84aaa8e592a5a4d3c1db8ea90be655d428a8111151e2ad40bc91eb0aaa21344d48e1d0592374255ac2c305160a543b38411052e167c2cc9555069a0d4c17b880902fe52b455a8cd71a8204646e84ab58596352415d8d42951f37ac6eb82bd1aa126b61a9926d0f6617b43c38e59151e06e6816819703721a2ca0a486f85160a5420782c308220bdc3d687a9280e26b4816886f06a606e40d88ab5260a16a4a0b84532316548a55ac5630bde0edc72c486f85860a5c17b8411052a0a2c4d6840f280e40b435a87a90f5a1bcc36487b70f720b54a6e866d060e2d044378b391f1e2ad40dc95da956b513c2e1860d15692ce637f8b390c7e1d3c2e1860d02f22ad67c288a090df007400f8021095a2ad443791eb18062ba44be898c9683103ca0382f708220b0c14a828b135a40b43d487ad1682007400f8021015e2ad48f5895b0b9252849f6918b02192d06031840f280e40b43d6957502164cd4a9681930a1652840dc85a8935b1ad43d487ad0f6e103c04d8335151e53743368b391f1e55d4a8e93352a5a26b402094a09673044437f863f0c86114c3a78bbd00ca3ffa547c33501360d4c1a681550082080c807809300ca) (q (ReplayFast.packedGroup 6 0x2fec3b948758b6a21d21d9c8a9076604a45268407140216d45b58977123624742ff83c5147a324430e861f14e214942e48091217a29fc8a8817524a63e3a648c88f10fe45f450b4b6ba5724afa59ec53b2815101e48d891d03261edc1fc91ad03e22a1c2ff875f078a28f41c695a30b92316c53843b39396101c5008b3d0766299a59ec9cb080e04a45268a0110b222a63db8a86880f04a4526840714ce0f6c45488971096445450b48a98b6e3dcc43d8309192225da203c129149a246c48e87b7150e17fc3af840712ee4de45fd93690a6a14945388a7f24962daa203c5ff0a764a5450b4129967a299c09484071b7622a45004dbb9b76101e59e8a67073225dc29d8ddd1402101c0f24ddd967a299c29d93f5112222c450b88a30de60f048ac877f150d04a659e8a67139604a41d98a00825304a46ddcb3d14ce0f7417184091092420c9fa887b192314946488a7082532cf453389cb0ece25dc29d82f51ee6222c44b8891021e1fac458905d140210040cf95d10e7a43540f886f30bde17cc07487190252433c36480bb14e213b4277847b090a16a259ec7b7150e2cf44bb8d8f878e0f145158a3d18eb0bdc4f44b3d967a28043db8b6f150d2cf63db8a871236247463a93790e7a4f2c944924b01d229fc59e8a710df2113497293d098eb067c1fb89771b1e31d44e54d8f833e1edc54387671ee6223c40c83c5147a0e1cb188d87843e4adc50b4d6f81222b826b4c5e70be213a263ac7670716590a48cd415037d0b3e48c82ce97f71a6c50b491994b631d46b485b51ade246453388a987ca16d43f68845109222a443f90830b2221ec9fa877314e21494347809117f629fa6b4cc750b6a35a46b7c9770a764afc44888b12baa1bcc4518a169ad321b453885350f6e2a1c89293d1147a223c39b887f2b8a285a63aca4d18ea299c07a9047140131d65269481140216d463a8977030b061483a92be98eb2934a408a0107da1edc1f9878b18ea0e3450b95270e4a4e5a63aca870bfe1d7c51e8737209e29c41e780f3145524668338a00859f246452d8c7520ce272c5338a01031203c41674c758f6e2a1c1f789cb0b6e2584447887f2baa31d46a8ca87147a1cdca458a169a1b0c2c3c58e5099f752342c8938a923333ec48c8d0c9a8703448aa491994b629344e58a87082f16dc4b084171402223c84f887f111620c458883010ebe52148898a16882f223c84f888b021e24640c585b7064a1d7c0d491f707da105a69fc4d7054934466cc8a2e9a1b33ec51e8a871712293267dc7b7139616dc5338a5b149a062c3af949107c22104454883114020d741808b1099db42044654cdf87c20d72659c5a1221132468598a7e98eb0e1c18581a098cb0fb41054875a57e21d48614c5b8d3214d49b44c5581222fea1d9c405076603c44bb48b38b8e58dc459804127bd314e11a8c9098a30a94628829a9817302c6594c51a0ca54ba626d20907513126a1d94fc988f16ec03f8d6898871be4a4d4c418b8e064c0e04c3d920a24a41e089089873301c51a4c35863e0c6c9be872b2b5930ce681829b140d30be024959c980f580c5204c05910a0984503416382c6270a25ec4bd1a452f762f483b886b308841ac4bdb9b220ccc7344bc58b8606dc8014bbd8b86157c92f90d096835064a098140967308bc072c00b002a0392584c78507712bc6764826f1a352b9e573826904ea376a573cdb504c636ca568c41d083e14340884acd940603dc5404ac786223fda55ec0ab04b52ad6979821895232a4476082751ca92a4613482631cb92a3e72182631c89275e13a82691d19274e986827904c634424e8c9d1047208dc63049d198b6090c67f49ad98ba33ec11d8d1a9353157cad3498d802e002c0c1498b8222220249fc5c3127d26162968423098509866bf898304c237ea4c1cd7f1bd109861308dc292fb00fc7238af09283095486980b503d524fe30791b529ee596a2c1c60f0b051346007815909a124de0069386926701040be48d3a362096a3a8c67525611c8e16a81270236332a1e9c63323a508363af904e84170fcc1058e210ea237cc49988d307e60f4c6dd87511be61c8c1058e21080a0e6449a86690cce386c712820d06621e4c8114723846208fc11e87228ea30fcc4c247239c3e3734a088c7487a70fcc4c283f31c1a0fcc6f9820b1c42234c3db840507321d441e987231c4a0d149ca4751864a1d4471283331b0e0134ace89338e1e387a3a8c3252aae541c6c383291c051c8e1f98df30416388446987b7080a0e641e98e25068a49ec33a875124ee3f5ca908c75126a1c8c37f828d1c3e562c66f82430242260a1e9c79307a620e4415893306860cdc6c3832d1c0524ce16f8ac684171edc1f98933041636ec1478671052a0ec49a78413066e541c71295652a623f8c6c3936f1c360ccc2b48a3c84170fcc1058e1f0cca24d61f986a31fc21d94936420b87e6234c3db8e0d082237cc11f820b0cda1a643848e2327b612d46bb89351c35082e34c88d3080a0fcc7128331073238342088df3047e082c407883b07a61edc38487351c464a4435a8e1b0cde1b9c49ac4d50e263872499c8d307e62f743db878b145e1bb425a89351b7624cc35d92ed15461ba484491e919be136426f86511c3e389401a87371c3a386c21b8467266524ce1f989351b761edc46986ed096a) (ReplayFast.packedGroup 6 0xea4a8f500d88be1112083c113020d09ae135900ca557028c13980caa5471b0494f500d806a403294fc28925ad497e031925ea533124c3525295805e50345d45291890e3f3a946c3730b514a1e3388295284d031605080c4a4f300dc09284bb24eb4a7c06640c5823203127e3c0371f8e109a92fc135012d1a9633e86a4818b119c25d8655018948b6337922c81873f44061525b8a063e8a929d25314a60f9c522525387ba0f845214b6785ca0b8c4b74b5f8d86547a5adcb5b16be14b45b352518d761744073c0e704b93fc639a8a669b0f361cb2386d314f9361e368929896db17447f84aeb95d6361c5b64ceb95121b3c53d4aeb8da21b3c5754ccf999e33842b48ceaa49718dc32286e8a493097c7c587a51e4e098291fc17d29a654da919d483042a01340df48cfa72a233c10a42e7840e0b9c6da522782aa4dfa56ccad928a5488605989a8a26b157c89a521d87de104a90cc5bf0d6505963a1859102c9485e0a89350a4270c04907c75f0316337a906c69b1bf148068b8873ca1f712a42a0933721f5155e22f8556a3ff1cd46ff50cfa19e1bfa8fec52d2bf147d60b7830d238d45069e3914081c7038c3069348a3df4a3415251eb8eb21f128f3c60d21f124ee5ba86a28f131e242f396730b8605e449d484d801a21328e9c5392bf146fe8478fce8b0710842c151bb82ba31028dcc75f2b8546d629c91f0909b12b44264b6b8a522daa8d8c18b17e144ae3af912aa35f47fc23743b38a520eca568cad1268d325e59e8c96980f554c60342c988020b228cfc4110f7900e62d080389d1b1e2c7464ba9805e2ea25d9c4bf176509b6333826c94cf04a453341cd878207328cbc74b2b55462629c91ee9b33097c6cc51738a7246fa8b5c5bd26d5457e0ff961ea2ab0bd4af34b4580ee2d12291c523244d450e97393390236595289ed00f093d44d605680de8427065c109512b87c2570a23ac6990b7211d288cc1d70f160fec8fe95d493b71d344ed511383ae46ba87fcb750d412b6e0bd8adaa1f7350c0a2431582e20c5249dc93b0c9d2afe3b48abea1c7193c3a384391bc507263c781c90c9d3f9e363921d0bca3f9c84650d99ff6009c1289652a1a30ec499183b6a19f3fec35e49958df22652866c55f2c890a7e14f8f82a18b40f435e509180de142c5d8508187c238b283ac78f23cd146e28d906b265510d621a85809fbb157c8328fdca0d748fc3114a958a3a2a52827c50f0221233e8da88ce886710cc2c050419fb61ba2819c59b03d5388e711862aa05b185c92d4ff79fee0d32813c52b2285408e36c83829d2b3044aaa8e94a03b065404281c6a0073e5c27584ed085e484a800d01b004d3fde89a834a9fe714fc8e746d98b521a2c8cb42d38a9a0b4a21ec6110db210f42734fb5832e0e2420083071e513e5e37193fa9f13067c20087671e520ce41c24d0d880234327bdc6090a7e4682686c19f1a1a0fea7bac3e51be5262e080898a9e8714d45854f298ece1004a2d4ef18ece10043e24ec19d82425276bc67d26ca3f823e2c7c50f653b061ff85a722113a361ff81d7077539d66e48df9047631c226dc4cd09b617da72cc29d185e0a82723c01703224a1a722c29d2b120a8270dd03f29f9209e31f8e1a821b4a3c08642d185a2209c4234e258bde07aa711c5e903d5388609f84ea9807300c54c4e1b8c8a1bfa701c10124a137b60808f749bd71a7438d4c478a42311a6f4c61323f9378637c947c9b1f0b8c297871a99231b3c38b4b3d8b8e1004871873d2ba252f435485ef1fbe517248ec6f901de570248dc60b0c5522ce20081f0915303f403a47258602337a20bc4171ef9175630b875f0d32148485b844d117e3e9c43485d48d7f38b471944178b36428a203c0e90de60b8c34c86be83d31a6ca468591298d0796200819f0ece152439e95d103e217bc7ef86290b5104a6454841703ca2804a408a5b025229343dc8407150904a60948a790d9e181420b81e51402520452d891b123a22cc80e8a8514e212dc1e282d5192228f20f2c7b7150e04a453c841703ca0e2c1c68a4d147a1d7c39b8c7f1bc107960f28a4d150e07a40948a7912ee18143dc8b3d1509079654381e503d204a453c89770d9e04a453c85330f72575454286f305ca4d7a0f4c1e5082e2a1c0948a790d9e0fcc3c5841305ee285c39286ed0d363d020f2ca5b03d225dc0948a790a660fac0f28de083d3296c6c78a4d150e105c0948a790d9e18143dc8a850a5e16d408283c711162244515810f116203cc0f48a71096e0ae49594d8f9b1e2a1a6f0c7b91509377e12191569bbb4dcc14e4d878da628ba493c08b071a249a6a8c5b50209278607989e093d7190c32486fe882f1ee43db8a8713962a144f58d51149a04a453c85b7020a223c43f905b082e28f26a8c9cb150a04a453c85b7020a27ac447887f17f635422f8c5f10be60ed25fdc38707de15da4f5c8a914b627ac1e28a3c93d7296c54289eb149a1d7c0948a790c0a14bc5fd936893d70e1c4e5812914f227ac3b38105111e0f1c40c8a2b1bba067c63a96311b0e25da6eec9eb025229e4082888b021e272c94d8a0085770e341f782ba9b771a6cab44c9187ea0e1c20948b387160fd4aa288b296d71a645b2c44d07670b945b241298f7212d40948a84859f2fbc401412994f20b3c0948a4d0766299c3af85b519da))) (q (ReplayFast.packedGroup 6 0x57542088815056a55e450c896505ca03ac29d8d4521d237da15ac97f070e0e2caea8411102a55e415a48158f160fcc21989350cd64054975923e856b5754379838b070e082c50c8815297a0ad41578d4d27e2374a40ac6990b6a26e45048a1b142220542ff89610b820574a86888f208601dc43f8a13234a42ec2c38a1492ff25fc2e18b751bf227d41c6957915152a5e11082df08223a6a545ca9915162e2454b498181e6280c3af89f3140a26044fd4df992fe170cac08b7587e6402c21989352a7243c45ba4a8d8822552a4c0c5352b6525fe6fc83932a4256044c0897f151a0bcc34d94bc930326dcab98a972a862602ac0cc65141655e634d82df297937e61c983f32a421e2ca9382f71bf255e49018a8caaf35484ab98a970d3608846e9557393de2814ab4c5ff278137e663283932a420bdc6fc9203159554861f995210d4d37e64df82f714a2282c40a869b05be05742198df8aa970fb411095a4aa9318143cb4c51884a29d206fc0df18a154f67f1955729e615f400793dd21e12b262e18fe31bc61604878817715923dba8dfd3e7280901c603895488ff71fec1524c0b8d36302a7ebc2871fad303603081790b8643e4b0a8353069e179c20d8211237e303440f553786a654141a744338d4e24d43198432931326246e5481f96a2207aa90c5c1126a18cc5ba8433067243c2219c935205e10caa86c5b72686223c84f81ad831206b2a83c29b054a094c37351bf867a46fc2c047458e8a425aa82c33d2bc553de27392ed09d153d60bc85c30426065c2af87671012321cacb4bf38a5e2fcc9d99496a9e3170c2af94e1832e2024964c7670db1247e48f8620a2ff1d7c8bf502985e64b223fdc0d5019e1feca5f4ff786160fbc1c3902920f253c47fb417f82fe0d4aa6fc3d30455535e35392038d36588239dc73b24052cae5b58b2a848b088412251218dc64854890527d80fa535a158c19305614116822927d03e15356a6a81bea733340c9cc82669153024449c91670b92064c836817502de0e2471288a88a2317cc28851478406451a6eecddd054922a6013900f1151528630e85350d3a247a961c1012c99262e1c6819321e653440c981f1124e262a00bd0f3037e535400b94a1284e18dc19192c2a9bb1a9c2e48b0c82fb002c00b817ca9ab070c2e48097001e010ca504f0f8e023c3aa69c885260e40c4a8686a29c4b50647129554a707555c7f1804d27055346101863b03fa19343a7834ca98f0fe42094ea1843e4662161c07905e60b0a5bdc55f16f50a7e14f8ea0a90b18446f6859d220110fe20d91d7087e4a3aa0bc395069d47be7e791eea5ff0364a6352cb9f864b2a6efd1f700ee52143478ddf1ce948b68af8e749bbf377c8fb50c596c6505ca96504f870e59047944fe78b5a4bfa0ccd04f03310c1e2008306927f42e449f451989c648b20bec51902f90d5e1aa83569c8f18d47f3443d8c6610f2268c01d09a139062b28e46967b2cf43de4817902e50d25b2c2731c812a3e13b90c48a3717f428d49d18a722d924d6c9d11359275e4eb8a8e961f0a545874851897e2142183c19f060d14261928508a98f3e5c15254bd882237e2a56c03b1b4947ae2548541266e44040ea81d317f2009a894c4a90a7a3e3c89491a080b7016c26042838de647aa0d4c1a923ee3ddc141511f8326447aa53c1932681527e0c990f29b43368478385691e35252610182011d1a2522a4eca5114364d6c4bd457787fa15daa3ed0b314c9392629286f91c91386e70d8260a8d7263c34f807d118e206c12447cd805a1f323bac1790ee910d639787350869479e2fd8c5a886b479c094417b82f6170421a546596ba40c2a2dc3e71c1910ce2e084328eeb18343ba544f8a7201ec43f916f213e069c8c4530f8c664c3aa22c18d14cd2dce5b9803316fd50c639a95e4a43f0744529520ba43e482a9dec0691f513eae30193bc9f0b16fc7c2809500ca01a47d54fbfa8aa3efc23f8ffea20f16e488354259a8613aa890c0db2241508e2e392628a471a6429148938d3a224c623456b9b4a15aa97ec63525f950866388df9048236d2a0fc7b514d5505e903933aa82303c44fc540f85da37faa05cb6b14c94ffe37c85d4a7f71534ac053f381d22a528ccc75f23314fb60749668a7d30bac17a8966a7bf25a42d88976a7af14a48e6436d86de0db29e3c8af0e39162634c807b0a7216229dec60514f1315e08f812518ad331e0918cc6a72f591c94e89f0a72b00bc120846d284a2ea29c3c61126954a361b8928ca6ff1aec1478671156905ce0b98feea6e754143744b5ba2ea1cb47bf4b5996b22d6a9b5c0430435413e20e841f209d4d2e35d934b110d4d3e007831aa6971e14551534984be0962461c8c300b250929a3c0ab051a4b7a92dc67d24b5236e03288daa673010ca79533384be037294cd4b521b5497e02192990926155404b925f26c14c8e7f1874b24894bce10b82150c6a4bca45dc5e7117549562f49254a63712a49f34fc781463f1a986c229044e18cc0058218a60b089c114801528894c0650d822114a14bc625f8fc6a5cf1b047d1886304b94b5e9f08a62989b0054006809881cf482462680e6a5ab0b8416d8964a58f3fc453552b98cd63f8295bd1d703e51cae1d7872b06454ac61a294de819b012402884ee8193032400080cca55f1cd409444fd89fa) (q (ReplayFast.packedGroup 6 0x362c0948ae118a229d42fc87f695c32aac50d839307ee03b4870805b05ee08fcabc867d20624b9c72c49d58b02016c17b89d50bfe0f144de89f30d361fdca868bf3146e01dc5708a38955708fc1c589df0b022aac0c9895b07f207c42f485f303a6457c84d8c352c3a2ca2555c38b0b022aac5948a309557160411f817b13be016c079875f1556290453a8a051ff22c02555c75f0bfe0f14478cc5b146d160611f8a5f14ba2834478823f070e290c483890500b60bdc2c08a8b87f22204006821101aa2aaa2c0c9f70b022be2478c23f14ba08fc52f8a330903283439b8b332b89016e3dc805a80e32e2452f405b8f6e08fc0388a8b16860e1c4b288f11436286450585bd15f217fc29d818b0ebe4b34445888d09024da47b893570252215c39987310d1e320c34880771f1a170491b8a1308421b3c02d4b43847e01c44ef4b29878a2942546c97b078a25b2545c9df071a26e24efca0d143627561e28a08936b16d434d9163257d01c63db8070933f45e44df497f92f6273c5288a05031e4b82497c9c112da290c4fb875f206901c63dc841100e120561798814923f1a6c48f488994a225ecaa189ce903f3dcc8508cfa856b27044b68a5f1486588c8508af880e301c41c3823f02f60fdc1c380ed21c20b7c37982b50dea20561c589cf0d3614ec03c94bd1bee558463846f58bfe16d434d853b123d0ad64bd896d078a25a20d9c2dd0442037e74b8889283650647618eff058a358a038c23f01be01c415a840d05be0e4c19d8df31bde0e6c0d942b581be0e3493b902f2af101c611f82df01be0ad403883f922be0e4c19d8df31b9230b46f74071881a01c45c142b5871a49dc81792028367277cab6899e81bf103406f417b951229741e28a3e81bf08fc0d980df07261bd415a95790abe1a9c54e817b0b82377458683432572169c49790528deb1bd403882df1bfe37cc59487931bf62a74906407180e225fc16e881480e308a4113868900e2535a40acdc913aa25fc98093210a7617fc95440df836608fc1c680ed2a4e207c8d685e903aa037c094881505be2a2a40ad1ad0bd2074c2f98c35032607c484d82df1029037e2e18de31fc6037a40ac129102a1ce429d89b512d9207e0769527151a25fc16e8dff1b921cdc9804815902a04a20d9c23f03660e4c40f82b521161a9c61482df24590ad609482b505be2dd2594cb4307ce2ca25bad15f23fe2d0c9c48b2895172a24527873504423a7a15ac1290bf60ad439a843f0d1e2dd24dacf0107363baa40fc6f52116535a37ac12917062a2c37a8735136a207c4e74b838d362dd20d9c23f071a03b4a9381b3170646b499a81930bde07c45db9578902b17ec39c88149a7f17cc2f484e90532139a40ac4810ebe20525dbd57d0d4e51c4a6e85931cda3b3a5c1c0ed2a4e2a345db8b8315112ede5db95788367157c2e1860d211e05c49c181b70366534a5dbc68f0d4e422c4c04bb1a0164f5211ed421047a31ac1218dc095df013c8f74a8d94622a344f94ae58686414a565c6e51c8a093a564c7091bed08fe3db823e903f01e416e80eb18e2207c6a24a9789aa34fa4eac9b9137e552c4db497f92ca258caa5896a847f1ee411f49358c6e0c7a40fc3352ae920562da8aef21dd160688e91788863010491f435f80420d7a1f8c5c32a7a2b221afc015001a007440f42b5a93a273a11fc58120ce52041c983f303ae1e2c9b18411056a2d44853933b16c616846f486f306be08fc1f8881502224de49cf843113aa2b2c56f85d515c910c65278c83152d0d7e2c08b630de6075c85385a1056a1e2c1f9933b1bd2061c588906729020e4c19b833926c60c04208952d025216bc5a885fb047e0fc406c881502220a949bc8fed273e014c6418bb706be26e45058a110baa28521afcab906be1d7c98c435f8ee622fc418835f18b6291a1afc22106bd08fe2c081d7214e16845b182b50f160fcc99d8de9033a16942cd90a91622419ca408393066e0ce49b184112a5a2ec48808503047e10c4831888512ca26e45059357142110c62d2859b185258642188496847f54b412883f316a251c449a91212b9d08f6a10823f047a31e23fdca4f139a1a6ca284581856a16043fd838d070e25fcabc868f16ea319652789cd2a8625e25bac1290b5e3ddc447887f22ae1db439a8a509527293c8bc8a028ff70ad43fd838b152627bc6328a0a95270fcc3c582b50ff60e2ca938a929533149429d8974887f1a6c21f4a9388221d4cabc868f126a19ac4c093111bfe371c1188dd88ff704a43fd84110ea655e4347898126222a2e16f8dfe930304a47bb888f10fe50c43b64581856a16041c6838712fe2054abc497f825228644dc8a0b259a286a40ac3f30f162b1c17b8b512336402c3539471126a19ac319866525fe0a741528613203e52fc1a88a93075a3b5c97d956e8b0316041c98815141631944c04815872603cc35395788b030ad4094838b03021604abc87fb943226e46c58a088b03575417b83f316a21a9ca3889350cd63b5c80a8a930ff510fe16f8f16856b0fcc5a8878b056a5204588952d04a2419c1c98ac706260cec19c8337102a0fcc853933b16c6166c0ce8581087e2ec240ad52d04a60fcc5a882f707e2429c5b181110dfe166c0ce8633211e52fca8342b592fe0e1c1c595d50822205415a957913dd0ad64bf83870716) (ReplayFast.packedGroup 6 0x3eec18e8433176a18c450442e78d6a4dca16bc6ed0c1a43b49258b5d26aa41949a993510c9e1e3c0ec86bb07750ad65fd8a2113e205ee2ec89ba81c7038ca7885ff00b6281c4b3881f1375038ea7885ff00b6038c5fd89e905aa0ad444588971122043c43487eb11621b441e389c112da27dc29d817b23c64d7c16b8a590de643ac9c941b9862e28da071c3f701da438402d88030822038c10a821727020034024863504b2099a071c6f30bfe1e4430d80e30b821fec37b82e70371038e0718d0329fa1b0437686e90c1a4192401c3f700b60df23fdc5ff12ca28443fac6d105da12da3f3c5b70b6627123c3d45907010ad62ff82b48def28745048a3705d2528215ac2b52686257a17bca1b140a29443f38a74836748bc17b91c880b71edc02d40718d0e4fc4a0a814080b706cc02d807107f2279237ac2df1bd5187e03f847685ef14d452342cf85be50f215bc78715f903ce2a28c9280e31ee403880f318ea06ca079c0f3056e2734501807100b6293c17b82cf14b90dd6254837485ef293c1f981b305ee016c1f68eed05be286215bc0f300e206cc17b82b7140a273c30f89e914a1187e02d83ed0b6a2fbc401888f132e46ca15bc07103660bdc4f4861e82f7062494d8a550d3205eca3f82b724e5187e2ff80f30c3e2be4445810f0dea26fc4fa929b14851bd69e0895c81e701c40d982f700b603ccaa089e912ba1a9c0d982f700b63b62106ca43041a2952038c7b903660bdc02d94ff00e112061e2848082f714d495940718c3e01c40bd81b3148227cc5188a330bfe1d7c42c89bd01e623c2038c0710c3f06cc17b8a8a886b196c97843f18b863f8c9b694f31bc50fa6a7788be83671edc0d9410da91e50fc08642cf87d20b3c91d435796da097219ac5f129ee0ec2161d3df12bd082e1058f28847f08fc557823f07da2c6215ac53b292d082eaea93f107f506e64bc85b506ad06ce02d82b5036606e4a7f41b38f72082c15a805b05921d9c0d982c307e201e463983352aea351caaf809b17b21254ab08c871c22467408c8cdc87e325b44b1897b0bb225e2161c95f1382273c4e68b6f136d082e15a805b059206cc3dc8aab2baa2fec16f86f304160b0c2de835700f231ccaba940713110d5e4bd897912c258145a642c392be273c37a89cc856b1ee415a81b900b62a2ca63895c856b0b0c0d9835707f2319415a83f1137e267c4b543f180b6516a1abc1b3058624bc632897f0bfe4f0421a896a8587016c0d988890f160fcc1ab933b267a03a418083f10c3e26fc1618a4e8c3f0884ab487fa87e325ac6dd895e86af082c1f88357086b26fc527932111e90d5e11083ed06ae26da1f8c91f12f10f9e29c902883670f9c0dc81b300b653fa1f3c7b90366016c16481b307ee0f9c1f88a0515121fd44bd43f183660f9c02d87671012205c1f894691906170c70f81290c060fac501896313f601f430e91b5111d0fc6404901b0b92501447094e087cf06cc1f88a5d12da297c57c88911162223c8b7887f111a3e442da89030d3614ec179871d0e361b3436586cf0de6295c87080ed29ea10d409488950ed6491c87b86f70eb652b20d9c7b9100e0fc40d98c030372286c50683c5133628220d9c80700b606cc52789f514a223fc4b5890107ce0fe488f43e78bfe16d42e185c90252291c03e85370c3e47c444741b380b60fc4403885f03662b841f38221081e457c75241b390be2a340d983f915c106ce1f381b2951b258c546896913370fe4a37485f92da241448389f705ba0884a358a550b92447c2078e94900f0fc40ef8807106b1ee44ae48078f720fc402d8b2903be20d452e8a4f12f2201c5494835923e20d4094855f0b86555442f87f51485217e2078b00906b3ddc445888f021e21fc42f875f2476266c41a485f90be290a594c05b15530b7c6f8491f92f617fc55443f1923e157c2e194e1123e016c1f9878b1556549c5a8841303720fc4594863095c3281450185ff15c12ca621994710d4e05c40bb900087e33f5c60683f0923f016c48f82bb2baa20244c6d407280a26340df491f923e520454581b902521ee4502860315c3258c4fa8a030d3614ecb28491f80b6550416a81b90252016c1f9878b0f72549c5708b0114a2180c2d78a4f23c2057492b926d0a761bcc48f4b0184420fb47524ae192f6180c5544ad58f163fec1db4aab87e61e2c1af4aa992d64f044bc4aa78ebe5322545c05b2a8126d62cb85a5038d268616e946a900f03ac403499f9ee626d4447859129d523d6a4690a11ee520d656a89b5134101c60bd807116520f1441a407180e2290a419ca5d1486295452f87f78ebe17fc62d405b8f721edc02d4581a69e3a3a11fc3e707d62aa206fc52f1425016e02d82f70fee20cc11f80df11ea23cc9bc800d042203545538c3281bf016c17b87f710660e1c2c0823f01be240447f8a8a81bf016c17b83f9070e08fc1f3822105be037a419c7f7070e08fc4ae838d0b02016c17b899f139e2a245288a050b7a48ec1f4880326b221fc4198ea11bbd267e1c3838d133e27342de8a4f15562a4a4cfc387071a267c2de8ae10bb227d2570c3e704422aac8cc499f936e16d44df899f155720c445f917c8fef016c11f8aab07261fdc9e583f52512067c83893350bea2756ae98e508fef08fc0bd8aab07260fdc07690e10de627544e78a1b1482)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116c2ec8ffb032e157c2e1836f0b5211643c7878d03423dfc30790b907e20a8c0ed893b062a0e2c31f8787086244f43b4436f86de0da41d8478f80e64a323c3c5c30abe1d9c64347698c86036417f46438de22d6231fc78d034217647bf860f21720fc4151838b167517661fe8b5089030804974445b876e0d8c58441a18342157c2e181972351096e38387031d063adc1198cbc8343116c12d82ff0341116e12d87690c7e0f4c0cb85c321720e2c240845b2c6e1e1c45044818716096c2e1876928d1116e8f688a084b71edc85c860f07e2190c32081a10b86157c1e984810afe078c2bc879f28ba116c12d85d9170e009c18a82f90ba20a8a2bcc139226113c61e183c914a512060b890b90c1e0fc43b4863307a6065c2e1855f0f1e1e7427880d90b5249a4342857917fa1202278c3d30c661e7485c860f07e21da43218641032e170c2af84451bc61e6427885a90546116ca5f479d8c1e1e7c37284451bc51e3e17c81a08bb303442568b8684b704fc89641a18ed218fc31e83d3032e170c85c855f0bb224fc0d0868b07060e048d493070b522f3422d825b074e234a12dc6430c82170c307855f1a06098428c8de30afa1e740b890b08343065c2e1855f0d16176449f876907a6065c2e1860f0abe46a498385a90896116c0d0872f0f1e096ca7e8a07110a01dc0db857d0842289457a8faf08e9096e1e985d90abe170c0cb91a9260e1da42d4845b03421e643c783d30bb2157c2e18197260e1da42d4845b127e2afc32186410c7a183c3c880ad177a009c18a817104b615f413084d7140e591c5148ab90a4a28b23c7c3d30bb2157c2e1819723524c1c3b485a908b61e7c0d0c93f0c66183c2af857f1bc605c40db8fd9110a281c0d084e3269630ca0d0c6430c8253f46a181a08bb30f4c2af85c3032e1da42d4845b0bb2190c320863d0f1e0a9414e80ab004e0c549e247a7941e0ef4506478fa172183c1f8477b8e123c2c78987031e291c26384870d0e0e3c62384cf0f1e191bde725870b0e223d8a349c7090e263d7a348c691022e047c69246919ada049466445d98dca0f4c0cb85c30c1e157c2ec82910f3e378c8d491488bb31e7c37281970b86183c2af857f1bc646a457744f18b86157c0cb8abf24121da43218641235216a42fb81e308b602d487e44818c7a0a8c227d5d504b910c65a28c7687a7183c0cb87d2874b1e7c2af87670db20be41d24387870e0a0413f8ce6870f33541428dc2863b098c66885691a0d0b2613c826f1b3615a476240e381c6016c164831d070e1edc5178a410786297a1b3cf4904c6260a173cf051b3e15a478b42c981c6016c1f782c90f6e44fcaea878b145e0c741c5841114360f4c22782e724964d540948a4103020d9a1e9d483042a4e04856804907a50b9e208805b089e1bb45ae90310c1a08f421882e6863b038c3db831c86cf360c1b3836906ca081c2408bcf252635f2240c2071b6a370411c8db0889f10441fac3f504ea0a046fd43f59b6a09ec6e143e3a46a289a1e9c2670282106473a827913590c7602d8d108593038c3db8a1b05921044071881512f50b2602d82fb24390b0e1378ec282f7336c13a8cd481c70c7416180e300b6113c51082c9143a0fd44f8817b00b60fd44f883f7070e04a43c8886d07c6202435383d3274e1cd41f58f4c85930c7402d82c9089f016c89f82c3063a016c0718129143a113c6c589ba889f016c4368a25086714d45a343f5a09e0fd40cf81ed0bea4cd483393cb2512275218ec0e302520c742198f77111e1cd443f83c71382522c506443381c6016c89f8791079e260434d8a08863b0fdc16180e302521e442ff805b071621b48258809063a104c3df82d50d4e320c39a83bb07a63b841e3827109010f4e1e9834112310eee076898d21c10c76404838b01c6016c89f898d2ba90b5e8758a588587038c02d82c302521cd418e8f768587038c09485ab0bfe0b0c7bb888d1f223fdc16b87351eee2244458888d20c23e442ff8895248e00ec1e389030da214ec17687970f4e113c25b87790ef61a443498da485af0f1c4b642c381c604a43c8880307161d4c7bb888d1f220b0c2088735281d090e6f8824318e50ad605892b51f4217da0d0d4fd206e0982071c0e3209e016c15a8a1d03420b261e28a20856b038c0cf83f50f22016c0d08767059210441839335070a0c8431b924b042e0dea0d0d06701c7016ca7882d7056a1e4416b8bfb070e016c1fb80e30b8254942788c8303420eec376837b2596179c870938f280a039413343bb85ae2fec07185c1190606841c383f72a4a016c30692cb077506862ff85d881c71e4416b838717f60fdc02d80e30dda1efc3c784330bce438437b81a08f1f1e3c05e47bfa71e1efc870478fa876584a37bc33f2a090dee624826081c7038c16b838717f61d9c1fb85ff00b618341bd8c8308660eec2ecc2d50da20f1c240d47f14a90eee16b8bfb00b60eea219cfc325e90dee91c842d0a9644141bd837f25b6125a1ddc6a719064eaca1d93ac85af016c16b8a1d15f21cdc18ec88f10fe571450342d78866575437985ff00b60b5c2e083ba85af0fbc18e94f116a25754208879100b6233c16b8e1a863b0c74219c481078e28ca18ec5ff00b60c742e095d50de60eee1e786f6863b0fbcaa280e329e21e4402d88cf05ae575490e96132a9e) (ReplayFast.packedGroup 6 0x78c51682f903c628b44b380ef144e14c42da937b112e212c20293e9070227c417e94911bee287c0cf95d108024cb40f84381a7d2078c51689670a6216d49bd889710964b8c50f83d327d210141fe82fd1ee903be1c0896703c628b40778a2529262244458888f10fe14dc2da93e90d320c5c8ab86f3143e5744aea89f107a71eec51040ef83c628b420280ef12ce43ac37987bd0c2244a4364853b27d24d7a1c0c1e3145a0be617c8a2f1446038c50f85b512ce14ec9ae888f10fe45f450342f98f6e288a0f1d12f2c8e0be44f893e907820f2c5108a1d1a1a287c18a85af0e6a44aa077ca2912ce078c1c08a2d07a603bc2e789f081df259c077840a87a7259c5168527137616dc184888f10fe288c0718a1f03161edc51793710ebe46dc8a68a2507c628aa1c0c1e313760e04b23896711ee1ee4511963d143e3ef457f41e383c6591c1e981e31452259c4f8912f07ca10c49eb8840886357d44b341e39452259c51681e309f227c20f1ca2912ce03bc21889671452064c511948114421ee451685b50a4e1edc1fc8a2f208a0f149ae8a1d111a4d041c68f9103c62bdc0df443192ce102c5168b6b017d102e4b382e511ee149c15e840907c20f7450f8fbd14410c5651583810b7e02fc18a893d21461ee45118a290fa2289a18ac31512cd0e069cb912e862b0c544f883812c8e0f4e3dc904715fe288a1c0c0bf0f7226ec51185bf0c0e591c34c853905ea05948e98793278d0c66303944e862b44bc17cd29d2c8d0af6420884910d2420c9fb41e38252288a0e2c2d50d261bda059c47f091a16a2057c06f0ece065c10181fd295e0e24ac68e0b11f501be3b381970f6e1dfc03794af16420ff485c88fb040213c418a88f680df1edc0d090b90c1e157c2e1945d0ece065c03794e503c60ff420080b3015e2a942be947b226102be05981e30f621d9c0cb806f29ca59cc0d087b5298202bc05a8319211609542af85c328ba01bc3079673034202cc05a81e30f6202bca6083191bc611ec3b3819709161edc0e28e331c5e0bfc56441c58abe170ca2e806f0c1e59cc0d080b3016a078c3d880af29820c646f1847b0ece065ca72947b028502ce0f187b107fa1d9c0cb806f29ca448c2e1967303421dfc1e9860f0abe51744d485d1038a403ca6080b309620c643278de30e5a51ec1c0425584aa29ec28e8a8084ab14942978a76838b068430781970b8605c40ad857d06c651ec0e241e38ece01bcaeb819729ca59cc0d0877f07a6183c2af90e1219e1d9c037819729ca1dfc87081a12172183c37f8a8f081501be2e196730f6a1dfc3db83d32172183c2af945d032e01bc22c9153057a078c37987b109fe14142fb840b04aa056417c42558abe1dfc30785f7217205c455294c11f8a55746f1863704aa3f62205c7b721720e963b381970b86157c5bb4255a172183c27684390d921e7412a82e31f022d5c29a935e84ab288c2788a3483c701bc0cb96730abe170ca2e83d30f6e06843da8459057a09543bf860f03c605c40138ad1298212bc2fb80b50632378cb12860f2ce6068403781970abe170ca2e83d30f6e1ed422c82bd04aa078c0b8802729821dfc25785f7016a1e9418cc7470e821e7c6c9864e83c701bc0cb96730abe170ca2e83d30f6e06843da8459057a095430790ff217215fc2be81e30f3e0fc4926854109ae025c17f82a5074909561e9855f0b86517422c91530efe068430796730a161404283916927a602bcaac857f177e078c3a0879f0c5e193c12a86c6857b3bc42008fdf1f3501be0d0855f0b8651740cb845d00de22cc15e42f99f8a15fa15ec7670b86157ca2e81a108ba321c0cb8fe90c1e43fc3db90b90632575420586ff1f460af435a83f105f2301218cc55f0b8651740d0845d002a1d9c72096730efe183c0ee89a90ba2470c18c84b321c6157c2e1945d0342117400a877f0ece39040ee860f23861ecc64387410e5a0e061b1926286331dfc4d487670b86157ca2e81a108ba321c0cb8fe91c82183c87f96730f6e0f4c85c864509563f6c1908e47070254d418c8bbd0749102e3b381970b86157c1fe9022863342e430783f103420f4c0cb85c30abe0c541b7840b28560a74aad86e51efe1e7c3ce8b5b206216a489a83191bc6024423d80ad2279102e1c582ff062a102c1e984011101102e0d0831506de0af485c860f07e20e2c1e985c30abe102c49d8b6908b63dfc32782a30af204e406780d9027a04bc0b88aa5227a1af45688643086217663d38a0888b7170c30781a112760dbc1e987630e821cb42bf87a506c606dc3ce91a51135102e1c582fe86df183caca4315a172183c1f881a1032e170c18a829d054607fc3078767164224ec3d8840b027204f4479825b8862096c64543158046007c15e860f07a6065c2e1855f0ece2c84a2e840127361b94324801f0c7612cc228879c857b42e430783f103420f4c0cb85c30f0a1e3415e831528560a74565836f0dc21b6c49d94c5226a193c0ff88f3110a02445e243158f1a1e140d0860f040259cc2408f7f25a10af63c687850342183c15e82010516094c3d287472ce6193a15ec1970b860dbca6281970abe170c3c2845b06de16a42ec860f034224ec3c690b907e20e2c1e98f7f1ff60a8c3c7806f08b20c54aeb863f1676284434c8edb1d660af46b9463f8a2e1da218ac3d30f0a)) (q (ReplayFast.packedGroup 6 0x96431a863d0d46245c11483ef06f50f4e02d87b716ba519448b94ff04510386a0980e0878b004c0db929886f7016c1bd80be87873bdc1988e5c86fb0f3c1e48a6a86930a041428cf086373eec151431580b6584c05f42ef802616842fb8ad7016e0a8a14eca0b01ea27ba130c9a323062692127cc1311b22f02126c02f0466230a0d9c05b070e02fa0c1ce7f04fe34c2057c28519c5008e6bf8e30803f09341308183049e16d40d982010046004400f82030032241474688ed053a212484192bf01ea237482c80af0edd0a7610182011d1a1fb447641838c9a07f401180110c76080c3aa88fb03062ac2130c3bd11f5093e49088fb049a1ed41e58928849b06cc4844245840207f42648d03017d081e14e8261017d06ce02d80bf03661edc1008203040e0ec41e783c31299081e3db81b300b602fc326820103fa080c2078261081a4d5473541b38f6e06cc4a2805b017e1924100863b0406251c37486d11da106ce02d80bf040207f4207840d152106a612780be834718cc9b2417d8026080496e411188b203fca58410da7020854079c04904cd03861138b41261a01b4072826109ba052206ec09129062b0435393ac804300640428021037d00963da8a3e8043004c00a817c8037062c0d44017802e5204071805b017e006c5198a430b6a283434d917d05d2081c463881b0489006e00b80e30036064ca40805b017e0fe40f8933521360c6c869824c8037005c0718a31078a1edc5284017871a064c00d90df002d006ea40805b032625040718021071a02fc00b8f9505f625f49cc4017802e006a010c00b032652041c68175124e535200bc1932902038c02d87b700420e340ba8927002d00860c9895b0bd21f4c09483f903e2016ca4087b7001e038c18d909b0ea606cc0ae8ab1009223e49c092330822099a00dc0e30c36006c0c9948100b602fc3db83f903e2426c1e188328037004c02d94a7071a1edc1fc94d111020df2009c0130f6e008400d80130c1e0372010c01b0026183c01088ef2cc2241c2f0890a8043006c009860f12160084473802501bb13ccb3b88e9121e10944924025883e004c00d877f1352072cb39887312010086485841f0026006c3bf89a90396009448793b70ffd004e31c86410042009435080dd0c8e1b9c0098111125a244c367890f135e151c3de4025803603cc08840218026006c010963b0f79008631c80dd0c8e1b9c009801b0836008401285bf28aa518c8768f6b06820d2447488df0546097448595b1162223ba06ec01b02224864012c7bd0027004c086805b0c8e18e4377939d124a006c20d930b0861004e02d801b0222106c0098647004218e4306802501c20372086c0e30b6a016c480810d004a244c4ac8104804b006c32386390049043600d81110836004c32380210c724e7406e860d01c31ba45fa40258c1a116a00dc01b095e0f4c20280e10c9618e418a874f0222191c20e86e703460bbc7f9810d05220a5c3d8952d08ba2d9c78083dd120d006ea3880e1230e18e408892bd121e03848c3891300260094010801b08ba4984a5144af87a602fc1e684ae87a7038418a83d30f7225521e9c3d3255e59b41e9c0e10c9618e418a874f0222191c20e84b1034604348c382ef1fe61ee437492ed0f620f4c14b952d1e023b341ce894a896312c44a880e0896318e425a80e1022212cc2589471257912ce3dc80e08963254c0c6894e81c30c5407087bc88bb0c5400980250042006c496873529450386492805b0c8e18e418a86e900261174070841f083a04449d2864700b6008418a86390dd2096405f801304320982070c05b0c8e18e418a86e9095e02fc009802101c203742ff8111083613ac29e88df0fea243a070c05b0c8e18e418a86e90042004c07080bf04b2581a257c3151259108e2118e28862b004c012802100361edc3da94a3124a0c544838f77112e212c485848b87ba41ea18ac48b0f6e1ed420f856128f2244c012801b00260084a5189251eee22444588897109604442fd890b0836192c31c82e3292214bc4808ef11a1a0fec379875511fa03a428181010e321ce418a84bf1ea5122e3da8925004a006c009802129461edc4858f77112e212c3f688ee862f0b8c18b410d8222192c20e86391fe604347d4445d843210c222dc6e91acd10c6323802104b20a8a133c26705430a8405f42ef8222106c20f82ee862b239c18a440b9536188a1f1c28d07610f4e473838180b60b6405f431591be4be449242fd87ca27ca151c2a3017a02fa0f1c5b5170903be4229164817f02fc0778a2303c60f944f841e381de288c05f81e307c2287a0f1c0ef144602fc833867a81df078c4f887b901de28b20f1c0bf252e038c17e40bf817e078c17ec7b91459078e0f189f1017e038c50f85b52446281a0f1c0bf01df038c4a18a1e817f078c51683150ab2591c39a83811452185c51180ef07a64f844dd80bf089a1a647d3876d143e23047c885b107820bf450e40bf83c602fc51643d383c628b4b2383150e6a289c93080be8703078c51680ef127a03c44f841e3870228840f183d30a2e288c07780f50ede287caea85250a6a28a451286fd0b92024462a8451245212621c0c1e314460e044f8959f140d0f4e4f8838181de149429785351452289c8598a2485fb26cc51041e383c6288a17cc59120a1078e85f93f481df) (q (ReplayFast.packedGroup 6 0xb2616489d2863b333c13c8da1050a334a164c2c9063a334a1fcc0d704490fde36080a48027004c24043f38026400a158c01305610f4e0098e6c8207004c08143cf802622a21e2c01323d50eee0098b5a875f004c95b438d802645021c5c01321f50dfe00990748693004c86c41c9802607221a0c01308790cae0098f968637004c6a143158026572a17bc01323ad0bbe009889c859b004c57d42bb8026556a12cc013297d095e00988cc847f004c9e9423d80263fea112c0131101083600984a083b7004c94741b3802645d20c1c01321b50536009910c8223004c86540e580264262070c0130449037e0098f9a81bb004c7ce40bd80263dfa052c0130c9d009e009802680bb57c453e403b80b6366405f40218f6e00ec010838d00b602fc50d83cf1411011e195926b0ee22ed2010c7b7007600841fc83f307ee20d2010c05b007602fc3dc80e100ba1ee4209805b0dda02fc3c58b5101be549c0108927014a065480d901d010a039408885970b3206fc2a88b5900ea49b406e9207067a0ec2010c05d16a2104c02d86ed2466008405e800d0116308458f8047030501760a683f300ba037ea788bfb0776202202ec14d07e6037c5a8878b00b6549c0d9892700ba02940ca901d010a165c2cc807524da04dc097920724aa0eda02ec1b3124e05341f9878b2a4e2d4402d8b5d03b604347fa805c83b7407404281110b32548c936405d8026016c0a686c90366018449383f301be2d4416a93e100763fec08680271a861adc37491e90eea0174048813f109a17e450c84b7142106ce06f814d0f160fcc02d9233004206cc92590d1035e00740ed932683670fcc5a8805b017a003404580d7163e060e18d926c829b037c9f0803b00b602fc20780e181c2038c57483c715a5038601d895d1316277a06fd3e10076550420994ff07f22572052c013017a03840528139037e26d40ae816f004e1ee40c140a58026038409480bd0076016c06f815d02de009c05289b5030627849f09627142605346c38a110a2e151c74c84a51429060e094803b143628648e585170a4a3002052c03b00b602fc048813f03064f8405287f101ba284429a8a18830704fc0488129007647cc0a6ca1b1426284436793d881bf04a401d805b017e06fc85e813f03661fc410c9429014a19d43dc818301be320c0a68daa8307060c5758daa83072b7c2968ae281c3004c05e803b00b602fc3dc82cd293e43d42e181792682024409f813912ba54dc2d281911ff61d34013942728ae0d2c06e82a30e562d6430682ee817b004c02d9233017a04e40df80e102e2009c055831481c304e40df87b902ba016c919803b0252489c3a98e6b1482478456240bd80b602fc919838680bb1aecae481bf00b64f940d788870286136449b834d05761cac551403b81c200ec02d805d124e0e3416681bf02de02f4353957d102e172486f901b0b42169411e944100b602fc1a4820d0306317a11ec013027a350ca55420d80b602fc1a4818319e208cc67e4183aace016c05f827f04de39cc72a94bb270e42220b3c2411b7102f634d805d071a249c070803b00b602fc05e93b5043218d43388f41050a09c4693929f1da502f601d840f01c201741c681bf163e016c05f80bd02ce4c14a0c941b030609a476941839cae355c1628e8482cf038402e838d00b600ec58f81bf081e02f479882cd032e508c15d837f0682038c207812900b61edc3df8de700b602fc134839d2b9a3a1a05ec33d0dbe4c3202ec05d0d36059a02ec05d0d4e21b4ab3900b0076016c85680e1017e104420781bf21be3dbc2d08183017a406495a825704b2050c8fd81db21e2152cab7418380b61edc844405daace00ec02d90ad00ba4a7c18a41678076059c070803b00b602fc2089233030609a4140951125da3b4a0c1c03b0822016c9198dc082cf016c05f84112466349c13f8e7081c300ec208803b02720384106869b250e059c0c1420d81221a9a0b3d2871a4e18c402d941516ba18440b3418380b61bb45c587a32062349c0b3c05b017e09bc13f8e5717ee4d2a070c7b900b602fc01d8139070e004c01d805b284e18cca0a86751f86520cb0a81390c6a0294207808b03fa2204048808501c2511c7fd87b70c261e2c5e59449296505361428d2e81c3016c05f8d2b0f6e2024070810d80262b52070c12900b602fc11f8a9b05ee0f1c39a820c81bb060c140828519e9029609c8e208077016c05286a7012200ec02e94bb0a96052a01dc05b00760f4c1c680a5215a02fca7e80ab2ace0962052c03b07a60e3402d92f300b602fc06e80a5047a024464180e104ea0a0478940e19d0609ec73140dd8076016c05f93ab01ba221420c814081bb024464140a5802600ec1e9838d003e0e2c02d902b01560294042808b21b63fec2b283c5075e1342052c05b110a10640a484dd17162ce201dc3d300b602fc01d838b01c100ee02d80bf07a60e340868d03040e01749d689d7047200ea02ed03129761a9c22984e309ba518201dc3d3071a016c08680bf13ae3e941038d03071606949d68885046a02440db80dd270a394c28c8d9117b6355472f8329007619b402e80a5082a396c9ee8727029a1d542b3816687df004ca1243d380b602fc1e99233124e0864338836707a6016c9198927043218d420983f304ad0f4e209805b017e0f4c10394fd0156) (ReplayFast.packedGroup 6 0x41451f87898f6a301a082c3dd0b6e0f045208409108e21244589083037204147bb830914720efc51e851701b245123c3d06701da106c200840514660b8c1ee83971dd91e0e945801f2926530c4b48a390202150425481eb200a4cdc5fc80268ef7181c7c247758b66409a3b4c77f08351cee301873a8ec714e493e4751ab520a6a31bd3c5040d0d0631b83408e4700f471c406d83fe01b21fbc20107ed1a469a4805a8537340c14d45e7a28e007a2a8c2030e4e0292285d2490a15149e2908892877710f41dd42b7856e1e22283d1470aa10d060088340854b53f415244b98bce2f72215cbd304c609c460c40958952182404a417d8d1e4a0a08fc5ed0bd624ac29341198d22344c6b081191ddd0476031817c822f045c08e8cc5024a351208ec11f085501c60388c770a0e047463342c99bee37ec25c8df480e301c416446e9872e0c2c1ca417b8dd209e40bd46e982f609fc6da46e398da31c41188c6a8d8f3abc73b8233196d1a96698827b1a311a4e20f84ea8c4304cc17f406d814e01b4013459b847a0ee2283c5070e4631da293cc4b0bed146e2cc93028a0f1c8c62b43f78cfa0fda279c3ff0d8d0a7614e8a1889e313c451983bf1469117628384ec883b338c13f8dbe812b0fbc905809487df018c9de438b81ee146a169ce9305663b8a04cc45f01310b3e7668f1d057e3a7a08ec11f02323172038c11d00e10b266658127198d0ac6a068f6c854314b45a442098ece0e1208bcdf719c6045c6a5417182e2009a017c02f041101c63918ccb022a346200ec7b1003a0b4c30d807109b213cc30887bc80e300743d8807103fa2d2c15083ef04ce3e0c349838b03450a86b0d952d0ce21d343cf9241043218449b7804d0592299c1df8a5a80e307f40218224803b00741088070803b007414a80d91fc6190427581370f6207ba06fc2e314c901c60fe8768803b1ec400e8751104e01c420f877f0c2203640fe82a10eea037a038c77f07fe149c0d4401d8ec6036416986f303fa01c415093f90d8209742e8800d003a0754158831b059e29ac4e185ff05be5284530854b25ce58b47c784eb028a178c532848d00ee149420e91a314890b3e16980d900e20a842da831b0ba20b3c52f82f107ba1024424908310f6188453a85f92c590b3e038831b05a617fc06c82a127f21bcc17894a1220618fa038c2d301b21bcc364845d167a1b8c03886a50636166c53585ff059d166e2cd85ff05e2528431fc3c114a9166e53a930105e21a7474d445d86361b2416986f308ba166a167c2cf14c1166e4e08a5314be0b6c99285ff112252844588a550e3214948598a5888bb16d422e8a6b05e20f74204884711621a6c38b445d8bfe258444883c111620b7c38c94a10a4a51f4530431b941e286c1e08a0c85a70c6c41382d30c221eb43d887b508ba166a279c6c109e632cc31f459b8efe18440fe841f084a149c3ba80df0dd207c433a81fd0b360bdc108936d0ea9037e7c385d1002a00340ea85f70b42037a3bad3f907dd149e588833f20d1117622e952d0a4e442436085a10c7d117622e8a688bb72a2453483c114b90b4e3d885db01f20b4c268874d07df03f40fe83f9044a4cd40288267026e0fba169c1fd0ed2014402187bd05a60a549fd47698f6208923b1c4170f79176e3d885db0f790c6e2a08101095237b499b85a50f521ec40f985e906351d462548541266e18443bf94850637075418d474d8ce21b9239cc65b20211cb63968a810a4229ca396c5350a4a29ba395c71d27660c2237bc7e706111bbe17b81ea838b1dec0e2870f0ded1ba606881d5259d0f1e3748a53078e29aa18dd32f03fa009c18d805109d11bb61a18337238d1ba61e683bf14bd097e12f8abc8dcb097c7fe43e384be4e4205fc3e3017d0ad612f82b486df0dbc05f4013802602fa371cd6f017d0fce1f980be85a70b4c05f46e19a7e02fa36fcecf017d0f4e1e980be8dbb377405f46db952e02fa1afc35f017d016e02d80be8d8f097c86246bd84be2d7235bc25f1fa50eee1dd80be8d43097c9a5469384be50da1a4c349017d0cae19580be8cf7097c82041af84be06ba327c25f1569193672c80be8c97391405f464784be1d42321c25f25bd190658780be8c5f18bc05f463f84be2f2a31cc25f10ed184e12f90888bc3097c6a945cf84be42722d8c25f201115e612f87d88ac3097ca13455184be44ca238c471017d14c612f90ac8a4f097c9dd451984be3c9a285c783017d141e12f92b4843b097c10e450584be221a15dc2bb017d096612c80be8a03097ca5d44ff84be50a227cc25f287113ce12f938e89b3097c90344d184be3eea264c25f290512ce12f93808963097c81f44af910602fa05ec0bd017d128636e80be89031b6c05f4299853202fa14ac295017d084610880be851b0a3405f4293852602fa14bc297017d0a4614880be81b7036c05f428f851e02fa143c287017d0a2e14580be85130a2405f425384a602fa22ec25f1f01034e06980be842f097c10b421984be086210ac25f04290bee12f82fa854b0a9405f445b8dc602fa21ec6e1017d0a6e14d80be8863097c37440cf819e02fa06ac0d5017d094612880be884b2c9c05f441f8dca02fa20ec19f2351036606c80be88374564200819320ce4cd40f88101104e0c847284419a50a009a209c30b0699103e66d827b19cd)))) (q (q (ReplayFast.packedGroup 6 0x2f5c08d839f12d901d60fe85650b3a168412c8131162a01d203cc07902d62fa2127c2f5159d01e603c82810b3a16549378293093a04e4afb416b80f205b40b5824f04ca490421542658bda157c2f182990f4a193c60c416b8ada05aa0b6c281277105ae2af805e80f3047c140845f03fa16742ca8265093a129c2808b730e7201e45ca8781255a4efcaf08ba080f31ce4192855f006600ac5e08c131c9e214c41f8a670fb21fbc3f18a5b02d605b41df80072a7601e450b4739974600cc60e45018b2a1674132849d05021ce428082948f03157c2f185ed0f4a2e7c327c793150d129e2ca859d04ca1274335811f0502117c3c084a70502047c2ca859d04ca1274335864f049e1bac39cc4c9050e1ce23c0c64f049e2e8c37584c90f020f5a375c6eb052a09bc5e9464f85aa193a132c11f08be099494387bf049e193e327803317451efe943855f14ce1f9c52d83bf051e2f4c1cf805f0f7d1f9e2f792870ce2010c2f687d900662e6419b8219051e0ee23ecc399183a2f046098e4f109e20a419687bf981e0cdc608464f849e00cc2534265823e0a04264805b0bda178c3d2855f0f7e29e454387d3173e00cc132864f18311f4e3e984bf0f2631123e9c79317451efe08f84c908be0f5c3c084a70bda178c08f87a505020f5c22f84c90f021e4c53e805b00660994327824e8f0331145d18037176612fc0198b65049e0a1c5e944c98bda178c3d2878107ae13241428ba28f03157c54383cd14cd13261eb8285094f2e3c2b48b9a823f158c2af811f063b19d43aa411f863a010ca989599063a568408f84c90f021c3c5f2431d863a016c2ca859d093a19ac2b1855f0eaa5664a5b83970abe1efc012856d16050c762ca859d093a19acacc84c9094e0a042b1855f0b262f4c3aa93bf063a299c1e48a3c8f7f30dc1998bc280bf017c53347818abe2f041278c1d066628f2264c4a70b3a1654264849d0a620a1c14a873997a610d622f8b9117ca2f7c05184348c9f04fc17f44c9899216742ca95a1092e04fc273c05b05fd129e2ce85952a36129c937829309921272253c4a707c6016a253c0490b3a1654ade859d0b2a568424b813b05024c7c5e981fd133a129cac484e7094e56242f685e30f4a1ce42af864e89cf17b42f187a50abe2f0460c8781049e139a08fc5ed0bc61e942f7855f178e313c61f811f066656fa39cc2ab1771193e96a8b0489cf30741998b1285030a04273854b0bd6178c39c84ef05f619c42c98bd30d76193a39cc4e709ba0a042a587be8b2709bc1318b94874315243de428189ce15242f585e3050213bc20f805b0f790a060fe855f0aca0f4c140900720360d0c2c94281851a2f4c14c805b09ce15242a584b508be157c2b2859d0b2a407c1408be517be2eec5bc849d0cb600b42138855114a1ce43c8879304da2fa2140cbdf03fa497c5f1865505020e849a38293133a2f4c5ea82ab174d0e865ef84b50bd6178c2778b91051e3f1c5e9428185020e82273c5eb0b3a178c2ca84e709d2126424b84ff05311e9e2af927e87432e4413c94d917a90a0614093470f7e2f4c33882632a262f52140c28107421e9a140c2810f7f4d1c6bf8be48f4f4bb45e945158a5e14ec4b942c38a2a0b0a3cec79d1a1d0e361c68d0a8f3b098c68f478d8a2a34523c4c2790f061c1c13f8e668f0709fc730467b84ea33ca329c21900b5162e02d87b72bf9161e5e982631829145613c82631a090a065f28281179d03866af8d5d0e0e356a041c30f01c100c623594b90062020a208c515153214a4540403b882200ea2b6cbdf177615a45f44515953225e2134cde504d236fa272c8db0125106e6df82811c610e861348bce872757dc99984e5015202b43cd867a871b098c68d42fd804a28d210bc367042e09e413a82631b66129c66c42179bb609bc1348cdb094e36d210ac215042e003c49a41cb99ae33141658ce88307095c8b080268037062c20491b910822114424883110fe427c841835d0ee62584329801a820b16dca199324804b04145208025253a27ca082c10512d200944f995f3030604144b4802513e603ac17e83fd0f6a575451f853b037338748748d48830704144b4802513e603ac170904d1465041601294cb13e500960828a31004a26f40c18a3f0b6e06e48608308837314bc29d85350a4a28e40dc896883070094082840514620e4c3da8c3907c20ffc706402583260b8c3c18969030628fc012893d27c2290451d8a39152a1b3c37c851d0c0a03a438c915d03d622ac51981cb0efa453a0c1c78312d2060c29785350a4a28e40dcca37216628ea0c1c0ed03261e0c4b4906d05c6007c1d08a3b08360404961888d112207ac8028a371f2222c42f485ef0be6060c0dc83c50de628e428a912d08b205741c6945314790e863c18969208e28cc30a82e3020a28c41f086f90f12459c0ae856d147217f42c383a10b6a53ea1d0c4a5111620c443490570b1e162c1d0456d8122007c2a58931147a16ac2fd92c51c9222343478f910ad91e2637c8a3703721e1e45588b510d2420c6f085cd0c391e0e0828a3107c21e0c43a8a3e8f07411c3c4441b832624f49618a3f0f0628da082c19f080207b42fa906714664cd40f8810512d20f748ac93f9083628fc29d8e1d1576140cae9441ba0ce1e22082c19f1efa1e1c16a80ed083626f48ac86f31466) (q (ReplayFast.packedGroup 6 0xac2375c0b50dd519265988a6a896718ec32486e709651ee6989820e8f031aec218474786460c7c1288211004d1d0625580cc8d833bf42338ef88d230c440134643846a3a722c5c7410e8e02921c9cec704de34621c6c38d04f22bc21c0c0490ce20e4a02dc03b07021e043dc858b25da37ec055805b2772190c34886c11bfa22f438192fd0a9637da2c5c03b0f021ee42c5805a8f7300ec02d8ae700b600ec3c0878da4820d9a3c0c03b00b61e043c1c78304f209bc6ed4783ac02336a3c0c05b00761d84207817b1fea016c3d186a08ec32e4413c8bd4881f103c6fd827919cd103e142840e8e730cf48644639a48a442c3f842c385861e322c5d2ed07e9141605591f8897b09747c39314896f08cc75d440d9a4612ec25e8f3686f71eb4afd42d78f62506c75642a187ba297214fc01d21c1061629782a081e703cc38687071d1103ce73f87011d0100868608f76802f16d400b8a5321824afa00bc7b914ba038c52180210b6a25b40c289f70f6e005c52f89c10bfe4d6c50640218042016c48287b700761ee452f8a5d05b21b442ff84b714aa0b5c206829f0c7208949cf858b01e60dea16bc05b05b21ee452e87b714be17fc36884b714aa00ec779858b0a0a152c5488eef0e9a149416b429f8bfe038c521875f138227dc9a1888b1062429450642838ebe0c9400f90b518b622fc2fc85cd0bfa17ec43483bd14ae296c6f0855f078a29620e4c28312d61d7c0e491a712e1072630d87bd050617240e4896b0ebe0ef4828896d12ee0ffc0eb873885070c9430d80ed0f7a007c0c982f50a761c3c43a93f507b222441de83c91162290c0eb8b112a5a0a7c9be82532c9e29241418a470b92462c3ac811120a2448c52642838c36469c14195928e73183cb2d91972cc51c3e1f08874839325ac3af832501da007c0c983bd20a225b44bb83ff03ae157c3079123085a2f244b987b318fe1d843b2872f03923dbc2bf45938d3216e458342d38b26283a0bbd21f13f105c60bb8170855b0b4c15682a71d7d1bae81e825c8413100410446b182221eca329ca030a5e27f2327c0c91fa22cda323c0370cb612fc7e546379646223a104c19f0411168601d838e8b270884522456d8abe075c5bd911886fb0df417e421586ca08522b0c64704cd146612b82088a0f02d47dc41a18e8e1d040d080a48a030f648708aa0899319843318f54896707f41008206894f180c86e443594c6147453243f39506148453a43e38f0634621ebc30f01790e863c28518863b08ec72142dd85ba3a441198c9a85bb090411a8c8c8567090411a8c948557325411a8cbc850308ec6d842659c9a3a0c11d8c8884bf04f4afb42598c6e093e36086b5040d05b6763839f1dc905ae0318026826316d41f0801a823f047c5ec412980b61abc32d8037097e4aac5318a570fc60f043e7411f823e0a4c1f183370092086431a8131248217b42f195150f4a17842af806d0fe205ac1eb8129078d05ae08f82930092086431a83e3066e04c412f827117a504c62f785ed253e0ee208fc1310abe15940b5905f023d05ae2b1855f0639047e2af806d0fe204c40b585ef0bda158c2b2811f099209dc18f82872b1d05ae259829482630d0c19b8345023e0a549bf8bd30bde157c03687f10bda092c1dc855f04de2e6c5c78ba3172e15a4098411f8bc617bc2af806d0fe217b42f584ef0f4a13241438bd30772047c0b587d30f2630ac1cf8a5682d7157c61383d702630e7c52d411f8abe01b43f880c114be0e7c611406d80da157c922961b00b6047c3c8816c823f047c5ec855f0ac64eba08fc06d00a2157c92285ed17b2093c243959d06860cdcb0d842504ca05ac098811f181d04c62af806d248a2f64127961b00a256741a183370bda10940b580d900da014433b8653026105ae036961b02d62f4c24382650abe0144922867703fa158c2f18b8107e64ab4341825900662e4c1598ba084b3303c5e08b9518361ac43e0424f80da586c036855f248a17b4212824f00da122412c42658abe49142f585e317560a4c276425997c22f8c389870d17aa2eac5f2424f80da014433b86530abe49142ce85950742127a0b6d10b0f7905ae146828f170104c617189a705ba2b7208fc5ef0bda0a345e983b9073e297a036c11f00da0d0c5ec411b8cd6141a03cc079173e09ec5ca407984f20a1460c406d823e16742ca8079068a01b4098849d023649bc608411b823601b4140816b172a164c1428bd3277e30620b5c11b00f219d41408b91050a1bac5f2411b823e01e41a2806d0236047c03c834500da05ac08f8079068a01b45e98c11052a10d2098c06d023e01e41a28131250e3042098c0790cea1584036811f00f20d140988bd302d70a1c6084131823e01e40368345086a046ea8a8c1080eb00dc25f8b65176501b608f8079068a01b403a8bd3023607f44ce859d0b3e16842ca82ab2949046e08f807900660d145cc407580da047c01980790cea05b403a8b9f0ac20a3a03ac5630b3a165403a849707ee1c145d0407589261c3c5ce406d823e00cc03c834500da05b45cc406d823e01e41a280331732047c5e98263042217b42f78079067e0ee41a285950b3a126424e856500ea046c03695ed04c6016c5ff8c1f046e0e7c12789868237047c03c85950b3a127424c833f17a6098c03a8bd30bda17bc1dc8ba716f2) (ReplayFast.packedGroup 6 0x22c41ae82af0e35167e02d81e90b121bcc82389c30ada17548338a448b13016c82389c31de23b04522810127fe15b21f1c01d03d2069c82383e28adb016c53243e3a0ce0f8c20bc05b13850f8e02d8a6b148a1ed402d937114d1069e02d8a5283171ed452e401d80b607a42b6801d031625b452e83e3082e27749ab8b171002069a20bc05b0b8e07a42dc85390d32105c59786b3192e2cb41728b170d9e2a9a20bc05b16550f8e0c5856d14ba00744b681e9082e0f8a279c69905ea16e403d81650f26217220bcc97138201ec29c87430b22163454f9127220d0f8e02d818b0ada297400e896d03d2290c3af925305c2592c4e085c7044b0b842dc85390d322daca648a590d9e1acc52b418b803a07a4588830103de411c112906707c625ac4af875f0316465445f883119bd0f8e833801d03de089482383ff03d20b841f1926d0eb242dc3a188cb137e0fe6425916487c700740f7822505c207a42dc90470de60f8c34c8beb116a22bc430887f0b12455c4df43e385c21fe44588bea844b016c4ab90950de625bc82381e91386069e03d85390d320b9438d88b5115e40e4430887f236a46245338607034d075e02d81d105a6268200ec1d70039082e10882a483af1e443e9819d80b6411c1ff8b51162254b40eb878b127a105c83384f31efa4cec5b18225266a4d8c06a819d07c63e8c41387472a520a9409981d1072a05aa00ec56d03d2297449e8a59003a574452186f92936175452b93e11381007602d893d14b2148434c89050de6526c52b84650a9a00743d88a5b292a0fe439a93f90416452a2b6c05b0c3656122b2c267053619c437345639f6a1da21e7c6f90a3e1bd4a5088ab0b9a21a46f0434180b60ffc0eb878b2c9e12a4a80859f0aca158c3e2810303b6140c1a0437b85be0742141c3e520fd082e36482a283d30a0c4b881e914e60f3c105870f148d082e10589fb03d229cc1418971079e419c43a83dd14a9082e0f4828312e229cc29d83cf13324fd20f4c1e906f617da0f4c3cf050625c44fd85d914aa1ed43c59047162229d44e2830103d2082c53886070ada291c3af91b08bb317642fbc7b514e917661e083ce8507016c1418b1b13f50dee94e83ce85070a0c3da8a73079e1764171863f02020dec2fb463f879e0a0c2ec863f07f62d5a31fc3cf05c60a0c2ec87b514e617de5238131138a411c5ab428380b6077c1e78a75050624f43de45d98f6a29cc3bf890d0bb21cb440a86111bda16741e245d98f6a29cc3bf85d90d922d3c53892c5112e212c1e782e32922102452383dd1a1a29522ecc7b514e617644e290b91f6a29c452385fb0ebe320c9b445d9879e0b8c098935f1002291a1e7c05b14c10dee02d837b112222c43968ef10de60ebe5a981d086f729cc39693f4850707a40f7c05b2b0907a60f489fb050607bc4e2429d8bde0dea141ca710417082c523863f00b63434b0582fc84171cd42d7875f031646341e088bf14aa20c43928b1083d307a44e289fb03df411c31f41e993f607a4303855f2ae218fa0f4c90d0b7e181c2af846512e207a442290c307b20f041e58a55004a075ca968ea90f16276c56d83af0bee1b1417b837b0af107a6232897110fe427c0f481d180b620d417181ef1432082c4f783e505060a744b2876f079e28340e883c1143601bc4918a16879f016c0f78a19106a16d489287bd141201bc50b82f985f2510a14ec05b04160a0c41a89ef07ca07bc1718a19022614ec3dd82ff141a0ff46f94283906a07bc14e420b80b620d40f78a19041626e42ec8a0b0ebe0f8443a8965208e28341e08a1b0efe0f3c504838f050624e450843cf83de286447990b9079e285c8f38a108bb3082c4dc904700b63ed42ec420b83de286441a82e3034a04c4505820b141a0f741e0840910ea286c4248965210641f46a88525077e284c3178a148417016c105483580b6283a0f7c7b503dd0c6e17188d483df0c6c41a89ef20ce07ba41ac05b141e4a7450d420b96221ba410541ef94360c6c02d8a0b106a27bc3af8a0f208e2c444dc8301031607bc5f8896483df016c1ff81d7141e24f420b8a1503de4fcc509483580b64a74507431b80b60c6a419c03f00860a9240fc05b14d50c7e0cb8191063d205e02d8a6286fb016c1be48158a5e14d4536403180b200c2404cefd194211ac77c480780b607f410087e690071bec37e83148807016c20147ff9e663cec25f8d228ff73e8c15147f584de3b2a352c7f5050a1a923facf0d04f234c23f7c05b0fcd04c63af81308fcf1f9c5a587ee8f6f1f9ca6c8ae6842f1edc10b47ef95ce1f9a10bc7ef042e1f9a3f7cb4b0fcd068685c81a1071d139e06c84e6808f0e3c02347eb8efe1092018c23b00611f9e20f82a301b2139c10347e3891e1a9a310c78b16bd0ebe1ff83ae8af309740889094809301242bc403b807618823ecc45f16c1085619b821489f313e414644058cce15421f1c10126cd038e4bc83e30f6e25ec071896b0ebe17fc9c5896487c7257c4b7897905a2278c4b142d1880a5404833952d16c603a44b5824b0de60f845b382d1292109d61f1827504f233d23e9c05b0f791f3e17d84e68f7f30e46038648896f00ec5a542cf998212dc74342ad855a0b3a0b5d3b502d6314c642416b8482327a0b3ce1302ce31ca061c0a30056030c59b40a7807e029c0b542b1806a))) (q (ReplayFast.packedGroup 6 0xa82130c35d12d643049fa401b86ba25e44af85b704c225ac1ed875f08ca006a130c7d306ba257c1cc897903ae1d9c0cf8401080e519c37993f915763c941b2859f0b2e17042c889771122362c458802504c2158c0e8851516a5167e39e85ef0802519c074819f0ece25e44af85b703ae0abc2d4841112ea112c97283088b2717140f4459190f63ddc0f48fff12ed084e0bc82128b134f9c8c8458380de1f4a206c40d0ffd068610381390545016e02d81a08ac7016c3db404780b6011a2aec05b0c9105de02d81768393016c0e4450180b6140221ac05b08690bf602d82fc8ab7016c37443a580b60e92278c05b09e1037e02d80de8a6f016c96343c780b60f1a291c05b0bb513de02d9416897b016c929446580b62d9a231c05b0f89101e02d8ef087f7016c61e43f380b61efa0b1c05b02c50eae02d83aa87d3016c8c943e380b658421e2c05b22610e3e02d838e872f016c484439180b60e421cac05b14d10d8602d8a4486bb016c4b7435980b60e5a18cc05b13f1086e02d839483ff07fc0fe83168337016cab2800f043654d419b819b296a505a18bc88503a10a069d4824105010c4e18983b0860707fcaaa82570db10c062af806d0fe10bfe04881e885af2adc0e842d3893607a2157c767033e462a150c77f21d6200c21240f787ca03dc29286f9100a079c27b8f610b1e17749ba429fa21607a214ed0d50d5203020f6d10b01810796252851d089a1a748ec419d8952061693281e881e3016c078409580b6507c02d81e9012a1824303944514c5025602d81e9030a25bc2dc80c113f202545229357138606741f4875f0d3216e48bf876b2b5e299a0cec05b148a27e451a83e920b5025602d80c1030a1d9c04a89c30b8e07a40ce81e514c61b3c0c68a6700b625bc29c869916ce1c74afc88ae83cb016c0f4896f0a721a645b3853f00b61a9c17f8f0a833b016ca05896e812b016c0f4896f0a7227e40d2807b0a46299404a805b0f2207a434c8a630d9e0634533877b18f254ac63d418580b65044060c05b03d206140eb801d14d61a6406089c3033a29942908b6b0df225bca4d85d514c62914ae8846503ca4d9c41381a31fe21d3c7ae419d80b6007406089c303ae07a449e896f0a7201ec0ce8a63012b14fc04a8c76833b016c00e81e912de14e45b380c11386061453581d70d321b3c0c6871d14ce0c6445740c180b600740c28a6b03ae07a42dc86990b8e0674522875f0182299449e86b312de2d9c53185390d9e5322060c05b16d61be44b7949b25ad007600e83c10182075c0c2801d03d229440cf8401033a273c0f6897b127a57440f88407150507b61ee9154833b10040cf85c703da5742060c185053a0a7c543875f003a0f6c0f481d70d3242dc45f88c710623eb4060897b22aa273c2e389d115061acc0ce8a7c818307a434c8a870ab21d7c49e8a8307e6185c22685931f4e118c060429f83ae07a42df86070de2145cafc963e853b0f0400e42619e520cdc10441f3963a46020ebc05b0f7a061602d87b5030a07cc00e839924a629143af81e90b721a640e882d30d4e075c16f915705ae25bc45f88c7119220c47d688b1210646641ac8361132a270c181858f0ada0bf470190b9102e530c7f38b5483e7016c3da8ef10de606140f48261138607cc2b681d105be149a0f9c05b030a1ed413089c31de21bcc3b38401033e07a434c877f003a0e640e886a705be01fc14e896f020207cc0ea8d29097a22bcac98817053e1f9a14ec113013631e2130c05b0f6a06147788401033e07a434c856312de09841728b6b0ada1a9c17f8f0b0317140c0f8418580b61ed400e839903d2062c34c8301055e293c0cf8ef1030a27342b189790a720a845b58a8103e2140c3538f46830b016c3da818b03d2061418082af149e3bc40cf81a50b9607b60f8829d03d90abe34c85b9055d0c060f487b503161a642dc8401149e0abe6769156833b1d7c34c8fe70b1e445c0e8418b833a0f640c581e8833b07a43bf85350d32469c43d875911221ecc45886f32c19062e1718f42830b320c3da877f003a07a41df83bd004a42e43a58b4f084a1b240c28a7b139a14b417185b90e3a532445a88af0b1a218497b846f02ba160a0c2c5350b720b8c395401d803a1ed40c59047030a0abc0ce8a4f03d21d7c85b88bf1062062c5888301241e27320ced06703150076157818b030a00740f48a89208e06744e7897b062e29441fd82e301d21d0c29c85912ad50c5e82389cf16220c0498e87f31062483a157c2af0a6a07a2157c18b030a07a49e7889111620abc3798316855f0ffc9368759234d062e0c2801d03d2297c157896d0316016c170861b0a6e4f3c44b8891109622c48b28a431de21bcc5f542af830a07a400e8a5f0f6a2974157835d14b21a64171878713290d762b18a430ebe1dfc48281012896316c2f485ef0bfa0f1452b42af830a07a400e8a5f0f6a29741578a59020214d48d382e30ebe2c2c52183d928cd0abe02d8a5d138200740f4851f089a1bdc445888f10d221fc84f82af1486067c2008ef10eae07c2157c6150b72455c7bc916b254e47dc34b85590ab6157419987cc830b016c00e894907c625bc52981850f6a06720c2c81f00b6411c4e18b1106020ffc0f486990b121bcc2cf810106820fec8848817148a061c0c2875f232a514445f88c71062) (q (ReplayFast.packedGroup 6 0x157c0228031087a4ec4240806d27864fac0d783770106384410c86a900990866315811a835f1d2c2f38fef035e021c0e8814d0d36218c2c88f38835f1e6c2e08173226a06bc19182190de2046a10cc3990e960c9401887911cde3cfc69283d5006a20e47e0835c835f17042af872909c90466b07847f008a00c421e93b12afe1e7c018843d0b82120400f855f023204442d44119a42e4232036c045006219dc92293e3276204640d7936b00360a6414a806c835f00c408c828f05320a547e79245008a19dc9d893e303fa4f0c04393230ea2414c0a681d10d36218c35482551c5d046602280d18cee4ec4991926880db1144a8e8118806312dc0d7840f006202ac03680d10d6d00c60d784b7085601b406880310efe02b435b417b872609e41318d0880db05ec03680d10432158cafb421980da085625b83f482f705ec036c215096e01b43c1421580da12dc207806d096e0852091cc71175a048c66d42158b9e0502036c0d12bee034400d84b7042a086426e838100da161c29c81e88433034400d82ed042a12dc7a4421581a24d1a06bc49b03d2035c10a846b19490856233846d1945035e24d80d703d1069613f867b1a2d035e7858ca708d23c12068c4b7035e03441b3404d809a218c12a40d1835e085406884b7034903460d78215096e034406b83f504320e841a2827b1be108660d784b706cd035e10a84b701ae06bc068821d04320e8210ec1af096e00c410385611f1613c210cc21d07e906be10a81af042a490425b8ae6842b12dc20784b700621e0c3b086a082f712dc0bd41d789aa1f1a0d7c0ab035d072e26b8fea837315b4292839480631844018860b009a06e430880310c16179412a909301e106e63d186112bee0bec207411b803614cc28a8a7a809b07a440a852d14f500c601880bb0f460e1c3d08031050a1e8c08d866b0a6208640268e150c1e18449228791066e075a08dc11b03721e8c01881cb050a074470a825f042a31ec71b823b1ba9097e308860f00621e8c14292451c2a17843c881d79c7e38ac6c6865f1c11072e09f82fa837300c405d81b882371e8c01880bb096e1a92018c7a30c2200c408d87a30c22097c1b3825f034b4ee41fa4031834a0bec0d282d50062182c30786110bf217945338817072a4b14369888d1122215c45884c5130a1c6425281e90de6499c2b641a5806218443d182d91a3a1b4c40b40318c2200c4afb81a503731e8c20741a580620bea04ec49b03ad00c63088031013a04f43d1811b88364ee4011409d80621e8c1fa861127720d9a018c60f0c2200c453c86d30f46339a018c2eb0c1e18440188ce319b61e8c3d08137070e581c9228fcd199e4e8c26881ca80630694175860f0c22338c66d87a30f420f2409f83872c0e339c17e8c59248a3f343698ccf19c2335c19e83430062046c672405d861a0c44521401d8372207c02e829d140a007415e87670e7a10040cf87d30bde07540f885c5013a042a15eca51103e0a74502801d03722a0c02e801b0a522df437c949110820af44348a892652238a14ec1b91506207c02e801b05ea14a41f2881f239a446a02ec7d3103e06e454194cb140a007414e910b0a9e294402e83e10df21afa0dcc1b90036150c2ec8a888a87207c49e85428bb3207c0dc801b0a86207c00e810125863e3c0c9819f14fa17644e74543a99628120dcc5db1512207c0dc8a05003a526488585430bca435453e926514a214cc84041b9903e0bd408981df299a56c41f280eb14a2273c2e386b314fa14cc0dc904d14bd06e6aea83fd037117762a181e88bb7186c3e945d99d6a29422eac111016509fe13c827f1cbd04ae89b87e5025517262e481e885570aac13245cd8a6614a453b45cb981607422cfce311c661c146fb40f181e2194a2cbd4550fa511ae781846b1e1516463da8254893b12740f44563a5da1fba232c69b03a10e8630883a10f4911461a28ae4886b0a9433681c8822f051c08b801a88330a947db829a828305048a1801a88231e3457343df83260dd20b4c16f071205a4186954687b71e7c3e9427b84f638521bad005083102563e784b703a20b5406c83df03d202541ed869d072a1bcc37c85350b6615b43178375103e112c2ff93d1287a223c364916f235d0f7e88587cf096e03640e882d5072a1f4c317856d228a299c34d8e4887b707a404a8395079e52842b685ff0c5e207a1dfc56d0a4210d429281e922160e521aec3312cc90bbe378863885a312dc1498ce4858b0b1466641d788d607a20e4c2a52a5e0a6a071d4cf03d100a614a84ea804b431c83e402188a207a200dc35d004225b400d83c10f6a25ea010c02100520b444b140218f6a006e00d89630042257c1ae897901c625b482e83df077a043c4f68025111625ec4128f770efe25cc4bb874b077e1092010c35d12f2006c4b180f512d60744014869b2b3e01bc4b68977224a3ddc31b802480370d740eb8979003625b407195012a5a064c177896b004225dc1ed81c900490f6e00d896d01c642e43e9402180420d72177d1250ece575401290910b223ffc4478977054321fc130c9b103a1006e1ae897911ba075c1cc87d30efe006c2e4826100de101c4bb82a1082214541578f8f0dfa1bec177806d27f2085a150d2c5112e212c23283dd081109861ae87d312f223740eb8261082214541de8025077e) (ReplayFast.packedGroup 6 0x295c02e87b50109022e2428222810b14b42dc85c7003a1b3c2348a3327fa290c3af94c905e2069a02ec05d010a1ed41f940858116295c042851703a20bfc03b8a5d0b66530c447887f22de58e2045c08503a20bfc03b84850906297452c887b0d3a07ca042c2470446069c123805d1466074417f8085011601dc52e80171486065c28481b70d3e0d2c52c851f23022d1c7d68a5b118e439c3978af486972414254834b13ee4a7400e847780620364220434b82020dd2123c05d048e2974561860b07e5091e17f8a5700ba28cc28483f329c606dc00c967114b501760d381d105fe021404589050d3e01740c9849306ea290c099941905b608847f28e9a80bb05a402e420581f20dd20b4d57713ed01760e882ff010a022c03b890514ba005c521838908ee009c02e816f0696081487a816914b6087c7bb869f111e2064123447783a20b6c17f81d114ba005c521849921ea296c7bb888f22de17ec2d9807722ee04fc29a869d294211dc8c086f30896144c52c4499826604d407d8a5905b6566a249c197010a022c8fa837501f2009a0f1c673070d041614285a8802f297400b810514b6127c52e90bf1eed05e62e482ff0381055e1c781c2820b04140bc89c1217228cc2e1860f06aa29742da875f093e469c17182ff2372055c3978173092505e624c8a5c820b0d5452e801d07e605e44e09325020a222c0ae883103c61cbc90984f682f3297400e83f302f2204c4fb417982f2170c0c981c10fee0bfa24fc3550979126e010838089330b8c0984497853a0d242be449583d252a41bb4493a10a01ac705448f8042143a089c285004d025e0898096891b044c2ab43a182260e82049c1130125122608985528213044c084410b8226042a243c1132af5052e08987ce8037052c00d41438286006a0a3c147003505260a4801a866b0cd400d43238646006a046c08d0035021e043801a85ff0bfc00d40d981b2006a242c54d0035120e2a0801a8903151c00d4137826e006a09ec13d003504be097801a826b04d400d413f827e006a09cc139003504ee09d801a81fb03f400d40ff81fe006a080c101003503e607c801a819f033c00d40d581aa006a042c0850035022e045801a81f703ec00d41338266006a08dc605244903c6078811a88ff08042bc428180ee0a021e7c2df079d030e13980c2808f0c94023447d84e6193a1d2d11107490eee01883ba87af00c41eb441188221e0a086cb51021911ee1e48af28397012c0e54471875a1baa235c273166d11a6aa9855c88bf00c43c044558cae1322229c0310d25111e018874c888b00c4238444380621b92220c3c9170d10f60188612886300c4218437d80620df2217c66b2ac906a601881a8878f00c41e3442d806257f2212c03108490dbe018836e885700c435e441f806216c21f8c03109010f26018841e812f117c04b43a188be15521c9c45f08810e1e22f84468707117c22141e9893e07a21c0c49703d10dde24c81e886d314f40f44367890e07a21a6c48903d10d2621681e8866b152c0f443238a8a07a2046c08d03d10c8623f81e8861f11f40f4430d88f607a217dc42f03d10bb624181e885d712540f442d7891e07a215ec49303d10aee24281e8855f12340f44087810e07a2044c08903d1023e04781e8853b17040f4428588aa07a213fc45303d109f65a8834884f743c419a426383760d6212fc311097108fe0f486a90035030615780c0817b1d9c20084630dfa1bec018830f062a02f4900423b87060e141c48320843b1e4401886d6843307a42a7801a836706340d741b18f2600720d7c7b5003906868be81d082ff548c3fd417380621faa0a8d3c103a105362a481e8810714ec45181d080db00c40d9806c80d701ac92280510cee4ec42288fe280db02f43d2406ba6463f8c92280510cee4ec4829806d2522026c7e785c106020064018877f0f4a0a6403881fd161a01ac041814c81a31c443818ef480db4c8c0fe867700a24ec404d801900da03443d281b30d120b5a068c1fd00621204088406d803201449228fcf0cee4ec4036905324d21e6c06880310b8207f480983bb067a4d4a038c071028b051400d40d1a48a014433b93b120a607f47e7847b1ffe0544068806b0106009a068c0310532026c00c8140813700c414a805101a102463b285a8810708fc910406da48a42e4028867727620fc200cc045003201b433b9245276242e41f8406d8032011403691d10f3e00c4041406d803201b485c957f0122178c2f687a481230064036809b217209f404880b38c162b0a04dc1b503620d4a048c019008a01b485c844301221234044827d278602cc0e8811b0ece4d34921406d803200c400f806d090210f4abf960f0abe15fc0d885d48107024436e80910f9d01b600c8045006201b4048844523e61dfc1b7406d806201143e786dc803300649e1804d83a20d64aaf4019803201b40228031009a11148f9836f0f0a01142228635189a026c12e81a0809b01b4022848d08fe01342f1860f276218ec3a48083043604641a893a304ae4cc2026c045003201347f5874924d104661b495b6810705fc1a6404d80321dfc5a7401980da4f0c0228031087a55fcb0793b1091211fc08c804d04363fbc2e0855f251a00640e886a91f1203c4921401980624334049801905750136abf960f0b8204640b9847f0912))))) (q (q (q (ReplayFast.packedGroup 6 0x167c5f38dfd0e2238f2092c2df0066376c0a48dc924060afc80a8dfc824300cc0a48c6f18e20a9c636411dabaa005a019c149240600cc08e84f9028204846388c5904f20a3c63d812524b61c1463e412598b231c400d812518ed048601992030292047427c814102de372466b827902420a3c00d8dd524b61c146eb416fa4060524019811d09f219ac11b8df102de117c207416f8066480c0a4811d09f20504091925b1bfa336c1478dfb0d5a3f9480583671bea21443c88793256237fa091c123003504763718109821208cc11b8db482130524b158dc8806700cc112920302120474ab0816f1b6a37dc0c88fe505ae37d401e86630e46204442a8427059212ec0cdc29119b50646192832f06b206dc6c0416fa40600cc0849561046236fc38587111b8a40546e1411da27236e208bc0ab280104260a49203021255846e84109a40605246e48109202a1c2c6eb410982923724021c7111ba900ce019810917b2010a084d2031fca0baa021d20309f2010cad080330cd604240b78083023a558408b416fa40602640328238821300cc90184f909fe2acc16b82bd1be238547078cdd1c22196c93c408382de06440e14033a406568402184f90cd610bc0418033048608ec17682bd022e018c08e80b10dda086c0cd82ff00c217cc08493f90a1908ee021823b036a019404c4243837a086a11dc66b04734c1c9c6403397aa00cc5c84083a406558490195a10712010c27c8201022e018c058809905d60bb4041414985be37c416f8bd524061a0c8129435282a08ac0a484910f1d05265d78148844b480c1fa86bb0879088e0aa81b7067224ca109c155191d07ce19b80170b020e741b18df283633e2c0d840679be2384c11c82431b96019c0f99405038a385c09a82b91a8d07ce6de8e130486010c11c8dcb00ce2f6404980970b9207cc70982391b96505412141f38d16065ca0941a79576060e1d8801682570dcc1b2836b06e2597c5b8928d0bde2f5c082c3b50736005a07bc02106460dda060c381003207a205ec593029a18aa041c7670305017612b8104802f020c3e9808314ba005c43d888f22de21fc29a805d0b6e42dc34c90ab0b1a4bdc237815d0ad22cd452d40178106069c52e801714b2149437c84f5075d005e04181a7002e290c09589f7033e008406083d90ece02f42d485ef20dd02f604181a7002e290c52e890500ba0a743e98a5b017a362c51940c1804204ac4fb80f7034e0b8c0418a5d03e6030414e955114b5030604181a7002e030452141f38bd62f84287853b020104ae0d382e30106017452e85b703120f94a2140f7834e020c52e805d0a2e41f4445810f025627dc14180f706462962095c083034e005c52193ed0106069c00b8a43025629640c5c19f0802062cae8412b8106069c52e805d0a2e41f444588690b6e1be4a4384fb14ae163c19a812b03a1079e254848e82d300c406c845282cb180c9154161808a0e0a077c48503e503ae10c86f0810703ac04186f10f6a08642428481003a295c6218a5881d7296c3da801d0e6a017452d80eb02c2180c0f68a57031a1b3c2c9862b21aa290c7bc80ef1182174ca36416180ba296c4fb87b5003a180c39a81a7031216f4481905502c20f9417187ed13ce570c42188450bbe1d743ad8f9120c221fc39d87970eda1b3c36586990ad503be39a85590ebe3de4902910f117e01dc230842122d6112c1bb40eb8106086424281b314ad020e0d38169035e069c170805d0106296c2af86070b7e03bc521819f0ece1004075902281df45ec07740eb8b7e157c02e80c114b213cc8a68a5707960d24ac88a328107069c3c882e10c061cd404181a700ba16f452184bd2371020e02e81650b2607440a592a10d36163c1d990dd14b210842ee802101820e041368c1c80bb27040418a5d00ba088c52b87b5003a091c0d389c1010629740758a4308ca088c52b87b5003a1b3c11d805d05ea1c741fc88b681d727040418a5d08ca088c52b85c7044a1ed400e86cf0476017415b82db192e1bcc4fb8715034e03ac45588b507ca0f2c08787e917c228cc0f390e528ba163c03b80210f92084c52d42b78ece27040cb823b0106297448285c70bda03b4b2f844b00421f2455f82b714b50b6e4e0808314ba11941118a570b8e08943da801d0d9e08ec02e915913ee03ac172871d17c222d4a2e87e900420f9c0e842258106297411289f70f6a007494e81a6844b27040418a5d0446295c02e87b5003a08942ee8247a29a2962112c9c1010629742e387b5003a017464b8a43034e1d7c112422381062974111814d0a7e29644e08b6b00b9088e4e080830446297211dc9c10a660172041c9c10c3601740d380171486176c037877f14b63ddc44888b1047645643798082847701740d3861b002e290c2ed806f14b63ddc44b884b2bea27da0f0c8db0b52025c190408580420c8c289405d83c2017404281a7002e290c11d8389032e07440e395870b91078602e8085034e005c521823b0712078211dc08514ba28cc0d380171486074416d824714b608ec0e989f6847716d40d383e505f1074e3b381970e7a100418381d3070a08ec0f881011135091e0d38085002e160c52142138b86084a0f9c0d9003502160e8805d010a0864561860b003a1bc42e3846914664ff4521875f034e4a7452d89f72376227a042c69f0116) (q (ReplayFast.packedGroup 6 0xd640ac41cf9c020ca46c241599b4e0ca479140db82e60cd41e4803102b2036c0a5826682b353cc3f7405d839e0da40b987270c220f24018805d0b2a166414e82bb0eaa26ac10b84af02b213bc2f9835703460e9c936415982e6073c02e829d1356085c2ca879908e2136a02ec1730f32073c1b4803102b2085c0eb84cd00ba26a426d937d04ee1d9c39383a70eaa068c3d941d78792056415281cf02960cd20acc1cf02e618441e4815903ae13bc1a489aa83af05640eb81730cea073c3938611003e132c25584ad014a09fc4d5809126da15f412b877083af18441e485eb060213ba0acc1730f32073c01884cd00ba26a44d5405d81b6034c00f85ef02b24f741e9876700b9073e0b986110792073c2f981591f8a0eb410b80cd29e5073e3bf81cf099626a40b9867325b1073e0eb81730f6a145c30881cf0afa2dec3b889a900de080a0e7c1d702e61c9c30883c9039e06048108771244e1ce418f876709de085c2f584a9074e4aec3d941cf85fa05cc39387b5006236dc98789ab0d32101410b84af03e6073c3b3804683e72f1c1978bf683af05cc39387b50a2e18442ca879903ae1d542e181f302b253b4b27820389461cbc34c876d117e2324434908303ee07e6540907d139107de226907281bf1bcc06f41f382e61c9c0eb87550ae21e642ca872f0a2e18447e293dd03e6136cb2786992baa1db437988bf118e21a445880df8e36231406f41f382e63f1439381d70eaa15c430883c9006217cc1d684ef042e036ca7941d782e61ed43cc85990b2a1c9c01886330c6a19d410b84af039e05641d68fc4839f1844b2783570dfe0e9c231408f9b2e36b41978e868113023c04441c38bba14cc00041b181aa082a0c8c47b039d05ee01882751fea05ea0b7c4a92342116c2748045070d03de2c980f6829f18ac2f281010a1e16947114149a08e005a094c1d1024f052c01640898112009a092c62b000214e42c941158bca48c2084c6331719031e661870d197d030e13f81e8815f0e6436f409d89aa403203ac67d271901261108a4e80674e34340867d239d00be33783808003384403a881110aa203c41d802f03a2008c6df80011c4e198c01e804904d21a6c7178fe50852027471a83310e6a393c1ea8d89044600ca04ec0491bca40bca44812480eb00bc0118dbf0002389c02482690e460c941978d8907c63842017c1d1004636fc00080491bca31dc04e8233029237446a58e11058250b470e4001804601240178001040e138c14d4001804636fc017807509c6338c01a80491bca028c25a80010cd209a47ea814b1ba2031c15f87dd1c663f041ae94891c6901d6024802304d2139c151402f800219a4024802304d236fc9e18c77005e081c1518e31009640347ea814b024d00be00093c318ee02bc3348049004609a46df8de500860a5c67180a3022a352c0a49025005e3744405880f057e207441d8e33017a0e7471640018086008c6df8e2f00921a6400082a30cde01d405780c32afe31dc12081d0818701246f2802304d20a8c67180a31b7e38bc32b8035041e202c40e880f107602f401982031172042414e8567004636fc71786570f220fc43cf80c11c6a09fc39f871f014902f60fc83d50d561e4437340758002008c02482a31c5e1a643f784df00e9000671786990092008c00087ef09c201d605e87d2800301240118269052e38c471787011c6601d40258feb015e38b43788049004609a46df8de5073a07bc00040af804636fc198832f1c6a3e646c4400187aa20e441b8fc1103a000421b40758092008c1348dbf1bca19cc71a879306621ec470e839d07aa20e441b8fc1103a0d74000c0011649008e0248de5008601d4018802304de4a1c671926f013a138ca874075808601246f28293052a338c71880c3015e38bc33587e31c4e01d49c6867d024b1a0c71982bf1ba102be02181d1052a38c41498ce3009237940578e270d3a01d2057c0af1c21030e7088c7700860a54718829319c601246f280af1c4e13ac03a81d100fa04a41cc80c2815f010c0248de5052a38c4357829319c6014433b8fe32aca0cdc6c487c11c0902767178c77013a389a024c049015e1074092828b008504960578dbf0092049463b8ce3022a352c0e88149846609046e890251c5d049e1268dd0822b03a408a8142824b02bc02482a51c62338c6df8035083a052c0998d4b024e20443f081252a65049e0578dbf0cba01246718035083a083c3128325064e36247028e110082084a057c0af050e010a057c0af0093010c093828927ca012420d41279a96010c97682892546106c7198fcd05963742057c031015e3fd47184125896a23ac00c81238d9e0072090c3c90fa5042637887d2808700b40e840339bca0e7c702402d8292048403b8109005a00cc11b8dd1024e006c9208042806700b4901812102122aa403b8033024604949208c2f029e005a016d20302420424554803308220dec0928017005a19340a7cdfb068a0cdc6ff84b9036100b61bd8125002e04849018109155210bc6c0802d0292372402c81f70066376c20892410922336c051816f1bde12e4194814f05fa08441a28dff211a0cb40eb882f1bea10543e5416fa40604840848aa9085e36045ea833719320bf41998dfe824b00cc6ed8aa9024204241cc81f3267d04860198125040e048490192b92ac2) (ReplayFast.packedGroup 6 0x1e2c00b409980061b6c048866f0cd20a94103804b01565004240813b062e464445e4091a01a012c0e440838d3a29dc82486f913fa149c62089c680d7205c8a6856c80d31cdc6d483cb02c5000e0018fe280bb0ffc00b40519622005a001c00300d61f4c0e892450c0e0bbc22892912abd006e07587d28007014433b8003008e006c03486388037000c00d829e805700745338537094d006e7f2867700a20e1c00180470c12017400d801700561d2c0e8801d0af6020a015c67700a20e1c001805d0036005cada833d03a21a7401582f3090e01f46578ca7073e0a1c64d402b8122000c33b8051070e074434e80470c12017400d801701b212140c8801d00560a547bd8f390af614844e4402b890a0744038809900560fbc290810a8123000c02881d100ba032c048869d05e6052c8c74091890a0bba041c3c1082d000e09480d90036010c14a8287000602440e880170d36020c1d581231bce384c1cf83371c0d024602881fd01b6095c2568091017204dc011409180a219dc2fa925501220cd206dc0170806020a001c043050e04a406c805103fa000c17b81d501f24b3a001c043052a04a406c805103fa0224001813f0266495437740038252010c00d80d9052a036c091828703a2005c3e9800322e210940f581371175000e1a2833f0d363b540018ed282470c0494940db8b4e036c09b925528bd036e0fe80510f5e0832044c0150409020e0d383371e49017602e82930085017604180db025a07441a6812300ba00b414a88bb0f4a1f4a02ec0db025a0bfc04181d105e60d34091801b002e49ec19f805d095a1104276937f052a02240b6415988e6161423c412d8cee01441c390b90fa6048e06d867700a207cc045829f070e025c034819521e5042e1e0856c820f3c4c3c98f1681b7036c0e8808b0cee01440f9829f070e01f40348c7281b7034c1a29557037d034e0b987d2811314ec29140838c2218243e9405d8cee01440f980830cee01440f981fd004e065402e8089070e01a4879405d838255940e3401b8086052c00d805c8197018c04c405d8f16014433b805d09aa0cd42428091870e2d3c3e94069aa6a5594847405d81b201740a1402388ee1f4a00dc1d1003604dc016401b80ba03640119255052a006a011c05d01b21e2c03483011fda0edc1dc8337067e38540d480230e0600743d887d480d30a1c00d405d83a20174099802c80bb0c043c580d90196034c7f687e300a219dc0fe805d00d2595c12881c5004e1ec456340698b364b3c348405d86023fb4028867703fa021c0328069070e18343a28b4f06fe017404840d381b2495414a8146819704fc021402b810e1a7479c40038056337413886af18e604f414981d101963c84737839f0466090432e832700063a9c79c83552869032e06587030f62385a065c24b01a5026e1fe80168057026c63980db0d92092c05d82a3014609cc01580cb0d92092c05d82a3067e11ac1cc8c308197208c3f080cb096a12fc707806b0245036e04d80a304e631cc0158e01073e11ac41188210fc220ec06584b5097e1b3c1ea81cf1f32383a069c3b1002e0e7c1ce8f1e8137026c3c98e188137386413980a30d5e191c364824b01760a8c1338c7300561964707801d0d5e026c25a821d1f924aaa068c80f10760f741ea40cd8fba1f6c7e0881d0c5a083a05fc4850fa50296337843080bb1f4c023c5930b7e0e1a00fc047079200c400f805b05ca017406681c525de05cc05f80a50fde0a9412c8fa301a6079c3da8341025a041c98d8316817f0f24023805d019a0714342805b05ca4bbc308930f0692125c2b98380814b0f24023805d019a071402d82e50c2200c40b9867501a214ec3d88efb014a1c9c4138ee523420e6c05f8016814b007c1e4804700ba03340b9805b05ca4bbc30880a501b61d52068c04700b6017417280cd25de18441e4801f01a2162c06dc349242103461e4804700ba03340e282fd0c2200c46db89ab0dfe46843da87b1051a0e541d883bd002d03360a5805a80bb016c0238611079200c40a58fe50c9a033406988d70a16199c5d8902f29121e9c24b86810cfe098c02e40cd808e0f242298fe3054901767a280d12a9a3bba02dc04702d20f2423b81150ce61cbc21084ab0c2200c406c91a10f6a016c03b80cd05aa07447f180950d36571410b805d118e4c3c7d6834908ea16e422684790a6a2a02066c2a524f656847cf405b808e00c406c801b003e011c0b483c908ee045433984ab022212b42f582d503a23f8c04a821700ba4c3c1a4857108763f94181816b00b60d6202ec1d10e5e5714465884b0ba21544aef85f0808f03340b980472672555c02e81d7029903360e880db006205cc39782fd008e0a3434d8611079253cc06684a90be61d04006800b2672555c143805d0a2e042c19a8fe503ee05641c78141032e477ca8f40478792011c0fc814b054907e606d80310512010a023c1f902e6036c02e8611079200c419a80d90fb213bc2e885f105fa0ff402341f980ba360c17e41f78d3216e430883c90eda22fc46388c910d23eb484181f9089a11bc21084ef094607da085c10b028107ce2e485c3070d036e0b980db0fde017428b8611079200c4ac48fe30c9613bc32084a91612005c0e8869d05fa0b543978af5118e22c438d86f9077a15b20ebc1d10d3a0bf431483c51fca))) (q (ReplayFast.packedGroup 6 0x35a41db86b1002e01d41e0831907d60dec3608efa8213054c08580a50fa6051c304807102a602c4378816f28050296077815300e204240a9810b003a01c40a283c706fa0f3418c8115014a0b0c83c83ed06c1045613381150d4a136408b4109821213ac1528115242a19dc30683868213029414d84ff0d320e32052c6bb26fe10f4052810881df054c08587b101dd042e01883c901f103be3d580710d32054c3e98609022a03bc25491cf09d2167422b866f02164e3414d838d00050456133845d01f103be00e807102a603bc0bd8521079a15b2077c7d30c12054c08a829b000613a425680ee822b116c3e986090f56054c08a850501df03bca018146822b01c40a984cf0216157c1c38045289a0512085c3a924a1032e166801680e3010c038815300520484099829f03ce0454085809502fe1a144f59407011a04cc0e887b1041a00045e8863102da335c6e98db11a823734062870d0d2a032c6e78dd5283a0abc1ed81191c1505b634d8d4d058e387a0b3c36307210456090829f011a059c16b82fb06420abc3e9847700b6201c1e481150bd612b42558111062a0c0c346416782a6059a090c29f024100a6001802882c70a14115412180e2058c0a9816705f604843e9809502a6000c151925503a20b5423b805b022a02a425684ab254a1cbc23f80cb1f6657120b4c253002d059e22987d282c70a7c03881d102a6008c08582d30006050c9f8808e8217068c413867d07ee548c08584ea804712a40114071896e00c400e815305b201c40b18167033a0f340768d1f1e2a09bc3c4937f1d95059e0a981630856548c22386b503ce0a6c07d934882c7054c2758079ac360a92038c031003a058c275925504ce1a9403c82d700e2136415a83cd022d058e16c8031003a199420f845f033a0f3407687f50f39056601883cd0039054e06c814d896e010a08bc609022d04ee2e482ff06ed04b64378fe50d0204ae2c9837682472ab40264117872a14d40ce81b881f303e4275410b80060a8a084c275034a119c9d5410388b203fc28740f980060a92054c03108ee0f2400185d10545027605494008107046419d8390803f007c04182190296027205bc3e1016e2922076c6f90ad9027600f80830432053415d8003013a03b433781c900961124a0080a90c0e3f72076c7b50105034e00e869b00564a744fa882d1401032e1f283e113e902de1ec906f033e17bc99840ada0ce005a041c08303a1026610384490535020e041801f06ce0d3400180ad013102d616e8c81063a395a056c0830296000c00f834d06ce302c041830d05760bcc0368c1717da09045bf409982962212041c083003e0d341b3800303a2023e9d482810b45020e0e8801f06ce0d340018167003e020c2af830d057601b2041c083011e007c19a834d0576000c026804f26122ab431992630451023e00f8335061a0aec0958227021208a2041c01f066a000c33980831fd6072c005800d29be50143cf822b044e0a8c31e844e8107007c19a8f9906ce0d3415d80030fa607443a583c505fa0d6434d8da7065e39c2036d28d2aa901366ca835305f9007e04c80ad0106013400f900d070618d412e87d30f0a0dba00fc04d0106007a026c6990106145c210804d01a61cbc92e888f279e074434c85b90a2e57144638fad0ec611bc241844d15010136022800b0d3201b40418517000602dc0e88fe5009a023c3e982fd0efe2d3c05a404d9fca012c15282d50d3216e4210872f0ce6032c92e8393111e013400e935d19d501362b880450e960f1402640b781064704022804b013201b4001866f05161aec1c980910282157c307850309fa1e7c307908d0b32118a04cc5b9015a145c00184210132012c151829b0d920b5434c871d116a22bc430887f22b5026604c8207054604f426b9400816b0e4c319822b275102b60418003001a026405680cf054602dc05a87d3003e1dfc4d48382815b0034041848d003f1f4c00f817280db01b404187d901a501b6056806d009e026404180030706157c24680cf0546141c3bf87d2815b013c2698575070501b63ec804f013201b47c580830fa501b6001804f0132020c036848d09ae0a8c100825d1f0e18d436183870abe0e848808153154a009c0819360813b000c36d807c80db013c04c800300da135c09e900d2812081a036c04f01321f6404180030546080412e86350c7a191403687d2813319bc04e401f8ce6078c806874b003d020e3da807a80fb0a94103804b022d01ee00e8421013201ec26a84d7090a14fc00182a300fa1e543c982d50a2e108434c93c910f221ac457871b0de6020c1e0801704a2094caea8b6b149629fcb2489ff087211fa03ec69905aa145c38e88b510c2056403e81d0810724742b6407b81320b5400e85170006108403d804b008a013c0568481026e074434e80830d9e181438e88ad10ae41842608991094a1cbc2b695b507960e4c15486510cde036a065c69927924f1a03dc0990296000c806866f00f6007406583cb0ce619448de8099026e074434e80db01d71e4c71d40db9a6a3a0ca0e8d748197007440b86cf015a12042b681d10df20792056c14b013101ee8068673070616fc303908d02ba157c04c801d0a2e108405d813d280202b406588170d9e130c432916f213e01ec20b90f901d901ee2dd807b0355032e00e83c10173) (q (ReplayFast.packedGroup 6 0x3cc05081d50cae4a54158941d0d3e08d4198832704ca501c19082af05fe30247558ebd01063a8a132c2b3196a1f0c65841d580f20a1c3868dc281e701e401e8289050e031c386868f01e6356409993f104ca0742079c079007a0a2414380c70e1a03cc197833103aa04cc9f882b303a1075669e81d51af503ce32b8079007a0a2414380c70e1a50bc00293951a9e1c34347813327e20aac0e840c78e0e1c3428b868f1eae34ec07980b70cae09a4a0e942f1af200140999395018d09a619783311b5e07547b44079896e01e20d3c46d05a50316247823080f300f4389870d0a2e1c2478384b100f100f6389870d0a2e00f40d382690e1213646b580c509623472134c4b7034f00f434784210a2e119c16986550e0e1c3401b81a705120a1c69d8cf904c7501c680823503a1069e05b803d0e1a1c4c32a8467006e34741468e650a2e1c24347842105a6034604381d1280a190a01ec4670caa1c4c383821705160a4401b8d1f042e0a44389937f05161954233803719de00f40d387910f621e7c68a8d2106621c8c068880c806f02dc25d803724e9069e34784210a2e119c0fb95230042069a130c021024d006600c866f03a5097e12f832f06621e7c6d1425f8f3e2f6a12ec66f0d7207640c242598136004212bc3cb05f909561ec93f5112222c4447887f0b6a1c6c3b986f30eb2118a109c29d0b16596a092d0b9077a0bf204ec09d0e1e06bc107409d803a02743da820e813b08f400e8125016e072c03781cf0426223c43f809d014a098417e409d816e01bc10988971096122a007c00f013901ae007806a80fb003c03e4091801e0242129c00f167d0946007900c849b003c8e0424b801e500205ec00f0179091e007838282c3003c0b04245801e0e4a060c00f0181090e00784948033003c00c423d801e292211dc00f295108e60078434846f003c2b240f1801e03c2118c00f04a908ae0078992844b003c3294223801e12ca10ec00f13f9085e007842c8427003c205420f801e29ea106c00f1535082e0078faa840b003c7df4203801e2442073c00f01cd0486007812083fb003ca7c41f9801e2a720fbc00f2a5107ce00794da83db003ca8541eb801e540a0f3c00f06f10796007951883c7003ca8441dd801e4dda0ecc00f27b5075e007930883ab003c7cc41d3801e1b9a0e7c00f14f1072e00789c6838f003c53b418b801e205a092c1af001e0494524800f0912062cad889fc824b000405bc00f039614cc0e38a790a2e14ec29c85cd102e29ec01082f50b2604942f4860b003a1cd494e85af078227f405f80b7237229220e5c00f0a66145c29d881714f60bf4092860b03930f2c00e41c7801e145c29d85330de229ea0e2c00f25a50466019811882ff0e240bf41b98b6a01dc17f94c30a560744447869f22de42bc9b44199833206e40f581bf8be6040a0dcc19906e906ae00793cc83533cac1cd8f4a815f02bc0a241a7824e1f4a066c0a30199049e2c98380801f0744093800e834b0a1424e40238732008a00bd501002d068e12f8016833b0e641e341978732074a0c8c399083105de1cc817683130e642804181873209620bfc413002d05ee2ad801682e7166c00b416f84fa005a086c10d002d004e009801682db2b1c00b415386be005a090d113002d04662f88016822f0e641f941158aee005a085c39927f10426a96801681f72d4400b40f9a3aa005a077cea9002d0186030801681cb425c00b40dfa8ee005a06ed26d002d036611e8016817f4a9400b40a9a0ee005a052d125002d025687880168117037400b407583b2005a038c39904b9019e1db801680b70ed400b4045874e005a019c30b002d00a618880168047005c00e83fb0a460f0407285ff0632476c2b6400f8046003c2428483066a145c014803100b6201c1e4861101b2007c277844509561cbc18a87650d32011416a81d10066571445f88c7119621a4458884b01be577c2314045854a0d1403381d0806715b41e78394805302fc0074023801e3f9419a400f80e23f9403a8095001e01d416a8071004614d42908a81011607b44e489ff0b760f940c481d100fe558a011c02300ea01c40a983c9003a12d425b81d100520a2c34e8e7d1db634bc01a826b01460f2c1e080cc8047003c03a807102a612d42758023096e074434e80330f22016c05483250732011469780c9107a0f52022c5350a421ed4540403380e201d4007802302a602540e8869d096e00a416a84b5003a00cc29a85211502022c0f689c913fe16ec03f83e50312558a019cf591a5e39f436680c9079600d43dc40239fca01c2007c00f00e2054c01184eb0cd200ca011c00f00e21994019400f801e008a008d079002d003e03a860902a612a42748f7b0cde01140f6808b0206050c177862b15da4f9407d86fd0f52011c3d8844329da0044007832b03ba0c4c0e8940506b205aa022c045008e18aa034c18100d101d603a81ed02a6042c3e9407582a601c407780a50212051403a8115002d01d612280f908b61284088878b24da045c13d80750dc20a3c1db4075853601d418b85cb23224c6c1b291c4822f091407c845b09420444936800300ea4fc418b4115848a03e422d84a102160e6436f80031ad21ac4001801d07820c641bd807507d62022084c153048a029407c845b094203bc085801d00e2042414d80030dc2) (ReplayFast.packedGroup 6 0xa601e802903a20bc468d80371e0900f60e882f11a3612ec7824015916a420c00a403987960cc40c58cf71cfa12ec73c4035a53a2802017c52d005314d410794630e6a073a00dc52d0a5e0efc13083948033518c3e940159fe2188ca318394800f0c8c0c2400583a2001c10b801d001e0054094818b05e207e4002829505161a6c7438d3900320322002c2171a423c5c1e083cb019200143ed87df046e3b3440e883b0c6a028c05e40198fba3f0401a83c1079610dc0668ee0802b07e41bd800f003a085c00a801905fa086cae2869b11823c5c830828b0046096200cc32506b1005600a82170d92003c09495c50d36231c78b88b1052a1c74167852d05fd00560fb800f00721f4c00a85c70d36313c9648228802b085c1ac821b0d360dac1b28f171e9a3cb4145839b0021001e3e9800702520062003c015115a07dc00780070a5a00a401e801a805302ec364852d10ce085c00f946314ce04a4240831b14fd006e00786991eb9001e00d8593042e0a440f181f7001e001ca9181d9004217740174007855a0d6c1b586d5045e01cc00381a48037005446088e4802b078c11181e5042e0a4405d906110ae1b2400e800f0252008c06a80cf0032181408d80150f2e145c29684210eee006c16981fd049e0ab4a16835a8037021c17f802701b205cc033802902cd00660f181f7001e006434c801b007b19949c6401b83160b8c78b4019801e085c06a8019003a062c1e581e503c6006c33282e3087e39a46bb8f088037062c0f282170522078c00781d905c60d6c1568e691e1250b422a92708033062c0f18217003e06ac12e866f038e076417186f91e39005630284c6801f003c094919b1fca006a007c7d30032003c0e8872f025200f401f80150ea60bf400e869b0eda231c45886f10a2e12041bd871b079603b200ac72f003a1a6c3b688c120c20d1c1a2833b110a00543e983e9004603ec05c80950306018492c81c101de08fc31587b3032a1344013807b027a014a01fc03d00321cbc00e81d10d361db446090610252003c01f88850fa61eac3d8802301360e3c25b8347296e012ca8b81e704b61204313813d01ce0a8a025d5910083007c378403f868a555c7f185970ea500f601e8019001e0dac1c78347045a0fa4a5b806c807b006401e838906ca0e943a9403d8032074434d838f045a0cec00a83e900d90066397801d03a21a6c3b688c120c20d6410d833b0fa6006401e836b0046047400881190c5246fc8c8403d803a146c011809a8033003c0e8801d04360d641a2876706761cbc34d876d119240e446388b11182418400c888505aa008c04d811d070a1bcc0c385a50e36324428b81cb22da07a2011c77d0782062c36795488033074434d821b06b20cec3b3837106d61b6400ac5ed0bde30940828c3a801f006400781d10252008c00a87670435008e3b3838e803306f41ac821b067601dc397801d03a21a6c3b688c71192206c81c87d30b7e164c0f3862921ae008a007c00f0032086c1ac833b00ee1cbc00e81d10d361db446088c71192418440d903900461b3c3028797007a1df4336809b03e500f66258f2b11b60e8c065808d106604fc4d740238d36062c0e582f10b7a092410f8209035a087200cc1b7036a074400a8753040a1f4a00ac72f24f60bfc34f876d118e206c0da80770712005411c82d5027e04cc12487d30de2388c06982210455005609c802c801f052c00c803f24f6003c0f5803c801f088c00a81b5036e006401f927b0676010446d81e10b52025c007802104fe056c053802707be02ac103866d03ce022cac880228083157c0f3803d840e02ac1254015803200fc04980150495006693d814b047100262ee8184800f007c0f4400586f6085c145800526fe36d2002c2170516066c10b829126fe1aec145803d0d1e00d4003800901ae329400c866f1752090400281d3101e20443c8883b0fae0204057825107aa013c12f4009800e4dfc10b828b0032027c00440198cae1a3c94a82b1285e22149f7832f064e0cc46348c9d195a05541b290168013001c05081d126fe1aec10b828b0d1e090434f888518ce0c8ca0c8f4f00e202b2003c21705224dfc14580410cae4dfc10b828b000e0284a0e82b1064a1a7c17f83590785001e01e821705161aec00c804b0cae351401a821705224dfc1458201026a02c4788833106ba50bc4058005000e20a400440418f3e08e2004c06300123674020802702aa3b9439081910609012e78181351ac900f6389803d0096085c14586bb00aa00646fa40558096085c148937f0d760a2c38987070a2e1a3c06b866f03a602dc0a280551a3e399c6559295000a4e5202ad37f042e0a2c10083170b961a1c92787ad0f3e0d941dd404b816e1c4c3868059010632a401e8f0700f2000c152804b0156399428b87090d1e08049ca83170b96015402b91c5004e35ac0c086210f620d9403a805a81071c4c01e870d00b23c1c28b80830a6a058429686f1041d020e03c80590e2600f43868f070006145c38480b701a2399202cc0b7007a01e41448287018e1c3402c8d2d1cf6195c0418133280e35c475880a1046a0ac2041c70d0a2e1a3c0d38cb880b301e401e8289050e031c386808319f203cc631939500aa0164a028d0081e701e414382890e1a020c67c803d04c6031a041c079007a0a2414380c70e1a)))) (q (q (ReplayFast.packedGroup 6 0x80c00c81cb03260034017802b01fa00542e190b902e2055a00ac0130056040400a8231005e08f410781cf006e4b12015c013005e08f400c81cb002a083ca2585f3006a073c0158037911e21fc2d581a0806b004c00c81cb0326037c0078125003900be00980190052072a015c20f039e0834962861d0a2e0312014c197015900660098015041e0b8c098823d033e100400b802507ba02b200bc517003208c40809345091d004e009820f002b003c0d740138026087430d80f1133241f2009c013043a072c11e8015039e26647bb4015801e01bc00e401381ea0872007c18b0782062c0e88013043a1e4400280ad002e08f4007941907c201747524013a53a062a006c00d03260222008c623210e223a005c04f048d0016002801d0022062c367811705fa002c00981d105aa1a3c2d0811d0e6e571437989d9118d004600281c905f9003e110823c800b00a400e83c1005204a4009800b233e3f9410c85932afa0054002801d001e02e4008802b005e084419b811f050e2c34096806502e500be7f29567025200bc19c8051006a086c9d0811d019619f437f808d01ed00d60ae817f253a27d498b8a00805f08641a8817b05fe44b409d402baace55f4334800304a604447f081d70546037402283508023004c8cf8015001e518caee80030022086a014c00b0026074400a8005003a003c0c586cf233e3f94015829d0abe518cada95dd0fc6000c187821b251a0db40088f890d8e0fac18c40138fa6005400780130082518a009c029002a002c347801d001e082c00986cd0d9e073c39a90dd08420f0401782e31cd20f2c7f29270802700a409480150016001400e83cb07820bf40d8823b005e007400283c101720f2c17e800f040e0a940558015025206c4111800b0d1e004c37987b10cfa3e8c0b682e30902009c78d871702061cd445b811907f22932009c005002a0074094800b07960bf40d8823b001e004c32882e31e363c1c78c8e650e6210540fa815f0e45004e00e80050782047405c83cb05fa003c0728015040e05a415280ab0252002c0d8823b0446004c23f81110d621a04022835105c656ec78d8f071dd206ec39a841503f6272c52681cd140100be094800b0cd64ae47f286a304321a0409d80368053001400e800f03161b3c01482fd0e6e0dec78d4029805200ae1928005003a062c3678605002a002c347800f14ce3fc401585af0eda23047c890610ade008c3cb83d10ef220e47e0882b0e46539c74583371e5d00a602580158016001400e800f02b21b440e882e9096e0fd478d842f0fa656d47f8400b802a00140148215000a0074007800b08ca0dec083400b83a21a6c0028015003e00bc01a802903a21f4c0078e831eca312c330833105fa00e465e82331d6e002c1b2836b03520042005c2272aaa08a40058633008d00e6099813901b5004600f800f00660d4405c811d0136013c0a980fb02da0464008816f0b12146201ac0350e1a003c075801c806b001400e800f006a11943c98f5c806b074434d8f58805f00a40a5807c8053586c00140198a5a14d41074015801e005400c801d002a062c3678005001e159c7f88e3e803700842ee81268033006453340158036003c00280150cf200741e6812903a20bc439a869b0fa657147aa8e871eca231c32d83cb07821b3c45882fd040649c40728995038e12040ed8f5d0e063d9a00dc00f002a007400d801907960bf41a8801d078205ec0a480348037003c00e83cb07820bf419c801900a200d200ac01d002a006c1a18256803704a4002801d001e074417883cd0e6a1a6c7b282e707821b3c14382d108fa3b8200ac005001e00741e681d10d360bc408382870fa6518c1e081090069001601481290036145c00a867103b2085c001829526fe07e400286c9003a003c39b82fd066e074434d82f11e0a3b24773871d0fa60e7c45794630432047443f898f045500a6002801d1fe2005410b8003001e006200dc015042e0a540fc81d100060a64002801d001e1f4c39a87330d36518c533805f00523c2a00ac217002a1bcc00d837b0cde074c35d801f08ca07e4002801d001e00bc04c80911cc63c2c12e8331077e08c417e83c12bba00de08e821a805f006c33781d30d76085c00a801f08ca07e400281f703c63704198814b03a21bcc330802f1a160b1409988a718c208cc67f402fa83a50bc05180e10266229c05a401b83a21f4c002801d0e6e00140fc800f28c6007400d85170e6a073c296851d024e008453f401b800a07e42328129001e518c29b82f10d92007438e88af10fe006c10c8481005e1cd417e89cb078205fc4c78a4c805f1c7445a8861005e311c53f402f8b5a51cc21181c6803704a423281f9000a085c00e800f1e160a2c0f18038802b001400e8737002a19bc0ec804303c6085c14581f9000a0074399801b016e074434d8edf1d0a00dc69b401b842e19bc0ec801f1eb63a0476e8d330d36028c09482b0802b04a402182d503f20014364801d001e00bc0c586050036145c00a401b8316181416a801b002b005438c4039807239f422a803c8037006c0c5402f8086085c14581f9000a0074007803f00020f0401782d3010e023408682d305fe026c10d403f8086085c0e8828b03f200140fb801d027e00fc047822906d60f04008403f8e6e0bf201ecedb1a5e39f401bc0a3285d) (q (ReplayFast.packedGroup 6 0x11c45b884b009a0742023c5b90d320dec00c871b0de601440238a4f22ae3ec402b4047823a012c0e84025912e00764258046801f06e40074009804a0022001c003003901768b2800880b71dd400740598012363c0074057a922002202acba5001d014e00787d1001101465858008809f3d44004404da22a0022025d59f0011011e3f68008808b48f40074041a4c2003a01fcf93001d00f6a43800e8077415c0074039a3ba003a018c4bf001d00ae2fe800e804314b4007401b87ba002200cc3e5001100561de800880231024004400582520012005c60f0b8647f40074005801e00e40058005091e179411f814700320052002c005001704040038000800b003c0038011001e002c0a18005140624840cc80390119002e0018009001e05640e882d5003a04e406a800b016600542fe80212942006c37985112895008616a8021010a172437980408037003c00288ed0bfa1a7ca5094c30de6223c2898ad122de112c8d587751401005600280151405002e00181d1003a001400c8015140626dc305823f1fca002a00ac00902b203540678015200a248401381bf0ddd002e007852d0d3e01fc65d4005801e00e40024007800606ba002c003000a164c48d801c800303c400040058002077c078400382520024001800505c607bc00384811bed001e00780090f221b3c00182e31bf607dca918dfd0df2002a002c00f0f2200140fb81ef0a5a147428b800b04ba001a005c00900624a744ff4007a062006a002c009001e1b3c1718dfb0007002400781ef079a000c002828907820f2c0058593025204f406780d5025e04e4003823f05fa00ac1bb851d03462454089400b801e14b40948007800a04f400040058006001c0e8800f001207bc7f2852d05c61b3c3c8869f0e3a0f04457887f000a0f2cae2898f05fa1cbc79a811528c608aa003c009001e07bc094800300621e4410c800503a21a6c20681f91e72006c94e851d13fd000e3c88129000a00240f783cd003e1bc40018007048a002c339804c800f00240f783cd003e1bc40018593000e00ec0a1808d05fe0714091403b800603540f682530076048a003c009000e0f340f781d10b26007c3788003006204cca26823b048605ac0618162800f00240f7823f0bca164c1e6801f0056001c010813303d219a47f0403b85fe26d401a403781fe53a2018c00f0d9e1e4401880051c2900c60048791000a0f34018947505163c94084403180120f0402e40239aa2003a00cc00f002314bc0004009801e00241ca8023063200442b680ed071500460078023063200241ca852f0bfa0064008811d1132105c0f780310c461eec00e82fd111a223c000806f07123e448b7832315b2299a008c00f0dfa1bec011831900120e5429785fd003207bc31185b5003a223444780011f2245bc008806f14ce00c417e80a50712479456c83228063003c00481ef003a00640378a67072a14bc2fe86230542223a008c00f001207bc00e8031072a14bc01183190002007c2fe8623111e427c445810f00320e5c20b929b013600dc17e921b2276299c0ae860f0022084a01bc31507ae45c40544023801e00241ca8019080257440cf81f1007a1bcc074932b008a15b2004c00f00121bcc3da801d004615b4a4d803e8047006401187b5000a007401b85930bba0084378862b0bc617a4a2e80bf05fa1d4c0344037801e006401187b5003a1b3c056831900121bcc296818d2566299c45a855f0b7e1bc43f480f9090245cc20b4023835e003c01b8a670b5e18042ac80090f221b3c3be8ff1031a008c0b2859311a21084023856d0df61774010802b093604ac085803b03ba07f41334047801e006475c902d047e43540bb4037801e002437986070f6a007401b856d00d6526c11f4009801e00643da95d1023a007418c80090ada1294023860700d6310c11f4047801e007430286cf14ce14dc2ac92808013006408e87b5003a00dc00787b5003a181436780192ba20c6408e8a670a6e15640d992810946002201bc00f0d9e067437885170bba120400f869905ca518c38e872f115a41840114019801e0d8401b875f0032011c2dc86990366299c2af85bf0c0e1ed400e8121033a012c315801f2075012e8c28022808f00dc0d7800f006e164c00c8791000a011c2ee814f0a660b940a58eee808f00dc01fc00f077e1e4400286cf00d6086401f8f3a808b003c297850300010106007852f0bfa07bc311801d1122030445892c0807b003c1ca852f0bfa41aa01cc52d000100661b08319031e186401b875f0f6a007401e83bf0ada00e403580188073003c0c6803914cd00fe0fb800f0ada0efc07695231886086479e403d806e00f401f84810de100fe0078037007a181c18c87b5003a181436783610ebe063c29980410b721a649ab8417007e1dac45f88c1118e043c830811b11621e5c38e85df2a7d01060e1800e807f1cbc39b90f905f900f600780370f6a0074302836114ce14dc0c681c30ebe00f403b82ff240a105a01ec0f701c610840be4039801e129430286cf0b721a64226885b0842518c397876b117e230443e90610bae1e5a01bc00f072a17f40a88360806b07a400f849c805f1a7c30f402b8bba18ac2f2848e802b040400a85f309021ff40a740198432000200ac481020240cc0a74013849a0002007c18b001e0274009800f003a) (ReplayFast.packedGroup 4 0x1c4e680550056003400e89c9001e188c445886927da00f2007c00b000e273402a89bf06f600ac311889710960172006c00b000e273443d88911162223c43f85b3003226dc34c9157137e101c379805880170064003800300160524501800d10f616cc447887f0d32455c4fa806f140200e401f843302ba1cbc17e838900660d3a006c00b0292280c11281290b920bfc0a68129003a27fc01586231116224443488b106f61be438d80450d1e112c01a400b801a002c007801100a62a02008c0030252003c080944b0086074434f82d5004216e40148a4f0ebe532400a86c905fa45c485c872f00822a12007c19302520044080928b289640142f98013029a00ac094800f02820354015812903a23f9416f94a103fe1bcc01b80268027000c43d888f10fe00ac16a81d1287a1b248b8872f2155004601080128017000c0068a0310f6223c008800b1401004643d888f22de00ac0e8869f00b6163462d400d800604a400e8231004642e40068a0314024b1444b884b06f6006c008400d8252007411882ff0b92064c9fe915102f207440ba869b1c4a0094006892111fe00acb28400d801a009a012c2ff050a03f4a584023802a0bf200ec3230009006600c800703be008c5668a81007a00744384023804a008a00cc007000a145c09483230032))) (q (ReplayFast.packedGroup 2 0x3c10d8010800b145c00282308023557c0e8400f800600340e8869b05aa16f43bf8401033e456400b86f30e3622ac45a88af10d2420c430887f06121dcc2c6802f007600745404001829a00340e8869b05aa0004078801f027a04fc09b8e2919ca31e46a6803100fe1cac00e8acc801b002c00c8129136e) (q (ReplayFast.packedGroup 1 0x1dfc16a80011fca007476b800b001e047402781890012280a005c00b0002074416a821b286a372c006869b000a012412a80088003003400585bd0002) (ReplayFast.packedGroup 0 0x3812903a200b4001800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37255 : (runProg 6 (evenMask 217) (s37255,get4 s37255 0) p37255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h23 h28 h30 h56 h60 h64 h78 h80 h84 h87 h120 h124 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37255 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5067 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 Z1617 127),Z6370,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 Z2334 45),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z164,Z3719,Z164,Z164⟩,⟨(R u30 Z1113 30),(R (R Z5173 u14 14) u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1869,Z6780,Z1869,Z1869⟩,⟨(R u113 Z2604 113),Z7476,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z335,(R (R Z4144 u14 14) u78 78),Z335,Z335⟩,⟨Z1254,Z5609,Z1254,Z1254⟩,⟨Z2029,Z6955,Z2029,Z2029⟩,⟨(R u56 Z2841 56),Z7665,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4779,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1410,(R Z5990 u28 28),Z1410,Z1410⟩,⟨Z2205,(R (R Z7176 u16 16) u80 80),Z2205,Z2205⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3522,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z941 23),(R (R Z5091 u14 14) u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1731,Z6501,Z1731,Z1731⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7373 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3801,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1145 u94 94),Z5247,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1889,Z6821,Z1889,Z1889⟩,⟨(R (R Z2675 u120 120) u124 124),Z7514,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z365,(R (R Z4170 u14 14) u78 78),Z365,Z365⟩,⟨Z1305,Z5670,Z1305,Z1305⟩,⟨(R u56 Z2055 56),Z6980,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u49 Z2902 49),(R Z7691 u28 28),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z558 107),Z4857,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1472 30),Z6090,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u107 Z2234 107),Z7234,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,(R (R Z5125 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1778,Z6638,Z1778,Z1778⟩,⟨(R u113 Z2513 113),(R (R Z7395 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z263,Z3859,Z263,Z263⟩,⟨(R u23 Z1162 23),(R Z5343 u84 84),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1964,Z6876,Z1964,Z1964⟩,⟨(R u113 Z2720 113),(R Z7568 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4296 u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1343,Z5741,Z1343,Z1343⟩,⟨Z2079,(R (R Z7054 u16 16) u80 80),Z2079,Z2079⟩,⟨Z2978,(R Z7759 u28 28),Z2978,Z2978⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4910 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u30 Z1523 30),Z6186,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u107 Z2270 107),(R (R Z7302 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3658,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1096,(R (R Z5148 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1841,Z6726,Z1841,Z1841⟩,⟨(R u49 Z2531 49),Z7428,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z296,(R Z3988 u84 84),Z296,Z296⟩,⟨(R u23 Z1209 23),(R Z5388 u84 84),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1987,(R (R Z6925 u16 16) u80 80),Z1987,Z1987⟩,⟨Z2778,Z7625,Z2778,Z2778⟩⟩,⟨⟨Z474,Z4749,Z474,Z474⟩,⟨(R Z1385 u28 28),Z5800,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7108 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7838,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R Z746 u16 16),Z5010,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1577 23),(R (R Z6270 u16 16) u80 80),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2312 45),(R (R Z7324 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z904,(R (R (R Z5075 u14 14) u78 78) u84 84),Z904,Z904⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6386,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2357 109),(R (R Z7349 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z176,Z3756,Z176,Z176⟩,⟨Z1124,(R (R Z5185 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1876,Z6789,Z1876,Z1876⟩,⟨(R u113 Z2616 113),Z7483,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z348,(R (R Z4150 u14 14) u78 78),Z348,Z348⟩,⟨Z1279,Z5623,Z1279,Z1279⟩,⟨Z2038,Z6965,Z2038,Z2038⟩,⟨(R u56 Z2847 56),Z7671,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4791 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1442,Z6014,Z1442,Z1442⟩,⟨(R u43 Z2214 43),(R (R Z7182 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨⟨Z35,Z3553,Z35,Z35⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z5095 u14 14) u78 78),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1755,Z6522,Z1755,Z1755⟩,⟨(R u128 Z2478 128),(R (R Z7378 u16 16) u80 80),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1150 23),Z5253,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 Z1918 109),Z6825,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7526 u28 28),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4182 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u30 Z1313 30),Z5700,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u56 Z2059 56),(R Z6997 u28 28),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u113 Z2934 113),Z7708,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4868,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1506,Z6110,Z1506,Z1506⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7255 u28 28),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u128 (R u127 Z3239 127) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1014 u28 28),(R (R Z5130 u14 14) u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1782,Z6662,Z1782,Z1782⟩,⟨(R u113 Z2517 113),Z7405,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3863,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u23 Z1166 23),(R Z5352 u84 84),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1969,(R Z6891 u28 28),Z1969,Z1969⟩,⟨Z2734,Z7573,Z2734,Z2734⟩⟩,⟨⟨(R Z404 u80 80),Z4514,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1353,Z5756,Z1353,Z1353⟩,⟨Z2086,(R (R Z7060 u16 16) u80 80),Z2086,Z2086⟩,⟨Z2990,Z7805,Z2990,Z2990⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4914 u14 14) u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u30 Z1530 30),Z6218,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u107 Z2277 107),(R (R Z7308 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 Z1100 30),(R (R Z5152 u14 14) u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1850,Z6752,Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z7432,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,(R (R Z4052 u14 14) u78 78),Z300,Z300⟩,⟨(R u56 Z1214 56),(R Z5410 u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1991,(R (R Z6929 u16 16) u80 80),Z1991,Z1991⟩,⟨(R Z2782 u120 120),Z7639,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z482 u14 14),(R (R Z4755 u14 14) u78 78),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1390,Z5823,Z1390,Z1390⟩,⟨Z2175,Z7113,Z2175,Z2175⟩,⟨(R u107 Z3045 107),Z7849,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z750,Z5040,Z750,Z750⟩,⟨Z1584,(R (R Z6286 u16 16) u80 80),Z1584,Z1584⟩,⟨(R u109 Z2317 109),(R (R Z7328 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R (R (R Z5079 u14 14) u78 78) u84 84),Z926,Z926⟩,⟨(R u128 Z1669 128),(R Z6454 u28 28),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u109 Z2363 109),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z185,Z3761,Z185,Z185⟩,⟨Z1131,(R Z5199 u84 84),Z1131,Z1131⟩,⟨Z1880,(R Z6796 u28 28),Z1880,Z1880⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7496,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4158 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1286,Z5638,Z1286,Z1286⟩,⟨(R Z2046 u111 111),Z6969,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u56 Z2856 56),Z7676,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4829,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1462 u124 124),(R (R Z6038 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u43 Z2224 43),Z7190,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,(R (R Z5115 u14 14) u78 78),Z990,Z990⟩,⟨Z1770,(R Z6550 u28 28),Z1770,Z1770⟩,⟨(R u49 Z2505 49),(R (R Z7384 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1154 23),Z5286,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 Z1936 109),Z6835,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2694 49),Z7548,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z383,(R Z4262 u84 84),Z383,Z383⟩,⟨(R u30 Z1325 30),Z5715,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2064,Z7023,Z2064,Z2064⟩,⟨(R u60 Z2947 60),(R Z7743 u28 28),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z593,Z4887,Z593,Z593⟩,⟨(R Z1513 u94 94),Z6138,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2246 43),(R (R Z7293 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R (R Z5136 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u107 Z1815 107),Z6690,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,Z7409,Z2522,Z2522⟩⟩,⟨⟨Z277,Z3873,Z277,Z277⟩,⟨(R u23 Z1172 23),(R Z5367 u84 84),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1979,Z6904,Z1979,Z1979⟩,⟨(R u56 Z2749 56),Z7584,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4560,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1358 u94 94),Z5768,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2096 u120 120),(R (R Z7065 u16 16) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z2994 u124 124),Z7819,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4921 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 (R Z1540 u14 14) 30),(R (R Z6238 u16 16) u80 80),(R u30 (R Z1540 u14 14) 30),(R u30 (R Z1540 u14 14) 30)⟩,⟨(R u45 Z2303 45),(R (R Z7314 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z1104 30),(R (R Z5159 u14 14) u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1859,(R (R Z6767 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2555 113),(R Z7448 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z315,(R (R (R Z4125 u14 14) u78 78) u84 84),Z315,Z315⟩,⟨(R u56 Z1219 56),Z5593,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1995,(R Z6936 u28 28),Z1995,Z1995⟩,⟨(R Z2786 u120 120),(R Z7647 u28 28),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z489,(R (R Z4759 u14 14) u78 78),Z489,Z489⟩,⟨Z1394,Z5855,Z1394,Z1394⟩,⟨Z2195,Z7154,Z2195,Z2195⟩,(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z5058 u14 14) u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1601,(R Z6310 u28 28),Z1601,Z1601⟩,⟨(R u109 Z2325 109),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z932 u84 84),(R (R (R Z5083 u14 14) u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6478,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3767,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1140,(R Z5206 u84 84),Z1140,Z1140⟩,⟨Z1885,Z6804,Z1885,Z1885⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7506,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z357,(R (R Z4165 u14 14) u78 78),Z357,Z357⟩,⟨Z1296,Z5658,Z1296,Z1296⟩,⟨Z2050,Z6976,Z2050,Z2050⟩,⟨(R (R u56 Z2864 56) u64 64),Z7682,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4850,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1466,(R Z6062 u28 28),Z1466,Z1466⟩,⟨(R u107 Z2229 107),Z7200,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3601,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z996,(R (R Z5119 u14 14) u78 78),Z996,Z996⟩,⟨Z1774,Z6606,Z1774,Z1774⟩,⟨(R u113 Z2509 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,Z3847,Z244,Z244⟩,⟨(R u23 Z1158 23),Z5305,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1955,Z6865,Z1955,Z1955⟩,⟨(R u113 Z2713 113),Z7558,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z391,(R Z4280 u84 84),Z391,Z391⟩,⟨Z1336,Z5727,Z1336,Z1336⟩,⟨(R u56 Z2068 56),Z7029,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u60 Z2962 60),(R Z7754 u28 28),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z606,(R (R (R Z4905 u14 14) u78 78) u84 84),Z606,Z606⟩,⟨(R Z1517 u94 94),Z6162,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1091 u87 87),(R (R Z5141 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1828 107),(R (R Z6715 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),Z7419,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z289,Z3878,Z289,Z289⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z5376 u84 84),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1983,(R (R Z6919 u16 16) u80 80),Z1983,Z1983⟩,⟨Z2768,Z7610,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z449 65),Z4600,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1381 u28 28),Z5789,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7078,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2999,Z7833,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z663 109),Z4989,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1572,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1572,Z1572⟩,⟨(R u45 Z2308 45),(R (R Z7318 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3359⟩⟩,⟨⟨⟨Z158,Z3712,Z158,Z158⟩,⟨(R u30 Z1109 30),(R (R Z5166 u14 14) u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1863,(R (R Z6774 u16 16) u80 80),Z1863,Z1863⟩,⟨Z2574,Z7469,Z2574,Z2574⟩⟩,⟨⟨Z328,(R (R Z4132 u14 14) u78 78),Z328,Z328⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z5601,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2020,Z6942,Z2020,Z2020⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7660,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z501,(R (R Z4763 u14 14) u78 78),Z501,Z501⟩,⟨Z1399,(R (R Z5966 u16 16) u80 80),Z1399,Z1399⟩,⟨Z2201,Z7167,Z2201,Z2201⟩,(R u45 Z3111 45)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5063 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 Z1608 127),Z6334,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨Z2329,(R (R Z7338 u16 16) u80 80),Z2329,Z2329⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5068 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1619 u87 87),Z6374,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2335 45),(R (R Z7345 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z165,Z3722,Z165,Z165⟩,⟨Z1114,(R (R Z5176 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1873,Z6781,Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z7479,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z341,(R (R Z4145 u14 14) u78 78),Z341,Z341⟩,⟨Z1255,Z5611,Z1255,Z1255⟩,⟨Z2032,Z6959,Z2032,Z2032⟩,⟨(R u56 Z2843 56),Z7667,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4786 u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1411,Z5998,Z1411,Z1411⟩,⟨Z2206,(R (R Z7177 u16 16) u80 80),Z2206,Z2206⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,(R (R Z5092 u14 14) u78 78),Z960,Z960⟩,⟨Z1742,Z6506,Z1742,Z1742⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7374 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3813,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1146 u94 94),Z5248,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1890,Z6822,Z1890,Z1890⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7518,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z366,(R (R Z4171 u14 14) u78 78),Z366,Z366⟩,⟨Z1306,Z5678,Z1306,Z1306⟩,⟨Z2056,(R Z6994 u28 28),Z2056,Z2056⟩,⟨(R u113 Z2921 113),(R Z7692 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z559,Z4859,Z559,Z559⟩,⟨(R u30 Z1473 30),Z6094,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2238 107),Z7236,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1008,(R (R Z5127 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1779,Z6642,Z1779,Z1779⟩,⟨(R u113 Z2514 113),Z7398,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3860,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u23 Z1163 23),(R Z5344 u84 84),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1966,Z6878,Z1966,Z1966⟩,⟨(R u113 Z2725 113),Z7570,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4326,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1347,Z5745,Z1347,Z1347⟩,⟨Z2080,(R (R Z7055 u16 16) u80 80),Z2080,Z2080⟩,⟨Z2979,(R Z7761 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4911 u14 14) u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u30 Z1524 30),(R Z6194 u28 28),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u107 Z2272 107),(R (R Z7303 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 Z1097 30),(R (R Z5149 u14 14) u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1844,Z6727,Z1844,Z1844⟩,⟨(R u49 Z2532 49),Z7429,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4005,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z5392 u84 84),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1988,(R (R Z6926 u16 16) u80 80),Z1988,Z1988⟩,⟨Z2779,Z7630,Z2779,Z2779⟩⟩,⟨⟨Z475,(R (R Z4751 u14 14) u78 78),Z475,Z475⟩,⟨Z1387,Z5802,Z1387,Z1387⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7110,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3041 107),Z7843,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z747 u16 16),Z5019,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1578,(R (R Z6274 u16 16) u80 80),Z1578,Z1578⟩,⟨(R u109 Z2314 109),(R (R Z7325 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z905,(R (R (R Z5076 u14 14) u78 78) u84 84),Z905,Z905⟩,⟨Z1656,Z6390,Z1656,Z1656⟩,⟨(R u109 Z2358 109),(R (R Z7351 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z178,Z3758,Z178,Z178⟩,⟨Z1125,(R Z5195 u84 84),Z1125,Z1125⟩,⟨Z1877,Z6790,Z1877,Z1877⟩,⟨(R u113 Z2617 113),Z7484,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4152 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1281,Z5626,Z1281,Z1281⟩,⟨Z2041,Z6966,Z2041,Z2041⟩,⟨(R u56 Z2850 56),Z7673,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4794 u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1445,Z6018,Z1445,Z1445⟩,⟨(R u43 Z2216 43),(R (R Z7183 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3557,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z5096 u14 14) u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1756,Z6526,Z1756,Z1756⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7379 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1151 23),Z5256,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 Z1924 109),Z6826,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2681,(R Z7527 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4183 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u30 Z1314 30),Z5708,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2060,Z7012,Z2060,Z2060⟩,⟨(R u113 Z2937 113),Z7723,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z589 u28 28),Z4869,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1507,Z6114,Z1507,Z1507⟩,⟨(R u43 Z2243 43),Z7279,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 (R u127 Z3241 127) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,(R (R Z5131 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1784,Z6674,Z1784,Z1784⟩,⟨(R u113 Z2518 113),Z7406,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3864,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u23 Z1167 23),(R Z5358 u84 84),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1970,Z6895,Z1970,Z1970⟩,⟨(R u56 Z2736 56),Z7575,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z405 u80 80),Z4516,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1354 u94 94),Z5759,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2088,(R (R Z7062 u16 16) u80 80),Z2088,Z2088⟩,⟨Z2991,Z7808,Z2991,Z2991⟩⟩,⟨⟨Z618,(R (R Z4915 u14 14) u78 78),Z618,Z618⟩,⟨(R u30 Z1532 30),Z6222,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R Z2294 u124 124),(R (R (R Z7310 u16 16) u28 28) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3683,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1101,(R (R Z5155 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1853,(R (R Z6764 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R Z7434 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4060 u84 84),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u56 Z1216 56),Z5483,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1992,(R (R Z6930 u16 16) u80 80),Z1992,Z1992⟩,⟨(R Z2783 u120 120),Z7641,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4756 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1391,Z5826,Z1391,Z1391⟩,⟨Z2176,Z7114,Z2176,Z2176⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5042,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u23 Z1586 23),Z6294,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2322 109),(R (R Z7329 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,(R (R (R Z5080 u14 14) u78 78) u84 84),Z927,Z927⟩,⟨(R (R Z1672 u80 80) u94 94),Z6466,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R Z2381 u78 78),(R (R (R Z7357 u16 16) u28 28) u80 80),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R Z188 u84 84),Z3762,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1133,(R Z5200 u84 84),Z1133,Z1133⟩,⟨Z1882,Z6801,Z1882,Z1882⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7499,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z353,(R (R Z4160 u14 14) u78 78),Z353,Z353⟩,⟨Z1287,Z5641,Z1287,Z1287⟩,⟨(R Z2047 u111 111),(R Z6972 u28 28),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u56 Z2859 56),Z7678,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4830,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1463 u84 84) u124 124),Z6046,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u43 Z2225 43),Z7191,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u30 Z3176 30)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z992,(R (R Z5116 u14 14) u78 78),Z992,Z992⟩,⟨Z1771,(R Z6554 u28 28),Z1771,Z1771⟩,⟨(R u113 Z2506 113),(R (R Z7385 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1155 23),Z5287,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1939,(R Z6843 u28 28),Z1939,Z1939⟩,⟨Z2705,Z7552,Z2705,Z2705⟩⟩,⟨⟨Z385,(R Z4265 u84 84),Z385,Z385⟩,⟨(R u30 Z1326 30),Z5719,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u56 Z2065 56),Z7024,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u60 Z2957 60),(R Z7748 u28 28),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z594,Z4892,Z594,Z594⟩,⟨(R Z1514 u94 94),Z6142,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2247 43),(R (R Z7294 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨⟨Z87,Z3637,Z87,Z87⟩,⟨Z1077,(R (R Z5138 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u107 Z1818 107),Z6694,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),Z7411,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,Z3874,Z283,Z283⟩,⟨(R u23 Z1173 23),(R Z5368 u84 84),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1980,Z6905,Z1980,Z1980⟩,⟨(R u56 Z2750 56),(R Z7592 u28 28),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4568,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1359 u94 94),Z5772,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R Z2099 u120 120),(R (R Z7066 u16 16) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2995 u124 124),Z7821,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4940 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1541 30),(R (R Z6242 u16 16) u80 80),(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u45 Z2304 45),(R (R Z7315 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1105,(R (R Z5160 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1860,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2556 113),(R Z7449 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u23 Z317 23),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u56 Z1220 56),Z5596,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2012,Z6939,Z2012,Z2012⟩,⟨Z2787,(R Z7648 u28 28),Z2787,Z2787⟩⟩,⟨⟨Z495,(R (R Z4760 u14 14) u78 78),Z495,Z495⟩,⟨Z1395,Z5954,Z1395,Z1395⟩,⟨Z2197,Z7158,Z2197,Z2197⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R Z776 u111 111),(R (R Z5060 u14 14) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u127 Z1602 127),Z6318,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2326 109),(R (R Z7335 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z933 u84 84),(R (R (R Z5086 u14 14) u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6482,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,(R (R Z7370 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R Z192 u84 84),Z3771,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1142 u94 94),Z5239,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1886,Z6813,Z1886,Z1886⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7507,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z359,(R (R Z4166 u14 14) u78 78),Z359,Z359⟩,⟨Z1301,Z5664,Z1301,Z1301⟩,⟨Z2051,Z6977,Z2051,Z2051⟩,⟨(R (R u56 Z2865 56) u64 64),Z7683,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4852,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1467 30),Z6074,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2230 107),Z7215,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,(R (R Z5120 u14 14) u78 78),Z999,Z999⟩,⟨Z1775,Z6610,Z1775,Z1775⟩,⟨(R u113 Z2510 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3848,Z247,Z247⟩,⟨(R u23 Z1159 23),(R Z5340 u84 84),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1956,Z6869,Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z7559,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z392,(R Z4282 u84 84),Z392,Z392⟩,⟨Z1337,Z5730,Z1337,Z1337⟩,⟨(R u56 Z2069 56),Z7031,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2963,(R Z7755 u28 28),Z2963,Z2963⟩⟩,⟨⟨Z607,(R (R Z4906 u14 14) u78 78),Z607,Z607⟩,⟨Z1518,(R (R Z6170 u16 16) u80 80),Z1518,Z1518⟩,⟨(R u43 Z2251 43),(R (R Z7299 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3653,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1093,(R (R Z5142 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u107 Z1830 107),Z6717,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2528 49),Z7423,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨(R u23 Z1206 23),(R Z5377 u84 84),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1984,(R (R Z6920 u16 16) u80 80),Z1984,Z1984⟩,⟨Z2769,Z7618,Z2769,Z2769⟩⟩,⟨⟨Z455,Z4604,Z455,Z455⟩,⟨(R Z1382 u28 28),Z5791,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7101,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7834,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u109 Z664 109),Z5000,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1573,(R (R Z6261 u16 16) u80 80),Z1573,Z1573⟩,⟨(R u45 Z2309 45),(R (R Z7320 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3372⟩⟩,⟨⟨⟨Z159,Z3713,Z159,Z159⟩,⟨(R u30 Z1110 30),(R (R Z5167 u14 14) u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1864,(R (R Z6775 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u49 Z2591 49),Z7470,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z330,(R (R Z4138 u14 14) u78 78),Z330,Z330⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),Z5602,(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2021,Z6947,Z2021,Z2021⟩,⟨(R u127 Z2827 127),Z7661,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z505,(R (R Z4766 u14 14) u78 78),Z505,Z505⟩,⟨Z1407,Z5970,Z1407,Z1407⟩,⟨Z2202,Z7168,Z2202,Z2202⟩,(R u45 Z3113 45)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5064 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1610,Z6338,Z1610,Z1610⟩,⟨(R u45 Z2330 45),(R (R Z7339 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3464,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,(R (R Z5071 u14 14) u78 78),Z883,Z883⟩,⟨Z1625,Z6378,Z1625,Z1625⟩,⟨(R u45 Z2337 45),(R (R Z7347 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z172,Z3733,Z172,Z172⟩,⟨(R u30 Z1115 30),(R (R Z5178 u14 14) u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1874,(R Z6783 u28 28),Z1874,Z1874⟩,⟨(R u113 Z2613 113),Z7480,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z344,(R (R Z4146 u14 14) u78 78),Z344,Z344⟩,⟨Z1275,Z5615,Z1275,Z1275⟩,⟨Z2034,Z6963,Z2034,Z2034⟩,⟨(R u56 Z2844 56),Z7668,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4787 u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1412,Z6002,Z1412,Z1412⟩,⟨(R u43 Z2212 43),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R (R Z5093 u14 14) u78 78),Z982,Z982⟩,⟨Z1745,Z6514,Z1745,Z1745⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7375 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3816,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1147 u94 94),Z5250,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 Z1892 45),Z6823,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7523 u28 28),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z369,(R (R Z4172 u14 14) u78 78),Z369,Z369⟩,⟨Z1307,Z5682,Z1307,Z1307⟩,⟨(R u56 Z2057 56),(R Z6995 u28 28),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2924 113),(R Z7693 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z565,Z4863,Z565,Z565⟩,⟨Z1484,Z6102,Z1484,Z1484⟩,⟨(R u107 Z2239 107),Z7246,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1011 u28 28),(R (R Z5128 u14 14) u78 78),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1780,Z6646,Z1780,Z1780⟩,⟨(R u113 Z2515 113),Z7399,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3861,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u23 Z1164 23),(R Z5347 u84 84),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1967,(R (R Z6885 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u113 Z2726 113),Z7571,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z402,Z4426,Z402,Z402⟩,⟨Z1348,Z5753,Z1348,Z1348⟩,⟨Z2082,(R (R Z7056 u16 16) u80 80),Z2082,Z2082⟩,⟨Z2982,(R Z7763 u28 28),Z2982,Z2982⟩⟩,⟨⟨Z615,(R (R Z4912 u14 14) u78 78),Z615,Z615⟩,⟨(R u30 Z1526 30),Z6206,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u107 Z2273 107),(R (R Z7304 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3674,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1098,(R (R Z5150 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1847,(R (R Z6732 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u113 Z2549 113),Z7430,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4007,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5398 u84 84),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z1989,(R (R Z6927 u16 16) u80 80),Z1989,Z1989⟩,⟨Z2780,Z7637,Z2780,Z2780⟩⟩,⟨⟨(R Z480 u14 14),(R (R (R Z4752 u14 14) u78 78) u84 84),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1388,Z5805,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7111,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7844,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R Z748 u16 16),Z5023,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1580 23),(R (R Z6278 u16 16) u80 80),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2315 109),(R (R Z7326 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z906,(R (R (R Z5077 u14 14) u78 78) u84 84),Z906,Z906⟩,⟨(R u128 Z1658 128),Z6394,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 Z2360 109),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z180,Z3759,Z180,Z180⟩,⟨Z1127,(R Z5196 u84 84),Z1127,Z1127⟩,⟨Z1878,Z6793,Z1878,Z1878⟩,⟨Z2626,Z7489,Z2626,Z2626⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4154 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1283,Z5630,Z1283,Z1283⟩,⟨(R Z2043 u111 111),Z6967,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u56 Z2852 56),Z7674,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4797 u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1451,Z6022,Z1451,Z1451⟩,⟨(R u43 Z2222 43),(R (R Z7184 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z986 u84 84),(R (R Z5097 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1768,(R Z6538 u28 28),Z1768,Z1768⟩,⟨(R u49 Z2491 49),(R (R Z7381 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3827,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1152 23),Z5258,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u109 Z1925 109),Z6827,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2682 49),Z7541,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,(R (R Z4184 u14 14) u78 78),Z380,Z380⟩,⟨Z1317,Z5709,Z1317,Z1317⟩,⟨(R u56 Z2061 56),Z7018,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2942,Z7725,Z2942,Z2942⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4874,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1509,Z6126,Z1509,Z1509⟩,⟨(R u43 Z2244 43),Z7285,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1044 23),(R (R Z5132 u14 14) u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u43 Z1789 43),Z6678,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),Z7407,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3866,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u23 Z1168 23),(R Z5361 u84 84),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1973,Z6896,Z1973,Z1973⟩,⟨(R u56 Z2745 56),Z7576,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z406,Z4546,Z406,Z406⟩,⟨(R Z1355 u94 94),Z5763,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2090,(R (R Z7063 u16 16) u80 80),Z2090,Z2090⟩,⟨Z2992,Z7810,Z2992,Z2992⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4916 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u30 Z1534 30),Z6226,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 Z2299 45),(R (R Z7312 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1102,(R (R Z5157 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1856,(R (R Z6765 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z7442,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z309,(R (R Z4122 u14 14) u78 78),Z309,Z309⟩,⟨(R u56 Z1217 56),Z5589,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1993,Z6933,Z1993,Z1993⟩,⟨(R Z2784 u120 120),(R Z7644 u28 28),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4757 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1392,Z5830,Z1392,Z1392⟩,⟨Z2177,(R Z7131 u28 28),Z2177,Z2177⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5045,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u23 Z1589 23),Z6302,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2323 109),(R (R Z7330 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z930 u84 84),(R (R (R Z5081 u14 14) u78 78) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6470,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z189,Z3763,Z189,Z189⟩,⟨Z1134,(R Z5201 u84 84),Z1134,Z1134⟩,⟨Z1883,Z6802,Z1883,Z1883⟩,⟨(R u56 Z2641 56),(R Z7502 u28 28),(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨Z354,(R (R Z4162 u14 14) u78 78),Z354,Z354⟩,⟨Z1292,Z5645,Z1292,Z1292⟩,⟨(R Z2048 u111 111),Z6974,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7679,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4836,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6054,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u107 Z2226 107),(R Z7192 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u30 Z3178 30)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z993,(R (R Z5117 u14 14) u78 78),Z993,Z993⟩,⟨Z1772,(R Z6558 u28 28),Z1772,Z1772⟩,⟨(R u113 Z2507 113),(R (R Z7386 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3831,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1156 23),Z5290,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1943,(R Z6844 u28 28),Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z7554,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z386,(R Z4266 u84 84),Z386,Z386⟩,⟨Z1327,Z5723,Z1327,Z1327⟩,⟨(R u56 Z2066 56),Z7027,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u60 Z2958 60),(R Z7749 u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z599,Z4896,Z599,Z599⟩,⟨(R Z1515 u94 94),Z6150,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7295 u16 16) u80 80),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨(R Z1089 u87 87),(R (R Z5139 u14 14) u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1819 107),Z6702,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R Z7413 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z285,Z3875,Z285,Z285⟩,⟨Z1201,(R Z5371 u84 84),Z1201,Z1201⟩,⟨Z1981,(R (R Z6917 u16 16) u80 80),Z1981,Z1981⟩,⟨Z2754,(R Z7593 u28 28),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z440 65),Z4584,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z5774,Z1360,Z1360⟩,⟨(R Z2100 u120 120),Z7070,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2996 u124 124),Z7825,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4947 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 (R Z1544 u14 14) 30),(R (R Z6246 u16 16) u80 80),(R u30 (R Z1544 u14 14) 30),(R u30 (R Z1544 u14 14) 30)⟩,⟨(R u45 Z2306 45),(R (R Z7316 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3352⟩⟩,⟨⟨⟨Z139,Z3708,Z139,Z139⟩,⟨(R u30 Z1106 30),(R (R Z5163 u14 14) u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1861,(R (R Z6771 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u113 Z2557 113),(R Z7451 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z318,(R (R (R Z4128 u14 14) u78 78) u84 84),Z318,Z318⟩,⟨(R u56 Z1221 56),Z5599,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2017,Z6940,Z2017,Z2017⟩,⟨(R u56 (R u23 Z2791 23) 56),(R Z7649 u28 28),(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨Z499,(R (R Z4761 u14 14) u78 78),Z499,Z499⟩,⟨Z1397,Z5958,Z1397,Z1397⟩,⟨Z2199,Z7163,Z2199,Z2199⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5061 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,Z6326,Z1604,Z1604⟩,⟨(R u109 Z2327 109),(R (R Z7336 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,(R (R Z5089 u14 14) u78 78),Z934,Z934⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6486,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2456 u64 64),(R (R Z7371 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z193 u84 84),Z3773,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1143 u94 94),Z5240,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1887,Z6818,Z1887,Z1887⟩,⟨(R u56 Z2647 56),Z7508,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z360,(R (R Z4168 u14 14) u78 78),Z360,Z360⟩,⟨Z1302,Z5666,Z1302,Z1302⟩,⟨(R u56 Z2052 56),Z6978,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7685,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4853,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1468 30),Z6082,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2232 107),Z7232,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3189⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3603,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1001,(R (R Z5121 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1776,Z6630,Z1776,Z1776⟩,⟨(R u113 Z2511 113),(R (R Z7392 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z257,Z3854,Z257,Z257⟩,⟨(R u23 Z1160 23),(R Z5341 u84 84),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1959,Z6874,Z1959,Z1959⟩,⟨(R u113 Z2718 113),Z7562,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z395,(R Z4286 u84 84),Z395,Z395⟩,⟨Z1341,Z5732,Z1341,Z1341⟩,⟨Z2076,Z7049,Z2076,Z2076⟩,⟨Z2965,(R Z7756 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z611,(R (R Z4908 u14 14) u78 78),Z611,Z611⟩,⟨(R u30 Z1520 30),Z6174,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7300 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1094 u87 87),(R (R Z5143 u14 14) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1833,Z6719,Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R Z7424 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z3978 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1207 23),(R Z5380 u84 84),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1985,(R (R (R Z6922 u16 16) u28 28) u80 80),Z1985,Z1985⟩,⟨Z2770,Z7620,Z2770,Z2770⟩⟩,⟨⟨Z459,Z4656,Z459,Z459⟩,⟨(R Z1383 u28 28),Z5796,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7102,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7835,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R Z665 u78 78),Z5002,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u23 Z1574 23),(R (R Z6262 u16 16) u80 80),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2310 45),(R (R Z7321 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3375⟩⟩,⟨⟨⟨Z160,Z3716,Z160,Z160⟩,⟨Z1111,(R (R Z5170 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1866,(R (R Z6776 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u113 Z2602 113),Z7474,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z331,(R (R Z4140 u14 14) u78 78),Z331,Z331⟩,⟨(R (R Z1251 u87 87) u120 120),Z5606,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2026,(R Z6949 u28 28),Z2026,Z2026⟩,⟨(R u127 Z2830 127),Z7662,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4768 u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1408,Z5974,Z1408,Z1408⟩,⟨Z2203,(R (R Z7173 u16 16) u80 80),Z2203,Z2203⟩,(R u45 Z3115 45)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5065 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 Z1611 127),Z6358,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 Z2331 45),(R (R Z7340 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3465,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z894,(R (R (R Z5073 u14 14) u78 78) u84 84),Z894,Z894⟩,⟨(R u30 Z1627 30),Z6382,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2356 109),(R (R Z7348 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z174,Z3735,Z174,Z174⟩,⟨Z1122,(R (R Z5181 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1875,Z6788,Z1875,Z1875⟩,⟨(R u113 Z2614 113),Z7481,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4148 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1278,Z5619,Z1278,Z1278⟩,⟨Z2035,Z6964,Z2035,Z2035⟩,⟨(R u56 Z2846 56),Z7669,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z512,(R Z4788 u84 84),Z512,Z512⟩,⟨Z1440,Z6010,Z1440,Z1440⟩,⟨(R u43 Z2213 43),(R (R Z7180 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z5094 u14 14) u78 78),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1754,Z6518,Z1754,Z1754⟩,⟨(R u128 Z2475 128),(R (R Z7377 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3817,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1149 23),Z5251,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u45 Z1898 45),Z6824,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7525 u28 28),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z372,(R (R Z4181 u14 14) u78 78),Z372,Z372⟩,⟨(R u30 Z1312 30),Z5696,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2058,(R Z6996 u28 28),Z2058,Z2058⟩,⟨(R u113 Z2928 113),(R Z7695 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4866,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1503,(R (R Z6106 u16 16) u80 80),Z1503,Z1503⟩,⟨(R u107 Z2240 107),(R Z7252 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 (R u127 Z3238 127) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1013 u28 28),(R (R Z5129 u14 14) u78 78),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1781,Z6658,Z1781,Z1781⟩,⟨(R u113 Z2516 113),(R Z7401 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z270,Z3862,Z270,Z270⟩,⟨(R u23 Z1165 23),(R Z5350 u84 84),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1968,Z6889,Z1968,Z1968⟩,⟨Z2731,Z7572,Z2731,Z2731⟩⟩,⟨⟨(R Z403 u80 80),Z4462,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1349,Z5755,Z1349,Z1349⟩,⟨Z2084,(R (R (R Z7058 u16 16) u28 28) u80 80),Z2084,Z2084⟩,⟨Z2989,Z7803,Z2989,Z2989⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4913 u14 14) u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u30 Z1528 30),Z6214,(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u107 Z2275 107),(R (R Z7305 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1099,(R (R Z5151 u14 14) u78 78),Z1099,Z1099⟩,⟨Z1849,Z6736,Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z7431,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4012,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1213,(R Z5403 u84 84),Z1213,Z1213⟩,⟨Z1990,(R (R Z6928 u16 16) u80 80),Z1990,Z1990⟩,⟨(R Z2781 u120 120),Z7638,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4753 u14 14) u78 78),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1389,Z5818,Z1389,Z1389⟩,⟨Z2155,Z7112,Z2155,Z2155⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7846,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R Z749 u16 16),Z5027,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1583 23),(R (R Z6282 u16 16) u80 80),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2316 109),(R (R Z7327 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,(R (R (R Z5078 u14 14) u78 78) u84 84),Z908,Z908⟩,⟨(R u128 Z1660 128),Z6450,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2361 109),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z182,Z3760,Z182,Z182⟩,⟨Z1128,(R Z5197 u84 84),Z1128,Z1128⟩,⟨Z1879,Z6794,Z1879,Z1879⟩,⟨Z2628,Z7493,Z2628,Z2628⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4156 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1284,Z5636,Z1284,Z1284⟩,⟨(R Z2044 u111 111),Z6968,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u56 Z2853 56),Z7675,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4827,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6034,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u43 Z2223 43),(R (R Z7186 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z988 u87 87),(R (R Z5100 u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1769,(R Z6542 u28 28),Z1769,Z1769⟩,⟨(R u49 Z2492 49),(R (R Z7383 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3828,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1153 23),Z5263,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u109 Z1931 109),Z6834,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),Z7542,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z382,Z4220,Z382,Z382⟩,⟨(R u30 Z1324 30),Z5710,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u56 Z2063 56),Z7022,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2946,Z7728,Z2946,Z2946⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4876,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1510,(R Z6130 u28 28),Z1510,Z1510⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7287,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1067,(R (R Z5133 u14 14) u78 78),Z1067,Z1067⟩,⟨Z1807,Z6682,Z1807,Z1807⟩,⟨(R u113 Z2521 113),Z7408,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z276,Z3868,Z276,Z276⟩,⟨(R u23 Z1169 23),(R Z5363 u84 84),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1975,(R (R Z6901 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u56 Z2748 56),Z7580,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4556,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1356 u94 94),Z5766,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2093,(R (R Z7064 u16 16) u80 80),Z2093,Z2093⟩,⟨(R Z2993 u124 124),Z7815,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4919 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u30 Z1537 30),(R (R Z6234 u16 16) u80 80),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 Z2301 45),(R (R Z7313 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1103 30),(R (R Z5158 u14 14) u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1858,(R (R Z6766 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2554 113),(R Z7447 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4124 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1218,Z5592,Z1218,Z1218⟩,⟨Z1994,Z6934,Z1994,Z1994⟩,⟨Z2785,(R Z7646 u28 28),Z2785,Z2785⟩⟩,⟨⟨Z488,(R (R Z4758 u14 14) u78 78),Z488,Z488⟩,⟨Z1393,Z5841,Z1393,Z1393⟩,⟨Z2178,(R Z7135 u28 28),Z2178,Z2178⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (R Z5057 u14 14) u78 78) u84 84),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1599,Z6306,Z1599,Z1599⟩,⟨(R u109 Z2324 109),(R (R Z7332 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z931 u84 84),(R (R (R Z5082 u14 14) u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6474,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3764,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1137,(R Z5203 u84 84),Z1137,Z1137⟩,⟨Z1884,Z6803,Z1884,Z1884⟩,⟨(R u60 Z2642 60),Z7504,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z356,(R (R Z4164 u14 14) u78 78),Z356,Z356⟩,⟨Z1293,Z5653,Z1293,Z1293⟩,⟨Z2049,Z6975,Z2049,Z2049⟩,⟨(R (R u56 Z2862 56) u64 64),Z7680,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4847,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6058,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u107 Z2228 107),Z7197,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3598,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z995,(R (R Z5118 u14 14) u78 78),Z995,Z995⟩,⟨Z1773,(R Z6562 u28 28),Z1773,Z1773⟩,⟨(R u113 Z2508 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3832,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1157 23),Z5298,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1949,Z6859,Z1949,Z1949⟩,⟨(R u113 Z2712 113),Z7557,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z389,(R Z4267 u84 84),Z389,Z389⟩,⟨Z1335,Z5726,Z1335,Z1335⟩,⟨Z2067,Z7028,Z2067,Z2067⟩,⟨(R u60 Z2959 60),(R Z7750 u28 28),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z605,(R (R Z4904 u14 14) u78 78),Z605,Z605⟩,⟨(R Z1516 u94 94),Z6154,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2249 43),(R (R Z7296 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1090 u87 87),(R (R Z5140 u14 14) u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1827 107),Z6713,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),Z7418,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z286,Z3876,Z286,Z286⟩,⟨(R u23 Z1204 23),(R Z5373 u84 84),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1982,(R (R Z6918 u16 16) u80 80),Z1982,Z1982⟩,⟨Z2759,Z7608,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z446 65),Z4592,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,Z5777,Z1371,Z1371⟩,⟨(R Z2101 u120 120),Z7077,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2998 u124 124),Z7827,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4950 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 (R Z1545 u14 14) 30),(R (R Z6250 u16 16) u80 80),(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R u45 Z2307 45),(R (R Z7317 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3357⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨Z1107,(R (R Z5165 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1862,(R (R Z6773 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z7464,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4130 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1241,Z5600,Z1241,Z1241⟩,⟨Z2018,Z6941,Z2018,Z2018⟩,⟨(R u56 (R u23 Z2794 23) 56),(R Z7650 u28 28),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨Z500,(R (R Z4762 u14 14) u78 78),Z500,Z500⟩,⟨Z1398,Z5962,Z1398,Z1398⟩,⟨Z2200,Z7165,Z2200,Z2200⟩,Z3105⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5062 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 Z1605 127),Z6330,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7337 u16 16) u80 80),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3521,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,(R (R Z5090 u14 14) u78 78),Z936,Z936⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6494 u28 28),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2457 u16 16),(R (R Z7372 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z194,Z3774,Z194,Z194⟩,⟨Z1144,Z5242,Z1144,Z1144⟩,⟨Z1888,(R Z6819 u28 28),Z1888,Z1888⟩,⟨(R u60 Z2648 60),Z7510,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z363,(R (R Z4169 u14 14) u78 78),Z363,Z363⟩,⟨Z1304,Z5667,Z1304,Z1304⟩,⟨Z2054,Z6979,Z2054,Z2054⟩,⟨Z2893,(R Z7689 u28 28),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z557 107),Z4854,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1471 30),Z6086,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2233 107),Z7233,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1002,(R (R Z5122 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1777,Z6634,Z1777,Z1777⟩,⟨(R u113 Z2512 113),(R (R Z7393 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z260,Z3858,Z260,Z260⟩,⟨(R u23 Z1161 23),(R Z5342 u84 84),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1962,Z6875,Z1962,Z1962⟩,⟨(R u113 Z2719 113),Z7564,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z398,(R Z4294 u84 84),Z398,Z398⟩,⟨Z1342,Z5738,Z1342,Z1342⟩,⟨Z2077,(R (R Z7053 u16 16) u80 80),Z2077,Z2077⟩,⟨Z2971,(R Z7757 u28 28),Z2971,Z2971⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4909 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u30 Z1521 30),Z6178,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2269 107),(R (R Z7301 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,(R (R Z5146 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1837,(R Z6721 u28 28),Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z7427,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z3980 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z5385 u84 84),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1986,(R (R Z6924 u16 16) u80 80),Z1986,Z1986⟩,⟨Z2777,Z7624,Z2777,Z2777⟩⟩,⟨⟨Z463,(R (R Z4733 u14 14) u78 78),Z463,Z463⟩,⟨(R Z1384 u28 28),Z5797,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7104,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7837,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z724,Z5007,Z724,Z724⟩,⟨Z1575,(R (R Z6266 u16 16) u80 80),Z1575,Z1575⟩,⟨(R u45 Z2311 45),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3376⟩⟩,⟨⟨⟨Z161,Z3718,Z161,Z161⟩,⟨(R u30 Z1112 30),(R (R Z5172 u14 14) u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1867,Z6779,Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z7475,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z333,(R (R Z4142 u14 14) u78 78),Z333,Z333⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z5608,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z2028,Z6954,Z2028,Z2028⟩,⟨(R (R Z2836 u87 87) u120 120),Z7664,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z507 u78 78),Z4772,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1409,Z5982,Z1409,Z1409⟩,⟨Z2204,(R (R Z7175 u16 16) u80 80),Z2204,Z2204⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5066 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 Z1614 127),(R Z6362 u28 28),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 Z2332 45),(R (R Z7341 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3460⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37255 ok37255)
