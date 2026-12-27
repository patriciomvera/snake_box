import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s30044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 57349) (lf 57349)) (node (lf 34637770711055) (lf 109963377180726) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 8265060189303468556360) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 6494019616045590200356) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1400971) (lf 3441023) (lf 1400971) (lf 1400971)) (node (lf 31339772796967) (lf 756691601904173086) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 1004399485335765034) (lf 729159) (lf 729159)) (node (lf 16577880243) (lf 6789203553321033809962) (lf 16577880243) (lf 16577880243))) (node (node (lf 319523) (lf 107214866432046) (lf 319523) (lf 319523)) (node (lf 137451705688242) (lf 1116985074618056744) (lf 137451705688242) (lf 137451705688242)) (node (lf 2089183) (lf 747672308961034248) (lf 2089183) (lf 2089183)) (node (lf 8523833403) (lf 1071954575231516722) (lf 8523833403) (lf 8523833403))) (node (node (lf 101716168319113) (lf 1117024662070427760) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744817) (lf 139646433460270) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266164902) (lf 8781532962685419290638) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440927))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 4362477613) (lf 136351925076026) (lf 4362477613) (lf 4362477613)) (node (lf 1941709) (lf 1080987064193646688) (lf 1941709) (lf 1941709)) (node (lf 110621361578709332567834670) (lf 828752495416639524) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 81605370723245044522893318) (lf 13087719478) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015777091735) (lf 7084369466302363254814) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023635) (lf 140752455073840) (lf 2023635) (lf 2023635)) (node (lf 1117027414004498644) (lf 9002866885365735079978) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1368103) (lf 1008913531129298998) (lf 1368103) (lf 1368103)) (node (lf 35738356244527) (lf 9371954888128416448552) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876131) (lf 7231952413996934955016) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902529118) (lf 8707746009480191049784) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 90068884532267570048622626) (lf 112160789856286) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 97926681115941660810297348) (lf 1144014369366966326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835915945) (lf 1071946878649925652) (lf 136904835915945) (lf 136904835915945)) (lf 3244331))) (node (node (node (lf 2617319431) (lf 3162479) (lf 2617319431) (lf 2617319431)) (node (lf 3959873587) (lf 131954818023496) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092016033906830) (lf 140752454746120) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 1153052357497307172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 15033983072) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 8855301933377975222302) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 140750239719486) (lf 16711885013) (lf 16711885013)) (node (lf 16577880247) (lf 9002839867066505691184) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338833174565) (lf 954870336271843392) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216672815) (lf 1116994970222805038) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315693637) (lf 140747017977870) (lf 7315693637) (lf 7315693637)) (node (lf 9408965512754617893054) (lf 1062957271447273532) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 59927477723179) (lf 116559507521576) (lf 59927477723179) (lf 59927477723179)) (node (lf 13490512007) (lf 954865383906115642) (lf 13490512007) (lf 13490512007)) (node (lf 9150666052578913616040) (lf 1098975073886666772) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440955))) (node (node (node (lf 4899020805) (lf 3424633) (lf 4899020805) (lf 4899020805)) (node (lf 7852154917) (lf 139651802185806) (lf 7852154917) (lf 7852154917)) (node (lf 696403) (lf 950350791846445092) (lf 696403) (lf 696403)) (node (lf 141303419363505) (lf 1044926379994873894) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 34636696870935) (lf 918841536971112478) (lf 34636696870935) (lf 34636696870935)) (node (lf 136351858475176) (lf 9150539910550412492830) (lf 136351858475176) (lf 136351858475176)) (node (lf 1728715) (lf 639585917903945736) (lf 1728715) (lf 1728715)) (node (lf 141303956283577) (lf 1153029268558086192) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 57728186064937) (lf 1080976073842098252) (lf 57728186064937) (lf 57728186064937)) (node (lf 1144019871287689374) (lf 927853678659469358) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1892455) (lf 7010555459613533536270) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 1153051259730493502) (lf 3252619) (lf 3252619))) (node (node (lf 26941189349415) (lf 11543740460) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147913) (lf 8265069192104676802624) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 134148203708436) (lf 1941613) (lf 1941613)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 91277957880799342247591950) (lf 123157516910646) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1679437) (lf 1144024264971616328) (lf 1679437) (lf 1679437)) (node (lf 1080994218401956012) (lf 1153014974101405732) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13624500363) (lf 10603487262) (lf 13624500363) (lf 13624500363)) (node (lf 34638307680295) (lf 8264898036627138740254) (lf 34638307680295) (lf 34638307680295)) (node (lf 679959) (lf 122606955495466) (lf 679959) (lf 679959)) (node (lf 68727597867123) (lf 1153019372550635562) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1368227) (lf 112163272884270) (lf 1368227) (lf 1368227)) (node (lf 4362575931) (lf 8265006128515753967656) (lf 4362575931) (lf 4362575931)) (node (lf 1585320401457348696) (lf 6789167505832317108232) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16846315707) (lf 1153025970157371442) (lf 16846315707) (lf 16846315707))) (node (node (lf 128105521225897) (lf 136350381604984) (lf 128105521225897) (lf 128105521225897)) (node (lf 17248559289) (lf 7527136373262611120182) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642341) (lf 1153049057485979662) (lf 66528037642341) (lf 66528037642341)) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (node (lf 7583703081) (lf 112163071557696) (lf 7583703081) (lf 7583703081)) (node (lf 12322848423038629232654) (lf 1144037459111149664) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 140203907735783) (lf 1153022670682914852) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 927828394254614662) (lf 13087801408) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015642841255) (lf 819742001921966110) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 140751649833016) (lf 2023623) (lf 2023623)) (node (lf 8121147507) (lf 8707908131370195288106) (lf 8121147507) (lf 8121147507))) (node (node (lf 88859811084653856798556166) (lf 900827140340645946) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356211743) (lf 8265060173910305767468) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892515) (lf 9002839845076273135624) (lf 1892515) (lf 1892515)) (node (lf 115457101795695841518534718) (lf 1153049060304551992) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 129205167038635) (lf 131951999451166) (lf 129205167038635) (lf 129205167038635)) (node (lf 117111478853765) (lf 8855301948771138011194) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835899593) (lf 91263491948564) (lf 136904835899593) (lf 136904835899593)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (node (lf 1089973376620322978) (lf 113263388508236) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101190345) (lf 116008006680590) (lf 15101190345) (lf 15101190345)) (node (lf 1657386792662171752) (lf 6789194543922755797030) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 8265042151815214858270) (lf 8120639543) (lf 8120639543)) (node (lf 1117015867454554312) (lf 1099005866588143720) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 9372063017957968363702) (lf 1044931877553012784) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 26940786663433) (lf 107215269625920) (lf 26940786663433) (lf 26940786663433)) (node (lf 96114251527134608856891438) (lf 918839882200645678) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 6778560549) (lf 8707601871202370748430) (lf 6778560549) (lf 6778560549)) (node (lf 141304358904033) (lf 1062977062656868412) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 59927477723173) (lf 139649252048936) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646665) (lf 9371954898024021098554) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 1062947375842476052) (lf 7449960491) (lf 7449960491)) (lf 3350935))) (node (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (node (lf 7852236857) (lf 14228095060) (lf 7852236857) (lf 7852236857)) (node (lf 1990867) (lf 950357388916310052) (lf 1990867) (lf 1990867)) (node (lf 17248952557) (lf 1153049059096592422) (lf 17248952557) (lf 17248952557))) (node (node (lf 10551960982613777399822) (lf 107212987924510) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638710399027) (lf 1008893186271871006) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510321749) (lf 801715503818244104) (lf 6510321749) (lf 6510321749)) (node (lf 136904835801273) (lf 9003074054247129382960) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 101716168335525) (lf 1144026468625399884) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738356260921) (lf 1117005965339246638) (lf 35738356260921) (lf 35738356260921)) (node (lf 7449927719) (lf 801718803024461838) (lf 7449927719) (lf 7449927719)) (node (lf 3178761) (lf 9003056050843736145988) (lf 3178761) (lf 3178761))) (node (node (lf 34637904994343) (lf 12885426222) (lf 34637904994343) (lf 34637904994343)) (node (lf 128106595131529) (lf 8855392024062220468288) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 1099005860212703252) (lf 62129722466349) (lf 62129722466349)) (lf 3490121)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 3288719405) (lf 139650191573046) (lf 3288719405) (lf 3288719405)) (node (lf 1495254455082893380) (lf 9371954907919625748556) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 62129856929839) (lf 8707655926492527198244) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1679493) (lf 13087604776) (lf 1679493) (lf 1679493)) (node (lf 93696104730989123407855654) (lf 837756396002197534) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974871) (lf 950363986791481392) (lf 974871) (lf 974871)) (node (lf 8389599349) (lf 855777391849996330) (lf 8389599349) (lf 8389599349))) (node (node (lf 88255274378863047984037892) (lf 10939760686) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107771) (lf 8855337967672552390696) (lf 8389107771) (lf 8389107771)) (node (lf 2105569) (lf 792708305234821128) (lf 2105569) (lf 2105569)) (node (lf 68727329366077) (lf 1153052358436831282) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8560118009301034123428) (lf 139651063988348) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 614467) (lf 9371810780636921724982) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820872) (lf 1153055654555844622) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326245))) (node (node (node (lf 1122437) (lf 3228009) (lf 1122437) (lf 1122437)) (node (lf 132503030833321) (lf 131954281152576) (lf 132503030833321) (lf 132503030833321)) (node (lf 13893198023) (lf 1004399483054063624) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452495) (lf 1071946878650122276) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 927828394254614662) (lf 13691805772) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135801968418983) (lf 8264979101420431556638) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 129757338239036) (lf 6510288981) (lf 6510288981)) (node (lf 7986896951) (lf 9003083058147849257002) (lf 7986896951) (lf 7986896951))) (node (node (lf 127005875298439) (lf 1008913531397734458) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823350956063) (lf 864791188308672558) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990851) (lf 1071931485487333384) (lf 1990851) (lf 1990851)) (node (lf 141304358953151) (lf 1153052358839484472) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8633913990596238000266) (lf 94569274638376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7822338331541218279556) (lf 8265042167208377647162) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905372803241) (lf 93462515236884) (lf 136905372803241) (lf 136905372803241)) (lf 3424565))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 4094107699) (lf 136353133035596) (lf 4094107699) (lf 4094107699)) (node (lf 16174915785) (lf 116009482878996) (lf 16174915785) (lf 16174915785)) (node (lf 132507192107241) (lf 8707655927592038826022) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546515) (lf 16644595832) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 7600977379558972555294) (lf 8120639529) (lf 8120639529)) (node (lf 680011) (lf 1099008066416705644) (lf 680011) (lf 680011)) (node (lf 13872496543863466164312) (lf 140749300006960) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57727112241161) (lf 918844288233209928) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200686117047) (lf 1080969471201902638) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638241445) (lf 7010510423617259749390) (lf 15638241445) (lf 15638241445)) (node (lf 1157564758855909600) (lf 1071986461069115452) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 11611234469) (lf 105564659515436) (lf 11611234469) (lf 11611234469)) (node (lf 57729259970569) (lf 1144016568390221882) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 101159096746004) (lf 15906726091) (lf 15906726091)) (lf 3473729))) (node (node (node (lf 109962438189190) (lf 3416479) (lf 109962438189190) (lf 109962438189190)) (node (lf 4093943829) (lf 15033401440) (lf 4093943829) (lf 4093943829)) (node (lf 102762974726248130400632900) (lf 1044957720103157796) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419314353) (lf 792726996932493354) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12819095703) (lf 878301994438541356) (lf 12819095703) (lf 12819095703)) (node (lf 94905178124558541550665754) (lf 9372062969021915398174) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 6493992579054663139336) (lf 8389369941) (lf 8389369941)) (node (lf 9187586568371679461560) (lf 1153055656837546032) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 97318121824393) (lf 116561319788628) (lf 97318121824393) (lf 97318121824393)) (node (lf 1441187619047702584) (lf 116556554731566) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 1044913185855340558) (lf 16577798375) (lf 16577798375)) (node (lf 3293455) (lf 1153055658179723332) (lf 3293455) (lf 3293455))) (node (node (lf 61027123601455) (lf 14227767342) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107668906121) (lf 1008911877969543232) (lf 128107668906121) (lf 128107668906121)) (node (lf 110016382146554406048989228) (lf 140753461166100) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408207)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 4362477615) (lf 113262180548666) (lf 4362477615) (lf 4362477615)) (node (lf 1679563) (lf 1008922873085821012) (lf 1679563) (lf 1679563)) (node (lf 69826572574767) (lf 7231925407792333471780) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3154370575) (lf 1597486) (lf 3154370575) (lf 3154370575)) (node (lf 101717107957927) (lf 1116979577059917854) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777863) (lf 1062972119417978928) (lf 1777863) (lf 1777863)) (node (lf 136905641205973) (lf 1071950177185005610) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1026915284316102818) (lf 900827140072210486) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 68723839311917) (lf 8855392010868080934952) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892581) (lf 6789203534629336137736) (lf 1892581) (lf 1892581)) (node (lf 14020088513050138345532) (lf 1062950674377441336) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8560118009301034107016) (lf 100066161770526) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1613893) (lf 9150593966940080570422) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487591464) (lf 801730896981164052) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3309863))) (node (node (node (lf 1613957) (lf 3195245) (lf 1613957) (lf 1613957)) (node (lf 131953275011240) (lf 112163608428616) (lf 131953275011240) (lf 131953275011240)) (node (lf 13893165199) (lf 122604673794056) (lf 13893165199) (lf 13893165199)) (node (lf 1144046262788374734) (lf 1153029267752779812) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 18254004238) (lf 14228676692) (lf 18254004238) (lf 18254004238)) (node (lf 9076653869361651925158) (lf 9371783745845017919518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967257) (lf 17180549180) (lf 8120967257) (lf 8120967257)) (node (lf 17114800375) (lf 828759092486406192) (lf 17114800375) (lf 17114800375))) (node (node (lf 8486322021408760414342) (lf 107214866972730) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638576082975) (lf 864793387331960878) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315726437) (lf 1153051256106614792) (lf 7315726437) (lf 7315726437)) (node (lf 9445881521099734106334) (lf 1071961172301299772) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 33538393350187) (lf 105564391079976) (lf 33538393350187) (lf 33538393350187)) (node (lf 1630279) (lf 8855355991966666555450) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063144) (lf 801737494051029012) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506487))) (node (node (node (lf 13356032135) (lf 3506547) (lf 13356032135) (lf 13356032135)) (node (lf 4094058533) (lf 123159127523406) (lf 4094058533) (lf 4094058533)) (node (lf 131955221430472) (lf 116010422517780) (lf 131955221430472) (lf 131955221430472)) (node (lf 141303419363561) (lf 828753594928267302) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282159239) (lf 17047249022) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297257) (lf 9150512888952648220702) (lf 136901614297257) (lf 136901614297257)) (node (lf 614427) (lf 140753864646772) (lf 614427) (lf 614427)) (node (lf 141303956300021) (lf 9002866888664269963312) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 31338833158153) (lf 1117002671837872200) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200551866527) (lf 1008916274136809518) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443547845) (lf 7010528438015769264142) (lf 16443547845) (lf 16443547845)) (node (lf 9482770504547611443392) (lf 140753461166140) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 130304007577765) (lf 116559775957036) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101532535098123534344) (lf 8855355995265201438784) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040943787) (lf 104457765879828) (lf 16040943787) (lf 16040943787)) (lf 3178821))) (node (node (node (lf 5033287691) (lf 3539325) (lf 5033287691) (lf 5033287691)) (node (lf 11363716799950966112292) (lf 139654083887216) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 118761551708356) (lf 140752454975524) (lf 118761551708356) (lf 118761551708356)) (node (lf 111830139851395719213236274) (lf 8707655929791062081578) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1843359) (lf 1144021519279570988) (lf 1843359) (lf 1843359)) (node (lf 138001528610995) (lf 900812289283047464) (lf 138001528610995) (lf 138001528610995)) (node (lf 1040479) (lf 8560027915313891016712) (lf 1040479) (lf 1040479)) (node (lf 8523849851) (lf 1153022671622438962) (lf 8523849851) (lf 8523849851))) (node (node (lf 128104447402121) (lf 1117015865977405536) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691389105) (lf 1144037459110920238) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911047) (lf 140747018305550) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 1153055660595642472) (lf 3490065) (lf 3490065))) (node (node (lf 61026049810471) (lf 1015854) (lf 61026049810471) (lf 61026049810471)) (node (lf 7181279307) (lf 9372026958916594040896) (lf 7181279307) (lf 7181279307)) (node (lf 130307900154029) (lf 6789149506826970382372) (lf 130307900154029) (lf 130307900154029)) (lf 3539279))))) (node (node (node (node (node (lf 90119) (lf 3490133) (lf 90119) (lf 90119)) (node (lf 61027123585063) (lf 112162400469046) (lf 61027123585063) (lf 61027123585063)) (node (lf 15772278987) (lf 9371954905720602493000) (lf 15772278987) (lf 15772278987)) (node (lf 1080994218402152652) (lf 6567806592340562624548) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1663115) (lf 3473791) (lf 1663115) (lf 1663115)) (node (lf 34638441930791) (lf 6862945487022662680606) (lf 34638441930791) (lf 34638441930791)) (node (lf 974937) (lf 950357389318963242) (lf 974937) (lf 974937)) (node (lf 16846315699) (lf 801734196187250730) (lf 16846315699) (lf 16846315699))) (node (node (lf 352291) (lf 105564055535662) (lf 352291) (lf 352291)) (node (lf 137451705688234) (lf 8264961092519480180776) (lf 137451705688234) (lf 137451705688234)) (node (lf 1826975) (lf 8560036922513145774088) (lf 1826975) (lf 1826975)) (node (lf 17114816755) (lf 1098976173398392882) (lf 17114816755) (lf 17114816755))) (node (node (lf 128105521160357) (lf 131952335093872) (lf 128105521160357) (lf 128105521160357)) (node (lf 17248559295) (lf 7084387493895012302902) (lf 17248559295) (lf 17248559295)) (node (lf 1908841) (lf 1153029266276384782) (lf 1908841) (lf 1908841)) (lf 3473695))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703085) (lf 12483264570) (lf 7583703085) (lf 7583703085)) (node (lf 15906480325) (lf 9372026976508780085344) (lf 15906480325) (lf 15906480325)) (node (lf 110620845065368920025317422) (lf 8560118002699601379364) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 113810124955787) (lf 12483584058) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802505339063) (lf 7379517371482252951582) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728663) (lf 116010422599730) (lf 1728663) (lf 1728663)) (node (lf 134706416615636) (lf 1153025969620500522) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 30239724216359) (lf 100066497888310) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244511) (lf 1116985074887098408) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925351) (lf 8560117987306438590472) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902398014) (lf 1153029269094957112) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 90068884478223274941366282) (lf 113260301500446) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681115943859833552900) (lf 7379562422871689527354) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108608430249) (lf 1098968476816801812) (lf 128108608430249) (lf 128108608430249)) (lf 3309867))) (node (node (node (lf 2617368583) (lf 3211631) (lf 2617368583) (lf 2617368583)) (node (lf 102816619585683) (lf 136352864600136) (lf 102816619585683) (lf 102816619585683)) (node (lf 13893214409) (lf 116008006352910) (lf 13893214409) (lf 13893214409)) (node (lf 62129856946225) (lf 1153055656032239652) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 115460667523219) (lf 16107044899) (lf 115460667523219) (lf 115460667523219)) (node (lf 1515577) (lf 9150449838557864919070) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 140751649931332) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 1153022671488221232) (lf 17114783975) (lf 17114783975))) (node (node (lf 22542605918217) (lf 1008913531800387648) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216672799) (lf 102262903357486) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315693605) (lf 6272631653468280750094) (lf 7315693605) (lf 7315693605)) (node (lf 141304358969585) (lf 1071964470836232252) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 33538393350181) (lf 123156577386536) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503843527) (lf 8855446063959214129210) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 140749299908628) (lf 7449976939) (lf 7449976939)) (lf 3506491))) (node (node (node (lf 4899282953) (lf 3449251) (lf 4899282953) (lf 4899282953)) (node (lf 7852154901) (lf 123159530176596) (lf 7852154901) (lf 7852154901)) (node (lf 942163) (lf 1004396186398179364) (lf 942163) (lf 942163)) (node (lf 16175194289) (lf 1062940778772791334) (lf 16175194289) (lf 16175194289))) (node (node (lf 34636696838159) (lf 1008913529518686238) (lf 34636696838159) (lf 34636696838159)) (node (lf 1116998273120780456) (lf 954849990743326750) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2056403) (lf 8781289765007005958152) (lf 2056403) (lf 2056403)) (node (lf 136905641238713) (lf 8707908134668730171440) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 57727649128457) (lf 1117004870861127756) (lf 57727649128457) (lf 57727649128457)) (node (lf 1144019871287656606) (lf 1008918473160097838) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7449944167) (lf 8707655914397899292686) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 9003083069142965534782) (lf 3293443) (lf 3293443))) (node (node (lf 34637904994347) (lf 139649520484396) (lf 34637904994347) (lf 34637904994347)) (node (lf 14564270277) (lf 8855365002464456196160) (lf 14564270277) (lf 14564270277)) (node (lf 68726792478797) (lf 17180360724) (lf 68726792478797) (lf 68726792478797)) (lf 3375433)))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122137102) (lf 131953610063926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551710789) (lf 9150539935839179931724) (lf 59928551710789) (lf 59928551710789)) (node (lf 1067481769849749676) (lf 6789194542823244169252) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1417355) (lf 10940039198) (lf 1417355) (lf 1417355)) (node (lf 30239992635415) (lf 9150341752166807830558) (lf 30239992635415) (lf 30239992635415)) (node (lf 778263) (lf 140752455024682) (lf 778263) (lf 778263)) (node (lf 8121131123) (lf 828755793951522858) (lf 8121131123) (lf 8121131123))) (node (node (lf 1400995) (lf 116561319460910) (lf 1400995) (lf 1400995)) (node (lf 35738222026797) (lf 8855301938875533361192) (lf 35738222026797) (lf 35738222026797)) (node (lf 193520556818524) (lf 765686707470549000) (lf 193520556818524) (lf 193520556818524)) (node (lf 16846250171) (lf 1153049059901898802) (lf 16846250171) (lf 16846250171))) (node (node (lf 128104984289417) (lf 136352529088632) (lf 128104984289417) (lf 128104984289417)) (node (lf 17248559281) (lf 8265006136212335362102) (lf 17248559281) (lf 17248559281)) (node (lf 66528037642313) (lf 8781713106670514438158) (lf 66528037642313) (lf 66528037642313)) (lf 3195173))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 7583834161) (lf 113262583201856) (lf 7583834161) (lf 7583834161)) (node (lf 12322920488879339945998) (lf 950349690455752712) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192058063) (lf 855774093315112996) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113259295359110) (lf 13423370312) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015642841239) (lf 9371765731446508404766) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023575) (lf 127557509644348) (lf 2023575) (lf 2023575)) (node (lf 8523817079) (lf 1153049059365027882) (lf 8523817079) (lf 8523817079))) (node (node (lf 88859811120682653817520134) (lf 918841538850160698) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956087) (lf 8855446056262632734764) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990891) (lf 1153022668803866632) (lf 1990891) (lf 1990891)) (node (lf 141304358985975) (lf 8781713129760258621496) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 837764100167843978) (lf 136350046027806) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 125907571875973) (lf 9150449853951027707962) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835899561) (lf 792726996127137812) (lf 136904835899561) (lf 136904835899561)) (lf 3178801))) (node (node (node (lf 10134560903) (lf 3408241) (lf 10134560903) (lf 10134560903)) (node (lf 1089971177395601554) (lf 116561923440716) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16174932169) (lf 1098994317085540366) (lf 16174932169) (lf 16174932169)) (node (lf 1657386792662171696) (lf 792724797909237798) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 2080563219) (lf 16643981347) (lf 2080563219) (lf 2080563219)) (node (lf 66524816023607) (lf 8855337962174994251806) (lf 66524816023607) (lf 66524816023607)) (node (lf 761931) (lf 140753059340392) (lf 761931) (lf 761931)) (node (lf 2039929) (lf 1062946276330930224) (lf 2039929) (lf 2039929))) (node (node (lf 57727649128487) (lf 1144019866924613667) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691405495) (lf 927847081589604398) (lf 106115691405495) (lf 106115691405495)) (node (lf 15906709733) (lf 1153011674090078222) (lf 15906709733) (lf 15906709733)) (node (lf 141304358904001) (lf 1071984262045827132) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 97318390292645) (lf 11543101484) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259987013) (lf 1080966173472718906) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 1071954575231434772) (lf 7181262891) (lf 7181262891)) (lf 3375425))) (node (node (node (lf 92368171745412) (lf 3219847) (lf 92368171745412) (lf 92368171745412)) (node (lf 3825508373) (lf 139652204838996) (lf 3825508373) (lf 3825508373)) (node (lf 1728659) (lf 116009483075620) (lf 1728659) (lf 1728659)) (node (lf 141303419347121) (lf 8781713119864653971494) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10551960982613777367054) (lf 1144021518340046878) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638710399019) (lf 9371954882630858309662) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321741) (lf 828737101985120264) (lf 6510321741) (lf 6510321741)) (node (lf 9445854497302812360920) (lf 1153051258790969392) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 92919941079177) (lf 1008922877850550356) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356228145) (lf 113258019799086) (lf 35738356228145) (lf 35738356228145)) (node (lf 7986798631) (lf 828740400788733966) (lf 7986798631) (lf 7986798631)) (node (lf 3211529) (lf 1153049061109858372) (lf 3211529) (lf 3211529))) (node (node (lf 26941189316623) (lf 13422362670) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638143177) (lf 9150539929242110165056) (lf 15638143177) (lf 15638143177)) (node (lf 68726792429645) (lf 140753058463764) (lf 68726792429645) (lf 68726792429645)) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 35737416622121) (lf 105565599039546) (lf 35737416622121) (lf 35737416622121)) (node (lf 1495254456089550922) (lf 1080976069077368908) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 62129856897103) (lf 1153018272636338212) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1679533) (lf 11544059948) (lf 1679533) (lf 1679533)) (node (lf 93696104730989123407855638) (lf 864777994169073694) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038938879508502) (lf 1044951123838697520) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121131093) (lf 882798990016872490) (lf 8121131093) (lf 8121131093))) (node (node (lf 95119098552453) (lf 13087244334) (lf 95119098552453) (lf 95119098552453)) (node (lf 68723570860077) (lf 8265060171711282511912) (lf 68723570860077) (lf 68723570860077)) (node (lf 843877) (lf 8560081958509419560968) (lf 843877) (lf 843877)) (node (lf 14020088513050675347548) (lf 1153055656971763762) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8560081976655523119240) (lf 92369580261406) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1614019) (lf 8265060179407863906358) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820840) (lf 747687700647411732) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607917) (lf 136352327729216) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040714443) (lf 950360685572194312) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762366017742) (lf 1098968476816998436) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288457225) (lf 13826023502) (lf 3288457225) (lf 3288457225)) (node (lf 105015642742935) (lf 8855274911780210950174) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 130856044576828) (lf 5973385289) (lf 5973385289)) (node (lf 8523800631) (lf 1153055656434892842) (lf 8523800631) (lf 8523800631))) (node (node (lf 819747502366670982) (lf 1080971125435793466) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 34638576148527) (lf 1008906378532012078) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990819) (lf 140746615652360) (lf 1990819) (lf 1990819)) (node (lf 141304358887615) (lf 1153055657374416952) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1053944578863022218) (lf 11274666024) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412634141899923931268) (lf 9150485882748046737466) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789159081) (lf 1062942977795899412) (lf 132506789159081) (lf 132506789159081)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3506545) (lf 11208351879) (lf 11208351879)) (node (lf 3825623077) (lf 13691224140) (lf 3825623077) (lf 3825623077)) (node (lf 16175079629) (lf 116009617113108) (lf 16175079629) (lf 16175079629)) (node (lf 141303419363565) (lf 8781442903887011250214) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12282159251) (lf 1335420) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023593) (lf 8265060166213724373022) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007699) (lf 140753327775852) (lf 1007699) (lf 1007699)) (node (lf 13872496543863466164280) (lf 7231979457584931782704) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31339370061861) (lf 954873085252239432) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200686117023) (lf 1116998268757737518) (lf 140200686117023) (lf 140200686117023)) (node (lf 16443613413) (lf 8707610878401625505806) (lf 16443613413) (lf 16443613413)) (node (lf 1157564758855909568) (lf 1099008059235991612) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 130303739125925) (lf 109962706092076) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745161) (lf 900825486912454720) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 1062950674377408532) (lf 15906726059) (lf 15906726059)) (lf 3506497))) (node (node (node (lf 109962438189188) (lf 3441021) (lf 109962438189188) (lf 109962438189188)) (node (lf 7852236837) (lf 139653010145376) (lf 7852236837) (lf 7852236837)) (node (lf 102762089264516544363790356) (lf 1062965521542905892) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175145137) (lf 7010555475006696325162) (lf 16175145137) (lf 16175145137))) (node (node (lf 12819095695) (lf 918841537910636588) (lf 12819095695) (lf 12819095695)) (node (lf 94905178124558541550600218) (lf 1144001175227432990) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369933) (lf 6567779555349635563528) (lf 8389369933) (lf 8389369933)) (node (lf 9445854497302006923448) (lf 828760191998033970) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 128104984289447) (lf 1144030864524427348) (lf 128104984289447) (lf 128104984289447)) (node (lf 1441187619047702576) (lf 1080987063388209198) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257863) (lf 1062927584633257998) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 9003074085033454960744) (lf 3375377) (lf 3375377))) (node (node (lf 61026184060943) (lf 15033172014) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262138234951729288) (lf 9371954901322555981888) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016824868412175078228012) (lf 140753863868436) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3440975)))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 62126769446959) (lf 116560715481146) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906480331) (lf 9371954912317672259668) (lf 15906480331) (lf 15906480331)) (node (lf 62129856700463) (lf 8560090981101837107236) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5301854223) (lf 12214255651) (lf 5301854223) (lf 5301854223)) (node (lf 101717107957911) (lf 86869740470302) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023641) (lf 1098994319367241776) (lf 2023641) (lf 2023641)) (node (lf 1117027414004498644) (lf 1098971775351881770) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 8412490009117514285188) (lf 918841538581725238) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8389107757) (lf 8855446054063609479208) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 801715504489578504) (lf 1925349) (lf 1925349)) (node (lf 114852565098911132447113276) (lf 1071957873766400056) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1400875) (lf 102265185058846) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 1008906380411404342) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751488355205353373736) (lf 828752495148040212) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685164) (lf 113263120072776) (lf 131954281685164) (lf 131954281685164)) (node (lf 16040714383) (lf 1044951121154342920) (lf 16040714383) (lf 16040714383)) (node (lf 1144046262788341966) (lf 9003056033251550101540) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 149536802717704) (lf 15033172003) (lf 149536802717704) (lf 149536802717704)) (node (lf 9076653869361651925142) (lf 7379562407478526738462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901705) (lf 17181597756) (lf 8120901705) (lf 8120901705)) (node (lf 16712130791) (lf 8560118009296671146032) (lf 16712130791) (lf 16712130791))) (node (node (lf 1035927981061849222) (lf 1144021520219095098) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823216705583) (lf 918836583665713198) (lf 69823216705583) (lf 69823216705583)) (node (lf 7852597349) (lf 1153052355618258952) (lf 7852597349) (lf 7852597349)) (node (lf 9445881521099733975230) (lf 1098982770468175932) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 59926672416811) (lf 109962437656616) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302198343) (lf 918836586887086138) (lf 5302198343) (lf 5302198343)) (node (lf 8855486620552901755048) (lf 828759092217905172) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522871))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094058517) (lf 131955220676686) (lf 4094058517) (lf 4094058517)) (node (lf 131956429406412) (lf 14160461844) (lf 131956429406412) (lf 131956429406412)) (node (lf 16175194345) (lf 8560118003799113007142) (lf 16175194345) (lf 16175194345))) (node (node (lf 819742003734659206) (lf 878296495940796446) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184553) (lf 927828392979054622) (lf 136902151184553) (lf 136902151184553)) (node (lf 1007643) (lf 6124958618387998687240) (lf 1007643) (lf 1007643)) (node (lf 136905775554745) (lf 1153025970023153712) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 57728185999397) (lf 109964250021960) (lf 57728185999397) (lf 57728185999397)) (node (lf 140200551833759) (lf 1080973869248479278) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443547813) (lf 8707628892800135020558) (lf 16443547813) (lf 16443547813)) (node (lf 1157561459784024256) (lf 140753863868476) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 15906250925) (lf 123156845821996) (lf 15906250925) (lf 15906250925)) (node (lf 13490512069) (lf 9150503900445091135552) (lf 13490512069) (lf 13490512069)) (node (lf 16846250155) (lf 127550328635412) (lf 16846250155) (lf 16846250155)) (lf 3195205))) (node (node (node (lf 2885902347) (lf 3359103) (lf 2885902347) (lf 2885902347)) (node (lf 11363716799950966112276) (lf 16644014200) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 134154915848402) (lf 116009617293350) (lf 134154915848402) (lf 134154915848402)) (node (lf 16577896691) (lf 8781442906086034505770) (lf 16577896691) (lf 16577896691))) (node (node (lf 1843393) (lf 100066497314862) (lf 1843393) (lf 1843393)) (node (lf 138001528610987) (lf 927833887449923624) (lf 138001528610987) (lf 138001528610987)) (node (lf 778271) (lf 8707601867903835865096) (lf 778271) (lf 778271)) (node (lf 8389615731) (lf 855781789896507442) (lf 8389615731) (lf 8389615731))) (node (node (lf 101716705222821) (lf 123156242071648) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953575609) (lf 1117024657037197358) (lf 12953575609) (lf 12953575609)) (node (lf 16040911015) (lf 8781505941087655018510) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 1153052362329145452) (lf 3522833) (lf 3522833))) (node (node (lf 34637770743823) (lf 17046683694) (lf 34637770743823) (lf 34637770743823)) (node (lf 5167996939) (lf 1116998269026631744) (lf 5167996939) (lf 5167996939)) (node (lf 132507057823949) (lf 747687702123823140) (lf 132507057823949) (lf 132507057823949)) (lf 3375445))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 113261912113206) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893197963) (lf 1080973870054113352) (lf 13893197963) (lf 13893197963)) (node (lf 1080994218402152620) (lf 765702100633337892) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 7084306415907579953182) (lf 31339772698647) (lf 31339772698647)) (node (lf 729111) (lf 950360687853895722) (lf 729111) (lf 729111)) (node (lf 9224480056519836713138) (lf 8707664936990316838954) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 417827) (lf 107215269134382) (lf 417827) (lf 417827)) (node (lf 137451504287914) (lf 8264979106917989695528) (lf 137451504287914) (lf 137451504287914)) (node (lf 1843297) (lf 1153012773199069192) (lf 1843297) (lf 1843297)) (node (lf 17114816747) (lf 140749434224690) (lf 17114816747) (lf 17114816747))) (node (node (lf 128104447385737) (lf 131954482577520) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953526449) (lf 7822257256844736544822) (lf 12953526449) (lf 12953526449)) (node (lf 66528037642343) (lf 8781695092272004923406) (lf 66528037642343) (lf 66528037642343)) (lf 3490079))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 4362477609) (lf 139650460008506) (lf 4362477609) (lf 4362477609)) (node (lf 1695823) (lf 1117015861212676192) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 8707691955289546227748) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113810124955783) (lf 13087752250) (lf 113810124955783) (lf 113810124955783)) (node (lf 101717107859607) (lf 8264961087021922041886) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827015) (lf 116010825252920) (lf 1827015) (lf 1827015)) (node (lf 136355885383892) (lf 8707746001783609655338) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 88858040197222780681601030) (lf 107214598537270) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956091) (lf 864785690750468140) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990887) (lf 8707691939896383438856) (lf 1990887) (lf 1990887)) (node (lf 14093884496544365527102) (lf 8707908139066776682552) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 90068884532266470469812234) (lf 116558836432926) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 117111747322053) (lf 7527136375461634375738) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905372803301) (lf 140748494503956) (lf 136905372803301) (lf 136905372803301)) (lf 3326251))) (node (node (node (lf 2617434119) (lf 3244399) (lf 2617434119) (lf 2617434119)) (node (lf 133603213631667) (lf 13422788680) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101190349) (lf 950349690858405902) (lf 15101190349) (lf 15101190349)) (node (lf 62129856913457) (lf 6494019617145101828134) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5704425491) (lf 16107462768) (lf 5704425491) (lf 5704425491)) (node (lf 4362543159) (lf 864777998195752990) (lf 4362543159) (lf 4362543159)) (node (lf 16711950553) (lf 1062977069569114216) (lf 16711950553) (lf 16711950553)) (node (lf 17114783927) (lf 855780690384879664) (lf 17114783927) (lf 17114783927))) (node (node (lf 57727112241189) (lf 1080971125838446656) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216607263) (lf 1144016568389681198) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852564549) (lf 6567779558648170446862) (lf 7852564549) (lf 7852564549)) (node (lf 141304358969569) (lf 1098986069003108412) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 59926672416805) (lf 136350717116456) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893165191) (lf 9150593969139103825978) (lf 13893165191) (lf 13893165191)) (node (lf 7315742795) (lf 828760191729549332) (lf 7315742795) (lf 7315742795)) (lf 3211583))) (node (node (node (lf 9740205152082650513412) (lf 3506553) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4094107685) (lf 131955623329876) (lf 4094107685) (lf 4094107685)) (node (lf 1745107) (lf 950356289404665892) (lf 1745107) (lf 1745107)) (node (lf 141303419347177) (lf 1071947978161750054) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10551960965571011592206) (lf 1080971123556745246) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 136352328261800) (lf 8855446048566051340318) (lf 136352328261800) (lf 136352328261800)) (node (lf 2056395) (lf 1152999579059339272) (lf 2056395) (lf 2056395)) (node (lf 136905641107641) (lf 1153049059767681072) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 57728185999369) (lf 112161125793868) (lf 57728185999369) (lf 57728185999369)) (node (lf 1144019321196298398) (lf 1080976068271767598) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7986815079) (lf 9002803819577788989454) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 1153052359242137662) (lf 3350935) (lf 3350935))) (node (node (lf 26941189349391) (lf 12214255662) (lf 26941189349391) (lf 26941189349391)) (node (lf 15638012101) (lf 927847084676726848) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930637) (lf 1098982770468175892) (lf 68727060930637) (lf 68727060930637)) (lf 3424585)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 136351656640566) (lf 1450033) (lf 1450033)) (node (lf 12249124504285601153092) (lf 8855446073854818779212) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1080994217999302828) (lf 792723698397610020) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1679499) (lf 10603749406) (lf 1679499) (lf 1679499)) (node (lf 34638307581975) (lf 756691607138664478) (lf 34638307581975) (lf 34638307581975)) (node (lf 974919) (lf 116010288382000) (lf 974919) (lf 974919)) (node (lf 68727597867109) (lf 8707691958588081111082) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1466531) (lf 131954482479150) (lf 1466531) (lf 1466531)) (node (lf 68723839311931) (lf 9150449844055423057960) (lf 68723839311931) (lf 68723839311931)) (node (lf 193520556818520) (lf 8707628889501600137224) (lf 193520556818520) (lf 193520556818520)) (node (lf 1144052310303654074) (lf 9003074055346641010738) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 128105521160329) (lf 1144050657881211000) (lf 128105521160329) (lf 128105521160329)) (node (lf 1153027620231119024) (lf 9150449851752004452406) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66528037642281) (lf 1153051256509267982) (lf 66528037642281) (lf 66528037642281)) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 91882494649641645491191848) (lf 116561118134336) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12322920488879339913230) (lf 1004392885984198664) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140203907735759) (lf 1044925280483246116) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113260302033034) (lf 13690830883) (lf 113260302033034) (lf 113260302033034)) (node (lf 135802505322675) (lf 7084387480700872769566) (lf 135802505322675) (lf 135802505322675)) (node (lf 9076798002143725928598) (lf 127558314950716) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121147495) (lf 9003074050948594499626) (lf 8121147495) (lf 8121147495))) (node (node (lf 100616656707719) (lf 954870335869190202) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356146207) (lf 9371954890327439704108) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925315) (lf 1044909887320457224) (lf 1925315) (lf 1925315)) (node (lf 141304358985967) (lf 9003074058645175894072) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1053944578930204834) (lf 10604216350) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 125908377247941) (lf 864793391358541882) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474212521) (lf 801734195516096532) (lf 128108474212521) (lf 128108474212521)) (lf 3244337))) (node (node (node (lf 11208302727) (lf 3441009) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376418857106) (lf 123158993305676) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16175079631) (lf 140747018493966) (lf 16175079631) (lf 16175079631)) (node (lf 1657386792662138928) (lf 7010555472807673069606) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2080563207) (lf 16644333688) (lf 2080563207) (lf 2080563207)) (node (lf 4362543145) (lf 9150485867354883948574) (lf 4362543145) (lf 4362543145)) (node (lf 1007709) (lf 140753059438696) (lf 1007709) (lf 1007709)) (node (lf 66528440393833) (lf 1071953475719888944) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31338833174537) (lf 1144019866924638272) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691405471) (lf 954868679756480558) (lf 106115691405471) (lf 106115691405471)) (node (lf 16443580645) (lf 6494001589552452780046) (lf 16443580645) (lf 16443580645)) (node (lf 141303956250849) (lf 1099005860212703292) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 11879686315) (lf 100067101294636) (lf 11879686315) (lf 11879686315)) (node (lf 57729259986953) (lf 9372026955618059157562) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1098976173398310932) (lf 16040960235) (lf 16040960235)) (lf 3408193))) (node (node (node (lf 109960357789828) (lf 3375485) (lf 109960357789828) (lf 109960357789828)) (node (lf 7852204069) (lf 131956428636256) (lf 7852204069) (lf 7852204069)) (node (lf 1744981) (lf 122606552842276) (lf 1744981) (lf 1744981)) (node (lf 16175177905) (lf 1153051258119880742) (lf 16175177905) (lf 16175177905))) (node (node (lf 86441664369572064459407374) (lf 1144021519011135528) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064487979) (lf 9372026940224896368670) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389402717) (lf 74770817384456) (lf 8389402717) (lf 8389402717)) (node (lf 9445854497302812360888) (lf 9003083061446384140336) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 128104447402149) (lf 1080980471888609364) (lf 128104447402149) (lf 128104447402149)) (node (lf 11806208975238779568176) (lf 1008922871206674478) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6912794663) (lf 1153022669206519822) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 9003074065242245660740) (lf 3293449) (lf 3293449))) (node (node (lf 61026184060967) (lf 13690830894) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564270217) (lf 954868682440998976) (lf 14564270217) (lf 14564270217)) (node (lf 68726792233005) (lf 1099008059235991572) (lf 68726792233005) (lf 68726792233005)) (lf 3490125)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 3288719401) (lf 109963645616186) (lf 3288719401) (lf 3288719401)) (node (lf 1495254456089550916) (lf 1144027563506499662) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 62129856897071) (lf 6789203550022498926628) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112161729888388) (lf 13087637548) (lf 112161729888388) (lf 112161729888388)) (node (lf 93696104730989123407757334) (lf 918821190502826014) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777875) (lf 1044957720908464176) (lf 1777875) (lf 1777875)) (node (lf 8389566549) (lf 1044928579018129450) (lf 8389566549) (lf 8389566549))) (node (node (lf 125905692598437) (lf 139651063988270) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575917) (lf 8265069178910537269288) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 8707655911099364409352) (lf 876647) (lf 876647)) (node (lf 14020088513050675347516) (lf 855785088431390776) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8560118005452542083208) (lf 94568603549726) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630403) (lf 918834387863830582) (lf 1630403) (lf 1630403)) (node (lf 108807456308923179341512744) (lf 765702099425329172) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607913) (lf 12885917760) (lf 132504104607913) (lf 132504104607913)) (node (lf 13893197967) (lf 1004403881100640264) (lf 13893197967) (lf 13893197967)) (node (lf 1144046262788374758) (lf 140748494700580) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 18253725704) (lf 14227767331) (lf 18253725704) (lf 18253725704)) (node (lf 135802505322663) (lf 9150422816960100646942) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 134154579509308) (lf 8120901717) (lf 8120901717)) (node (lf 7986798647) (lf 6789203556619568693296) (lf 7986798647) (lf 7986798647))) (node (node (lf 1035927981128999074) (lf 1116999922454822970) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 34638576148511) (lf 100063880069166) (lf 34638576148511) (lf 34638576148511)) (node (lf 8929278100447367282850) (lf 1153025967338799112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204578889919) (lf 1044939574134423612) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1417261) (lf 100066832859176) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 900822188377571386) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835670185) (lf 1098971775351734292) (lf 136904835670185) (lf 136904835670185)) (lf 3408183))) (node (node (node (lf 13355835527) (lf 3539313) (lf 13355835527) (lf 13355835527)) (node (lf 3825623061) (lf 139651667968076) (lf 3825623061) (lf 3825623061)) (node (lf 16175079625) (lf 116009885581332) (lf 16175079625) (lf 16175079625)) (node (lf 16175194349) (lf 1153018272770555942) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546503) (lf 1597564) (lf 10671546503) (lf 10671546503)) (node (lf 106115288719529) (lf 9371864810638310735902) (lf 106115288719529) (lf 106115288719529)) (node (lf 679963) (lf 140753327874156) (lf 679963) (lf 679963)) (node (lf 13872496543863466033208) (lf 8707718983484380266544) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 26940786647049) (lf 1008916280780783688) (lf 26940786647049) (lf 26940786647049)) (node (lf 105015911309471) (lf 105561438289966) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906676933) (lf 6494019603950962294798) (lf 15906676933) (lf 15906676933)) (node (lf 1157564758855778496) (lf 140753326932028) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 15906218155) (lf 112161729380396) (lf 15906218155) (lf 15906218155)) (node (lf 12101532535098123534404) (lf 9371846814931498893376) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16846282987) (lf 1098979471933243412) (lf 16846282987) (lf 16846282987)) (lf 3522881))) (node (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 7852236821) (lf 136355548954736) (lf 7852236821) (lf 7852236821)) (node (lf 102762974726248130400632852) (lf 1062972118612672548) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248952497) (lf 7231916403891613597738) (lf 17248952497) (lf 17248952497))) (node (node (lf 999903581552427150) (lf 1080971124496269356) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 94905178124557991190806554) (lf 774711497971826728) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 794719) (lf 6789140484234552836104) (lf 794719) (lf 794719)) (node (lf 9445854496202495295672) (lf 8707691962986127622194) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 101716168335497) (lf 1144030866671910996) (lf 101716168335497) (lf 101716168335497)) (node (lf 1441187619047669808) (lf 1117015860944044078) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638257831) (lf 1071934784022216718) (lf 15638257831) (lf 15638257831)) (node (lf 3408145) (lf 1153051262549065832) (lf 3408145) (lf 3408145))) (node (node (lf 34637770743847) (lf 16107044910) (lf 34637770743847) (lf 34637770743847)) (node (lf 1663051) (lf 9150666030031676768320) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623227781164) (lf 6494001601647080685604) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3457359)))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 7583703087) (lf 123157785346106) (lf 7583703087) (lf 7583703087)) (node (lf 15906480325) (lf 1117009264142909524) (lf 15906480325) (lf 15906480325)) (node (lf 69826438094895) (lf 9002812838871671652388) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5301985295) (lf 12215148598) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 1144001175226794014) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777815) (lf 1099000916437008432) (lf 1777815) (lf 1777815)) (node (lf 136355885498596) (lf 140748897353770) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1026913085091496068) (lf 954870335600754742) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1564735) (lf 9150593959243499175976) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 828737102253850632) (lf 1990885) (lf 1990885)) (node (lf 14020088509751603462204) (lf 1098979471933276216) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 32438747504683) (lf 105563719991326) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336097181701) (lf 9371954895824997842998) (lf 42336097181701) (lf 42336097181701)) (node (lf 136905372803303) (lf 90163980304404) (lf 136905372803303) (lf 136905372803303)) (lf 3162411))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (node (lf 131954281685160) (lf 116561655005256) (lf 131954281685160) (lf 131954281685160)) (node (lf 131405532717199) (lf 1044957718224109576) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144045712696983758) (lf 1153049058962374692) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 18254004232) (lf 15033720928) (lf 18254004232) (lf 18254004232)) (node (lf 9076626847213796245654) (lf 7527136360068471586846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 17180647484) (lf 15101272277) (lf 15101272277)) (node (lf 16712130743) (lf 8707691961886615994416) (lf 16712130743) (lf 16712130743))) (node (node (lf 1384489) (lf 900827140743299136) (lf 1384489) (lf 1384489)) (node (lf 69823216705567) (lf 1008908577555300398) (lf 69823216705567) (lf 69823216705567)) (node (lf 7047258181) (lf 1153055654153191432) (lf 7047258181) (lf 7047258181)) (node (lf 9445881521099197104318) (lf 140750239547452) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 33538124898341) (lf 112161460944936) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893181639) (lf 9371864826031473524794) (lf 13893181639) (lf 13893181639)) (node (lf 9150634525732254580904) (lf 96761050169364) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 7852236851) (lf 136353267253326) (lf 7852236851) (lf 7852236851)) (node (lf 131956429406408) (lf 129756532932628) (lf 131956429406408) (lf 131956429406408)) (node (lf 132507192074417) (lf 855775192826740774) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3959676955) (lf 107212987285534) (lf 3959676955) (lf 3959676955)) (node (lf 105565532897448) (lf 9371873817837565493278) (lf 105565532897448) (lf 105565532897448)) (node (lf 104576584825608356753915930) (lf 6272532570977943535624) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956299961) (lf 8707746005082144538672) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 57727112224777) (lf 1144024269602144328) (lf 57727112224777) (lf 57727112224777)) (node (lf 864796144299327646) (lf 1117002666804314158) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369543845) (lf 1153014972625010702) (lf 15369543845) (lf 15369543845)) (node (lf 3162371) (lf 1153029269497610302) (lf 3162371) (lf 3162371))) (node (node (lf 15906218149) (lf 131952938975276) (lf 15906218149) (lf 15906218149)) (node (lf 15638012103) (lf 918839885421969472) (lf 15638012103) (lf 15638012103)) (node (lf 15772246187) (lf 129749620326420) (lf 15772246187) (lf 15772246187)) (lf 3227973))) (node (node (node (lf 5033517067) (lf 3383707) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 139654620758136) (lf 1499191) (lf 1499191)) (node (lf 134154714497220) (lf 1062965521677123622) (lf 134154714497220) (lf 134154714497220)) (node (lf 16846332147) (lf 9002803834970951778346) (lf 16846332147) (lf 16846332147))) (node (node (lf 15033958558) (lf 107214597963822) (lf 15033958558) (lf 15033958558)) (node (lf 138001260109995) (lf 1008898681950552104) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 1153011673687425032) (lf 1843423) (lf 1843423)) (node (lf 8389615675) (lf 1044932977064640562) (lf 8389615675) (lf 8389615675))) (node (node (lf 97318121808009) (lf 123158389555296) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197744825) (lf 131949717749806) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781927) (lf 9002866869972572291086) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 1153055660864077932) (lf 3359007) (lf 3359007))) (node (node (lf 61027123585067) (lf 102266795671606) (lf 61027123585067) (lf 61027123585067)) (node (lf 7181295691) (lf 9372062987713613070400) (lf 7181295691) (lf 7181295691)) (node (lf 132507057823917) (lf 8560036937906308562980) (lf 132507057823917) (lf 132507057823917)) (lf 3391829))))) (node (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 61027123585039) (lf 116560447045686) (lf 61027123585039) (lf 61027123585039)) (node (lf 8634004080183119200394) (lf 1117002667073142856) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855504637150434525356) (lf 8707628904894762926116) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508519) (lf 7600815249972386922526) (lf 65424767508519) (lf 65424767508519)) (node (lf 680007) (lf 116009885728810) (lf 680007) (lf 680007)) (node (lf 2007157) (lf 9002812842170206535722) (lf 2007157) (lf 2007157))) (node (node (lf 1351843) (lf 109964249595950) (lf 1351843) (lf 1351843)) (node (lf 1126004372998078634) (lf 7822284270745919422504) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401457348696) (lf 6494019600652427411464) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114816699) (lf 8707718984583891894322) (lf 17114816699) (lf 17114816699))) (node (node (lf 101716705222793) (lf 1144046259834699888) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197695665) (lf 8264979114614571089974) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500755017) (lf 9003056021156922195982) (lf 66527500755017) (lf 66527500755017)) (lf 3522847))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446953) (lf 109964048269376) (lf 62126769446953) (lf 62126769446953)) (node (lf 12322920488879339946054) (lf 9372063005305799114848) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507192090831) (lf 9002839860469435924516) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 86871016292486) (lf 12886237248) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802102669479) (lf 9150404802561591132190) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023647) (lf 1062972119954849848) (lf 2023647) (lf 2023647)) (node (lf 2023543) (lf 1153029268155433002) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120685952419553314) (lf 1144021519950659638) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356211759) (lf 8264979109117012951084) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892547) (lf 8781478916191355863048) (lf 1892547) (lf 1892547)) (node (lf 14093884494345342271550) (lf 8781695115361749106744) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 102815948431499) (lf 123155906297886) (lf 102815948431499) (lf 102815948431499)) (node (lf 125908377215173) (lf 8265006138411358617658) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789388457) (lf 801731996492808212) (lf 132506789388457) (lf 132506789388457)) (lf 3359023))) (node (node (node (lf 4765048839) (lf 3342703) (lf 4765048839) (lf 4765048839)) (node (lf 837769598262853778) (lf 139651399532616) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16174932173) (lf 950357387439915022) (lf 16174932173) (lf 16174932173)) (node (lf 62129722695729) (lf 765703200144965670) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5704425477) (lf 16107044931) (lf 5704425477) (lf 5704425477)) (node (lf 3825655849) (lf 9371810767442782191646) (lf 3825655849) (lf 3825655849)) (node (lf 16711885001) (lf 1062977070374420584) (lf 16711885001) (lf 16711885001)) (node (lf 16577781943) (lf 882802288551755824) (lf 16577781943) (lf 16577781943))) (node (node (lf 31339370061863) (lf 1116999922857476160) (lf 31339370061863) (lf 31339370061863)) (node (lf 96111964126363120197550110) (lf 900825483422728238) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7852564517) (lf 738668408241160206) (lf 7852564517) (lf 7852564517)) (node (lf 141304358969537) (lf 140750642249788) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 59927477755949) (lf 11275305000) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486430125394151096454) (lf 1008908579434659898) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 97860561813524) (lf 7315742763) (lf 7315742763)) (lf 3244351))) (node (node (node (lf 110512261111943) (lf 3539321) (lf 110512261111943) (lf 110512261111943)) (node (lf 4094107669) (lf 136353669906516) (lf 4094107669) (lf 4094107669)) (node (lf 1728707) (lf 1004399484933111844) (lf 1728707) (lf 1728707)) (node (lf 16175177961) (lf 140748628918310) (lf 16175177961) (lf 16175177961))) (node (node (lf 10551960982613777399830) (lf 89620801880094) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1531963) (lf 9150593953745941037086) (lf 1531963) (lf 1531963)) (node (lf 137453853360330) (lf 738665108095533064) (lf 137453853360330) (lf 137453853360330)) (node (lf 141303956185273) (lf 8781713125362212110384) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 97318121824421) (lf 112163273277516) (lf 97318121824421) (lf 97318121824421)) (node (lf 1581121) (lf 1008919572671741998) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1153018271159943182) (lf 7047274535) (lf 7047274535)) (node (lf 3514795) (lf 1153055657777070142) (lf 3514795) (lf 3514795))) (node (node (lf 61026184060971) (lf 12482723886) (lf 61026184060971) (lf 61026184060971)) (node (lf 13490495625) (lf 9371873836529263165504) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930605) (lf 140750239547412) (lf 68727060930605) (lf 68727060930605)) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 35737416622125) (lf 12214829110) (lf 35737416622125) (lf 35737416622125)) (node (lf 1495245658989871172) (lf 1008918475039309900) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 1957999) (lf 8560081973902582349860) (lf 1957999) (lf 1957999))) (node (node (lf 1417349) (lf 13087522846) (lf 1417349) (lf 1417349)) (node (lf 93694038668630720082395158) (lf 819741997224280094) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 581655) (lf 122607358148656) (lf 581655) (lf 581655)) (node (lf 68727597867093) (lf 9002839863767970807850) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6778363941) (lf 136352529055790) (lf 6778363941) (lf 6778363941)) (node (lf 4094124077) (lf 9371810772940340330536) (lf 4094124077) (lf 4094124077)) (node (lf 1843417) (lf 6789194527430081380360) (lf 1843417) (lf 1843417)) (node (lf 68727732084845) (lf 1153051258925187122) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6789194545579406164104) (lf 139648916504700) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 565315) (lf 864791192335286326) (lf 565315) (lf 565315)) (node (lf 66527500509225) (lf 1153052356020912142) (lf 66527500509225) (lf 66527500509225)) (lf 3309861))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 106114751766697) (lf 123158187999296) (lf 106114751766697) (lf 106114751766697)) (node (lf 100949364644899552838074382) (lf 950356287525617672) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485263) (lf 1062939679261163556) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113260302033030) (lf 13690830915) (lf 113260302033030) (lf 113260302033030)) (node (lf 100617327796375) (lf 7822257243650597011486) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 129756532932668) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 1153051258388316202) (lf 8121147447) (lf 8121147447))) (node (node (lf 127005875314855) (lf 1008908582051905594) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823350956079) (lf 837769590141796398) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925283) (lf 1062924286098374664) (lf 1925283) (lf 1925283)) (node (lf 141304358985919) (lf 1153051259327840312) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1053936882281627786) (lf 139648580960286) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8412670172896167502018) (lf 9371810782835944980538) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136905372803273) (lf 828755793682972692) (lf 136905372803273) (lf 136905372803273)) (lf 3326257))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 131955086458956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101173961) (lf 140751649488910) (lf 15101173961) (lf 15101173961)) (node (lf 1657386792527921200) (lf 8560081975002093977638) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 3691241495) (lf 16643981379) (lf 3691241495) (lf 3691241495)) (node (lf 8120705081) (lf 9371846796239801221150) (lf 8120705081) (lf 8120705081)) (node (lf 761883) (lf 1099008065611399276) (lf 761883) (lf 761883)) (node (lf 66528306077753) (lf 1098975073886765104) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57728185999399) (lf 1144021520621748288) (lf 57728185999399) (lf 57728185999399)) (node (lf 140200686117051) (lf 1008911876090232878) (lf 140200686117051) (lf 140200686117051)) (node (lf 15638241477) (lf 747675607495917582) (lf 15638241477) (lf 15638241477)) (node (lf 141303956250817) (lf 140753058463804) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 130304007577771) (lf 102266124582956) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745221) (lf 1116994970491748410) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846266603) (lf 140749434142740) (lf 16846266603) (lf 16846266603)) (lf 3440961))) (node (node (node (lf 900812293645844612) (lf 3391869) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852204053) (lf 136354475212896) (lf 7852204053) (lf 7852204053)) (node (lf 64327135043605) (lf 1044951123033391140) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952553) (lf 6789194546121779052586) (lf 17248952553) (lf 17248952553))) (node (node (lf 10671546511) (lf 107213926809644) (lf 10671546511) (lf 10671546511)) (node (lf 34638576115755) (lf 1116979577328959518) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 6125057697579801018376) (lf 6241820749) (lf 6241820749)) (node (lf 9445854497302812229816) (lf 1153052358302613552) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101716705222823) (lf 1117009268907638868) (lf 101716705222823) (lf 101716705222823)) (node (lf 11806208975238779568176) (lf 1117009263874179118) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040927463) (lf 882783596854083598) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 1153051260133146692) (lf 3326217) (lf 3326217))) (node (node (lf 34637904994319) (lf 13825065006) (lf 34637904994319) (lf 34637904994319)) (node (lf 15638012041) (lf 8855446067257749012544) (lf 15638012041) (lf 15638012041)) (node (lf 110016824881924623630630956) (lf 140753326931988) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359055)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 62125695688745) (lf 112162668904506) (lf 62125695688745) (lf 62125695688745)) (node (lf 13758980293) (lf 9150593983432754987092) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574799) (lf 801730897652367396) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1171471) (lf 1335342) (lf 1171471) (lf 1171471)) (node (lf 105015777091763) (lf 1008893184392413214) (lf 105015777091763) (lf 105015777091763)) (node (lf 1827033) (lf 1062965522348212272) (lf 1827033) (lf 1827033)) (node (lf 136905641320661) (lf 1062942977796046890) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 774711505958748292) (lf 837769597188259894) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8389140541) (lf 8265096200508301541416) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 1153018270757289992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675216444) (lf 1044936275599523896) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8560118009301034123400) (lf 10603577374) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1663171) (lf 9371900852629469298742) (lf 1663171) (lf 1663171)) (node (lf 108807751456828358694338600) (lf 792723697592205332) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227943))) (node (node (node (lf 1351813) (lf 3178861) (lf 1351813) (lf 1351813)) (node (lf 105564995944616) (lf 139650862661696) (lf 105564995944616) (lf 105564995944616)) (node (lf 16040714439) (lf 116007604027400) (lf 16040714439) (lf 16040714439)) (node (lf 1080995317913796814) (lf 1153025969217847332) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 149536802717704) (lf 14227767363) (lf 149536802717704) (lf 149536802717704)) (node (lf 7010591510958326464662) (lf 837756400431480862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 134155384815676) (lf 6510288969) (lf 6510288969)) (node (lf 16712130803) (lf 9002812845468741419056) (lf 16712130803) (lf 16712130803))) (node (node (lf 1035920284480454790) (lf 102265521143866) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 69823216705591) (lf 1144014369366392878) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 1153049057083326472) (lf 1876069) (lf 1876069)) (node (lf 140204578824383) (lf 1062953972912341052) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 26941055131685) (lf 102265856147496) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172895966150788) (lf 8265060181606887161914) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9150666052579048063176) (lf 140748897206292) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424567))) (node (node (node (lf 11208417415) (lf 3359091) (lf 11208417415) (lf 11208417415)) (node (lf 7852204083) (lf 116562057658446) (lf 7852204083) (lf 7852204083)) (node (lf 123159128408264) (lf 116010288283668) (lf 123159128408264) (lf 123159128408264)) (node (lf 132507192107185) (lf 801731997163995174) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282224791) (lf 17046986878) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184567) (lf 8265069173412979130398) (lf 136902151184567) (lf 136902151184567)) (node (lf 1007691) (lf 140753461993582) (lf 1007691) (lf 1007691)) (node (lf 13872496542763149099064) (lf 8781505959779352690736) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 57727649128485) (lf 1080973874818842696) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200551866551) (lf 1144019866924613678) (lf 140200551866551) (lf 140200551866551)) (node (lf 15906676901) (lf 765690006005432334) (lf 15906676901) (lf 15906676901)) (node (lf 1157564758318907584) (lf 1099009158747635772) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 11879686309) (lf 113261241024556) (lf 11879686309) (lf 11879686309)) (node (lf 12101460469257547055112) (lf 8265060184905422045248) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040943819) (lf 140749836845076) (lf 16040943819) (lf 16040943819)) (lf 3547567))) (node (node (node (lf 2885804043) (lf 3506557) (lf 2885804043) (lf 2885804043)) (node (lf 7852040213) (lf 16107143280) (lf 7852040213) (lf 7852040213)) (node (lf 1098997070630109380) (lf 140751649669156) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445818464107210014896) (lf 8560081977201117233194) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1581215) (lf 1116999921515298860) (lf 1581215) (lf 1581215)) (node (lf 105015911276715) (lf 864783491727212584) (lf 105015911276715) (lf 105015911276715)) (node (lf 778319) (lf 738665109706276872) (lf 778319) (lf 778319)) (node (lf 2056315) (lf 9002839868166017318962) (lf 2056315) (lf 2056315))) (node (node (lf 128105521160359) (lf 1080987068958376032) (lf 128105521160359) (lf 128105521160359)) (node (lf 1441187618913452080) (lf 123153624596526) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16577847527) (lf 1098956382189092878) (lf 16577847527) (lf 16577847527)) (node (lf 3457297) (lf 1153052362060709992) (lf 3457297) (lf 3457297))) (node (node (lf 25841409253391) (lf 16643981358) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302231115) (lf 1080969472007602240) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873069) (lf 6567788577942053109796) (lf 132507057873069) (lf 132507057873069)) (lf 3490127)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 3288703017) (lf 131953878499386) (lf 3288703017) (lf 3288703017)) (node (lf 1679557) (lf 9150666047623862812768) (lf 1679557) (lf 1679557)) (node (lf 110621361578709332567834702) (lf 1153019372147982372) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 43433863667727) (lf 12214362166) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015777091751) (lf 6863008537417445982238) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728711) (lf 140751649767472) (lf 1728711) (lf 1728711)) (node (lf 136355885498580) (lf 8707718980185845383210) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1026915284114751620) (lf 1008906383028650038) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356244535) (lf 1008898683830009896) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876163) (lf 7010591485112017682440) (lf 1876163) (lf 1876163)) (node (lf 2089087) (lf 140749836877880) (lf 2089087) (lf 2089087))) (node (node (lf 90067113590792198824411146) (lf 109961766567966) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681079912863791333380) (lf 9372062982216054931510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 1044925280483049492) (lf 136904835915977) (lf 136904835915977)) (lf 3195179))) (node (node (node (lf 1006706695) (lf 3342701) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 140751649439752) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 1153051257985663012) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 7600923336363444011038) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 17181696060) (lf 14564368585) (lf 14564368585)) (node (lf 17114783987) (lf 8781478938181588418608) (lf 17114783987) (lf 17114783987))) (node (node (lf 26940786663461) (lf 918841539252813888) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638307647519) (lf 1080966172666970158) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047258149) (lf 78069352267790) (lf 7047258149) (lf 7047258149)) (node (lf 9445881518900173848766) (lf 1044942872669356092) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 59926403964965) (lf 113260972589096) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503794375) (lf 8265096210403906191418) (lf 15503794375) (lf 15503794375)) (node (lf 9150666052579047833768) (lf 1062946276330831892) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391803))) (node (node (node (lf 4899020807) (lf 3408249) (lf 4899020807) (lf 4899020807)) (node (lf 3422855189) (lf 13825441870) (lf 3422855189) (lf 3422855189)) (node (lf 131956429390024) (lf 17181597716) (lf 131956429390024) (lf 131956429390024)) (node (lf 17248952559) (lf 882796790993616934) (lf 17248952559) (lf 17248952559))) (node (node (lf 1302559) (lf 878304192522305566) (lf 1302559) (lf 1302559)) (node (lf 136352328261814) (lf 8265096195010743402526) (lf 136352328261814) (lf 136352328261814)) (node (lf 2056415) (lf 6493893499862860808200) (lf 2056415) (lf 2056415)) (node (lf 141303956283625) (lf 9002893910262034235440) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31339370061833) (lf 1008918479804039244) (lf 31339370061833) (lf 31339370061833)) (node (lf 1144019871287689398) (lf 1144024264971190318) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 9003074085041038983332) (lf 792711603769704462) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227907) (lf 1153049060707205182) (lf 3227907) (lf 3227907))) (node (node (lf 1062946280693907620) (lf 136350985551916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13490512009) (lf 9371864829330008408128) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234301610) (lf 130849266171924) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293509))) (node (node (node (lf 1171595) (lf 3408255) (lf 1171595) (lf 1171595)) (node (lf 34638441930803) (lf 17046683772) (lf 34638441930803) (lf 34638441930803)) (node (lf 729171) (lf 1098994318696153126) (lf 729171) (lf 729171)) (node (lf 16443662515) (lf 1153018273038991402) (lf 16443662515) (lf 16443662515))) (node (node (lf 303139) (lf 102265520603182) (lf 303139) (lf 303139)) (node (lf 104466155454634) (lf 1080956277062221864) (lf 104466155454634) (lf 104466155454634)) (node (lf 1827023) (lf 6494001586253917896712) (lf 1827023) (lf 1827023)) (node (lf 8523833459) (lf 1062947375842558002) (lf 8523833459) (lf 8523833459))) (node (node (lf 128104984289445) (lf 1144037463741677664) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953575601) (lf 1144050653250650158) (lf 12953575601) (lf 12953575601)) (node (lf 15503777959) (lf 1153025967741452302) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 1153055660998295662) (lf 3408159) (lf 3408159))) (node (node (lf 61026049810447) (lf 105565330604086) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 1144019866925105216) (lf 13893214411) (lf 13893214411)) (node (lf 132507057627309) (lf 1153012775078117412) (lf 132507057627309) (lf 132507057627309)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p30044 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x438e21d80aca1c341841b947fd88ea1ff440188711042217c43f88770da21c8486fc6410e2543762cd885ea0df13d425c84ed20dd3f862328fe0a1b70a4c3dac2f10f6a1efe43887bea1b311841cd8470a1af00c404a47b390fa1eca42ed08b10b9201e43e88070925435635f86c30a69434e84b8374a1a3136c84347d58fae1f5240fcf89103e208443290cf8d261b52866c21906e9432e44187f590a21fd2864c6910da93e2e35782c91f15431e391908d0a113f667ec8302a18b162c2f28f48a13f13e41a2909ea15712341ec4507896e141a3bec7cb0fa621f4410877d103e42ac07347878fae1e1a861c2731c3d1ede43187b6a18317947be50bf8d761adc29a5065a0ca039a85ec7cb0fa621f4410877d103e039c2678508a10b0cac8429088a0c3418443d509da13a1df285dc7050e0614d284ac4690e061a123c2c785212a0dca85cc1ff1d9942de280870706b21d0223dc46508f511de1d28476a16b1f4c83480e8a167119423b50b19042207a857c0d500e70f04256407180e2001c039506d8b4a41b280dc56f0a96406a856c4dd0852203c43887f0a157121428450a984823c12853c21b06e9429637e830d0e2d428e1208efaa14318943148534a0f70c5c83d509f8c321c9283ac4f920e9427643e8816a1370c4438b50758a12205c43e877d10f641d23ddc7d70f7542667c48371212f207c84ac8210fa5424e18b905ea123131c2d786f2a11f1be47c49087211b205c845c87d10f5422627c86b306561c8a843c4f90d660d0c391508590f621f43e58370a107037437e84fb019e090419a82f10f7e21c43bf80e6a1033ea438b507f90e221ba83ec4fb06460374073427b848209ea83dc71720f33ea47c447ff90c61ffa83bc4f90df2417c391886f10e221fa83ac0e709221c8a839c7070d7214043a3834f0e7541c62b78738a0df1c5c2848fa99f5221ba836c6b90a02167429a87050c4a1ce2835c4650d323ec429a506990421e12833c81f10422192832c37120c71df4830c87d0f95417e37c8716a0bb13043774111805e044282dc4bf08f14166040860c8afb15fc2be84aca0af176431a50558e0e414e362873a8deb04242bf86f4a0a314bc291804d026d413e2e9808103aa06c281ec2830ad240f280bc575202d413626384ac9fc715ec2ec8fe30275412e2e981aca09314ac30250478b9207fc03b81a2a08b15d40b99002a0870144256504180ee07dc0d1503f8d7a131c2da86f0a07b03fc0a08203024d40ee04281aea073062411e5037821a19fc1255035821a1a0c12547df902a1f7a819c7930f1140c6086851d0495106e20d84e6a05f159c2cb502d839a02040d5502b8b8e17ca811c64120454036320900ca0530f04011419f83ca01dc0cf5027821a148c295813b0026093a812c10d0022006409d8525049d408e2e185ee833f03fc0db819ea04318fc301501f8a9a19fc371869ca03b15342dd501b8ca216ea80cc63f04791bd602c81388ddb1bb424d86f49063216c418501780a604ea80ac7a10ec23f5a3aec75d0009404e2b190118c8a164a807c5db09cd0ede1c98423076d15161c7854508de0e8a806c5c30ac6403208ec107023940362f7900b8a2e20dc4348824823b154408e5009820e0472803c393076d40162b785baa007014c09b5001826604d40088523036520fe2ad8119820e04623b2c765107d1e4e4348792822f041c08b4fed83a23fb208bc1b5022d3ffe083803b0aba04723cbc1070ab600dc08e47618ec21e5a21fc39500aa10fc2bc83c69ffb171c0d04ffb8c063fe62e785d109cd3fde116879310d21eaa098c535004604c429a80230d8e3fd606c82be823f041c01b811e9fe7041c2ad867f023e002c1254ff18cfe1a727f7c7950f3f21ac3cf4fe582ce041c7f7811b0a32146c7f24fef800e002409b8523035d3fb60838117806e045a7f5c5d3035d19ae3358604964b041c08f4af5964a08d457a4fe9872600ec2ae83b2876b0e4c01d855d07693f9e083855102311e76434879c9fcb04dc7f1c011035d3f8625f847a8fbb216c3ee4fdf820e045a7eec1070076157408d4fdb90761e3642d878c90531d8441485169fb30214306c5d9035d1826304851b0c193f5e081804303ee04a27eac773015f21f43be40ad815a00440574fcf9f9e3de27e9cfd31b3e09d47164fd384e609dc6ed4fd18082159c0944fcf9efa19047bf4fcd8112139a7e5c67f0a9a1a6a3f3c5cd0c79170642887e68b7f170428c85be9f9319d411e4fc7845608644fa4fc589fa119425e84ac9f87052c09f8cf89f83176431b4fbf8bb606ba7decfb10c653eee1828fb98e161c2429a4fb7820e157408f4fb58e621d627d9c0991f593ec62eb85d509cd3ebe20184e70baa11027d6c997013a268a7d5c8190b3721c43fe45998b36144c2cc4fa990e22062207c3f7081d3e9e20284408fef041c08481948e571404256872b09cd1cd628084ad0e6a139a3b3c7670fed122e248848b0e453e96383873c9f471c1c341824c8c7717640d946398c76148c31c4fa18d8a0d827cfc4fb01ba1c040748f9d8e463e6e3c2882111093e660d785db1f2f17742734f958b8e17ba7c9c5630b92188a7c8c0d101e93e3e2a685b69f1b0b3c18483709f1709041494f8989ea12c427485089f0f28cc1628a0c9f0b033c0734f838106139a7c0c0ff0221) (ReplayFast.packedGroup 6 0x467619a8f8aa33717343035199809a06428cbc56f0c6d465601c83b2a327445c3895167a2ce220a408c07f012917162e28810a323104c8c7c4d70e25463606b86c506b60aea8c5c12f0d8e16028c4c6bd0de5461e01a806ca30b1b141ad8740a26f037489b5183809201b28c0c09b1f6d45fe1ac917d8e0e1cea8a3c707228d45ee3fa878280e70144039517984e638fa8bbc6190e4945d637c8720a2e7124436a517189ae1c828b7c4db0e4545b67c18094a1a302bc8458f85a1a23e128b5c5c30a7216542f89169905620ba8b3c7f50855459637c86ab0e41458e17e84e6a2c302641a280eb1f361c8a8a7c5250d351836042860c8fe71e043f98fb6a10f0d0c8a79086a2bf00c404a801100d94576380915b8d561c8a21ecfb1087a101a8acc39b2291455e35590c6a2ab0eec2145153901e20ba8a8c40109cd3f4606c8fd0a29f22148a6d06901d5452e37c8712a29313a43478fab9f123eac23847b38f663e2a8a3c739228b10cc2735143885a432c392447388e6166c40c85088ecf1d9c429514181a2008a89fc31d227b1aac89dc6f90e4544e62f2864aa0d7131c2da906b07e51a962ac83b28d3f1a9428e869ea26f1c0419a8f9ca26b136421451338a7e3e02898c4e90d1e448e2848fab08e9446e06880c2a21b3ec431b48118ec6204285ec6c50e7542be2a783b29feb04b47fa43d58da212341ea507b815e205c286506d87ee109a835c4a90de1412e30c83410e4d410637c909ea047153c1d750018d7a1bc27fec03508f13f8e06c804f809e12b27e8c0d300453f0e34b906a9f6f13dc8914faf89da41ea7cfc4f521791df627a877c9f33042c7cc487d81ba4432438c74320d921ae27f8fae90d300dc7db4863867a3e7a430c275223504462a4811090b7140c85748598216400242bc53920452146085904a908f0404820484182163f8a41cc1491f8520d60a88fd09043040c7fe40e989f603a2092c1010249143627a850c8253040409441278202049a0d1c1030345069608181a48343040c0d0439f871e0e7a1d0c38f07410e8e1c783a2885313dc214447588c211d2238c46108e1142e27a850a8e4713e439140ed89f603b2072c4fb01c903ae27d80ea8e4b13e4392472189f21c82394c4f90e5110be27b842e885b13dc216442789ee109a215c4f708552036410880c8ef320843bc47e990421fa2002c85b0009203e435880e8fb721ac3ed478b90d61e2a415c86b10711dde42887768ebf218c3af482790c621823d8c8630f61202643888088fd721c43f5481390fa204a405c87d10151ef643e87bc8f4f21f43d347c98f92211a40ac7c910691f863e487e08ee320543b8476d902a1db228bc8690a2d1d76434875c904b21a4420467990b219e2409c8570cf1145e4128516902320ac28b480f904e145a26ec81109b9203640984dc9017203426e4809901e1372249c80b09251d7e4048492800b1d7c00250f58e02037487a512f8ace04ae080812a8a0f13d4283512d819e039e27d80e6a2570bdc0d6852b0356006412650718cfe030414d824a88ef12fc23b472789f21c9a82dc50120e11516232905a805b00b42a250178212405a823c103208d40ee085903aa07f0b6481f50038212400a82cc10b20b144a62bd8fc09f7f042c7df4fa58a023e927d3c4ff1f4d3e8e0868fa28c77042c31d43af87260eba342c4690d09030e23580c28237041c08d4139821204e209dc109027506ae08581aa826f042409b4135821204d2099c109026511f6232847c88f3119423c4407872e101a1d8c39307610ece1c983b2878f0e541e341b3821606ca0d6c10b035906c608581b0835f042c0d7444189fe11023a0c5010e811ce628087388e7b140439e424d821a0932127c10d049d092e086824a848f04341234249821a092239dc5010e751cfe280873ea24f0d5487950958d7e4252827c10b209d411608490449fcb072c7f24f918a063e4207ac50301e93c86796846f1e4144961df84aca247039426c8428a24316bc375485d90ba1b5288fc03100d541c63619070a23b13fc1de84aca23709bc13b8e20a2331efc3bf43e187c212b23f6c8210fd9445e3eb8876a22b048c733450989ea1422889d06106e944463e583728fcb218c3f2487b90fa13e443d8722a21f1c0427c83370d661c8a83ad075090a120c7ce510d89721c0419e9074a0a7140c1ad905288e71184239510b80c6345a873c4fb21cd442635c86eea20f1e043db82948ec7001440a87628c1b042c3064f8589f60d0c7c250558a024152882c16519f9200e27d833f1f091f5e41088028ef71f5c3bd47ef90fa1fba881c4f90d56440a7f5c10b1fd5440e30c864d0e4e44068458848a1ff1bac84a906c88ef119423b50fd9046394e3ea8376909f21444274d4d9c8a35340ff8e529fb31b147ec90b6a1f71f2c1ba50f982460a523d4c8510f51419627d906490df1b5415cc2b910dd42d627d8219013242d41b94f8d9f1a43b487bd07f0f993f6638383571fb243ca87ac33d1f3b13e47ce50f38a06035c07a50f187fe139a877c30d0dfa1a44837481f8972207a863c4f509da1be486347fd89e21ff215cc87110bd0ade15b84ab05711ff637c86ab08c212d434787fca1db1bf4348909aa15742ac3684f9d9f3a039a875c4610d1e11d2874c30d06e141561ab9054a1cf039c872d06306e9)) (q (ReplayFast.packedGroup 6 0x3d6c40d8311104e1b5435386af172e1cec3838b8480f30b6c03c8a66a1071acc863480d8622420a03cc7b505b60b5403c869f141a29ec34a837b071203dc4d5908f14fa1c1c8f6873b0d7e092c0098019135620344fb4d7d89d2448a03cc2db05aa0b0c50680f700f1233e1208ab48f6b03ec16d87b514dd232e8ee839e8e37037418886fd0e351ed607d82db05aa298c504869301ee269c1498a1d0d3e0dec1c487b514e61c1c8f6873b0d7e092c0098019134e27cc406c0a7067e35f23e1ca0f0482288a3dcc43b08b51ede1fb842a8f6b0d0c7b342938526031c8d047b181aa450238dc241066a1ed414946b5896a12ec51e45c58bca1bf438c4293819e467213dc40709cd09e6120833506223bea063d0690f7101e62309231119e232c51089ab14f6090406e833509f613c434a86fd06220bc43e087c30f7a1ec43db9069101a21b413d8279051e0a4c076871b018e031435886b500f2010c2a185c4a48b1a4437e831120dd490e276886ea4831c143a0523f8bda1c6291ec6af0d562e82437c69110dd48ee0db81c503863a5a91cc1bd037e3b2a91bc55b164948be25c922ea46b13342845233a11a1422918c0cf135548be25a8a6287bb0fac1ee84ac8ae315cc2b884aca45b040c0db8110a18706f40e18e7e9e273c4c91690c31e0948b612e82611c693c4e7218f131eb53d5e21d8f5690f721ec284522b8aae077459252298a12206c41390c8a22f445c82f4d7d813235f242ec6910df221743914b978d561abc5cb486590ca1b52913c6ab0d5e2842912c6ab0d5e2e72911c3011f7e0bfa910c1d51fd53c4e12c8f12a43f06a429a47bb8f76221a7c5c3371f1509ee188827aa43b1a4c3488a6890df21bc876521b8eca17c290cc2d70d7a482a43dc87b102d485e34786d4a42b41fc3bf5213848a1a8a908c6190e4d483e10e86190c9948362da845e8993274407d84c8a41302040d751e3a1a2205a884c04d223d27761258019001602524e9c39709cd13268f189d3099227644ed89e113be278c274868f0d561be44ebcf8920de206440d859b104e11d413386d48993274407b84c922120d4436289dd132a1d2c82a873f139e18b44eb89cb015a026c19c8d7ea36b0b5411a838ca21303dc4ec89db132a27340678f89236a205a4e9c9d101ee478c26489d913b627844ee899509d21d3c88489e3211e27347c491f705ae1af441189cf24161dec1a589d3071a272c1068235013226c4902c063017544263a784e90d7248249029109139a131c1a889d30e7e141c307862d102e275c3f783bb013610b2904c0af102e4822905c74f212147be1a291eea41313a428451f18c5a1cfa264c9d101f613228dac0af23fa272a264c4c913b51ff610e8099017513263fe91b50992274407b89d913c226542748f89102e2064845907f23e241cc4e792078d2a426a902d08f2342278c83989cea40715bc85d51b58ffa478c4e880f724061b2c4e989d913c226548ac858b09d23e24347913113aa205c40c881b015e1fbc845907f104e1b5c8f586d113c612448da89d707fe481487689cea40b140438384e70d3e099c65a520393a203dc4ec89e1132a277c7c48817015e422c8f89109912a224c3a386b920e6273c8d089cd06a20b5c39d873f2212480637987050e0615bc2a68534a3ff0cec8bb51fd867e47be04c80eaa3c342ec39c512d866a037440b80af2259477e2ee8089035d1ff64ed89d109ea478c8ef91ef098e47844ec89e113c6277c34786f90ffa1aac8378267103d47e634891eaa3c3274407b849d093627644f089951f12205c05787a723c20d4415f81211396026410e91f9139e03748fdc33901d147868f089d0a3f31c1c18187410336183c1044f858f721edc834888191023e128fbc0dd067a1c0483a51f58d561b528f9c5a30b5a14d28f7d1ef13b144263a39108a3df27844e891e323be276c7c491e301ee265440b908b23de47c64f19041139547be27886951f12206483f909b139e47841a5859b08ea205c3f780af0c7e1b14839870713be1a7c3a083030c1e47bc8f880e50192124415f881f2252099c65a911ca3e3136426d842b0e26275c2f2844313a9478627886951f12206483f909b139e273484791e113c641cc4ef509b8dfa426a8f0c2c923c147be04c89caa3db1c1c18051eb8df21aac38986d10c821c828f4c5b50de5479e04d80e4a3cb0d4485d873aa3c7276425889daa3bf27648ef8389070a1b2c34f869305863bc411489b105aa276c8f0cf891036209c36a86af1399477e8ef89df0c7e18241c4838505b626c41148eeb13c217944ea51df93be0b6c4d88389070a08a476880911b863f7c1388e12a3bb1f843c851db8b621bb28ecc6310c5e14d28ebc555076544de0679136a3ab026c8aa50dd88e2437436851d38ebe22028d1d1a301c93e3e2a68f8f23a3149434e51cf8ab20eba8e6c7452211219643291cba16214228e4c67d0d39471e3838740a38b0b2436a51c389ae104a8c7c5e5231e10328e0c877237f42c428551bd8c5a1ce28ddc039076146e61dd906c88e713a4258839b08e546de029813aa36b0eec8c051b386ae1d02855c0630b1e42aa8d8c7430d721bca8d7d09d0a1146b635c8738a3571acc89d51a98b5614d28d3c55d200d46963fa881ca347123c21451a1866a0374896519f885a10ac24784d901c9) (ReplayFast.packedGroup 6 0xdc483287cd09b64d1e83f9345862e1a4438b5113865e444c89e53438132086c19683750fa21ddc05c533f8c364cfc3b3864aa683186c99f876722714cfe30d87b6a67b43dc1b94009800e002405350e581320cb487280eaa677089411089b0a6730fdc04d80e5266f45ec2145335a1ee0dda8e1c4cd23854cce34893318bca1c52997c5111da14cb62888f54a65702bc84580e909b6456a86ec5111e3d3c1e25d84ef07361a4c86e42b98da20ae43894d5b9c2248e473c4bed8d221a4c5f64d499ae635240de8d5a9d0b3a1474f8f0705da3cda742d32b1d2e0ba4742532b85de0bac77f4e8d9d1a1b3c75653298362146c5925327872a119c256427b803211ac13d46658cca45040cc5325894211a412682bca6470124990c03100dd433e25a90ce8daf21fc3df82f08da71b4c24186d6a0ef1aac2798691062e41da98fc72721961eda98dc325061a4c6a350c51b0d414c76355833120ed4c6e35584ef0d1e41da2e2c4f30b89456625b9158a10f033c8434faf8d2a3eba85ac32d21694bc616d92f0a5870d14961529782b64a5a825c6b32095448e27491229d4309bc7505239836e48e28fed22f14cd452606791fc902712c48a4446388c6204a33cc4630cf14c6637c9088a62f05c4884526b806649aa98ac0850355473626291cc822303fc088502d821640b2989c4bd08f13f16380832522b510fe7e28439087e15e422a8636a6231be419890748f0b1e14074530f8a0e2074427864ea61b1d2c1c6530b8d861afc85d90a10e794c2605784fb0dfa41f406e8489101510f6232808789ce021c21e52ff872614c428f92fea2ab0fdc8aa5307861a1712982c321063e23f27b9c6930d2225c247ac4c1216523ce47985e50bda23d2479c9610bce23ca677c5b719de3dca981c2231d954c0625e90b2a5ff1a7485952fd8e1a139a97dc63508814be60be811aa5db23442c588aaa4ef186c30b89149a0713ac4324cefa4ee25da41cccef25da20e46fe81551a054bde19e92f58e464bce24880e6a5e308d42d88196a5df4a140ef52ed99de344c70781431c9d4bae0bf8fe6a5d3130423c52dd81ae0afa900c96912ba0e6c4ba51a98e8646b28c9d28d0c06173c39c447589e2464c23a51318b4246a2644c4c50e8a1ae48e6873f24021cea38ec22319111c5638a84cd0e3932262f3864a98cf12e48984c6398ce4b7464481c318c54b760dc92dc98cf323c63381bd19014b9e003801101294b6e96d92e70386072464c52e798ce071c63a52e580720ede2aa83b69917322c0de8cbe92232444489853496cf026c5b34adb813a2b6a971ccd5197e072463c5221821a042c1824c3181024882342c6850a6920d60808834985b30b461852e1970a164a96fc10b036214b401152dd836e31b296dccb1191e071463652d9810206aa96bd0fd1f114b562ba8134a5a715d414f8134a5a315440c28033023531c60bc92d0987b20944164c2d985a30f40aa8c70985b055c6164c9587de01ba618cc671862057464a52d18aea013409c52cf8b8e068a616c16318594b3630b8b6aa59715ec09a52c980a604ca5d7c345175d4b1e04d8b4aa58b170c2f852c386620d0c59852c1809a04da95fc04d02654af62ba8136a26f1acc89b52bb8c8a08b295cc041253d4ade0b892b5809a4ace2bd8136a5630a0c09352af83f601dc0d152ad808204aa955c4210f714aa627f85010c714a9e2e481a2a54b1914951c5630b294a860218205253f15a409445f98bf214d294ec07f01514a662ec9298a537021431d52998af618f27b1c5951ddb20543cd4ed98af6400a758c33901ba41ea750c26704d638ca148c2911db239f40fe8eec85230a447b181e71d410a460f181f11d610a3e1488491051d4a5e0ab815d1a1d4a560138f80a5273f6c2f8529187ce3fa2289c5130a2a17c26e2d2911b8a09c470a529184b609646cd507b813641ec074528f8c3a1c92946c5cd0c054a2e2a585530dd54a2625b850ca01b14e480651ff8e0247fa943c05324a9109e44188850fea42c421384810a114a1604081b2a50700d42a783e907654a06537927f85922822936c84f103933fe0fa88fe99df33fc0ab814b02c633ba67fd26d02ba051467f526da4da33c293ec62d08ad49ee0fa81a090cb12e44325279828a052c706527792f2162c4aa4ea385da3a8a891c4b1224549d63bd8822a4e7097c6d8527180f20b82937c5d9035949b60a88df4a4d705f47ef48cf919e2a9a934c2c913c9499e2ab8118a36f15ec8db52658856498e2658508a4c313ac284525f814a028c011525d88ae496e21d8676a2a7454c2ca52598a4e14b431b52578a3618da92ac13b0d8615ec3a051e3a3c61422929c4ed0a1113463c187f50f0213ec04d83bb0ebe134421452518cfe493e2a9869ca49b092434186810e75492e34e855908f149262be813aa48f087476d52318186008a915c03908f1124e21487f50925467686a873ea28300dc915508f80fe02aa5cbc595170b20543c847b58a7e3e04819812880f30e245cb87b5170a01e434982db05aa0b0c34f80f7211e207c7ad86af062227f2847ca0f14460a4c4d64b9787120dec5c280790f6a0b541618b97103d3e2e06791fd13f12e5e353917d244d1a8629586a0970b0dec5c247bba21e1eec7c54b8585b61a7c07d8079245e1ed416a82c3071229a434884ed0a12))) (q (q (ReplayFast.packedGroup 6 0x1d2c362913f0e7e1cec50e862d0dee27cc06e90ed14b20ce443683f71982202a15cc69109e622fc45d86a90d961aac37c881f143a0d2c8ac915305860b444e1823505721a7c53185870b6619943ff825104ce11d48758de51b8237a42f585e30ff60d14116908b08c61eb4390856310511ffe8558f3a8ccb0c6c2f68de11ea64504750458785a213cc40f8a1d0df21aac34884090d9628fc783839b0b0e11c43fd87ff211621cc89e87212296417c389834504ca099c2f18d9685730d2c8da82350812456436589d705724d44047936e857328fc37c86ab0d2213cc20489db22be0c6c2f6866520be0ae4697887707a21fb420a51598d9612ec91789d7147d454e355885d21570d144f94b2786362c9a7b3d24b08f5275e7f08545074e3d9a3f2c33916f1038e27584b901c61abc3f282c90a12206c41386d50d2226b23f2c0e3097213ac28487e50d22206c41386af0972471245ac34f1f491f9625c84eb0a12205c0578f8a81c71aa407188b5133226b425c84eb133e142440d87e5104e206483f91bd135e1aac91389a508121b2c348936121da1b5436890ab132a266c1618583132608cc9a881990062466245ac6a901c647944eb88b509d612e42848817015e454c25c935b06a21d2c3628a230e7e27e43168af59d62297a4ebc6a901c61a448f284b909d6456428488171032206c057907f104e1f9487689d726c242ac4e789b704660b5498691810d564dea4ebc4b909d61aa48ac850910361f94413881920fe205c845869113ae1024365834b26e61aac86386f920be1b5436883450e261c8418d826504ce0b442c385e31b2e08cc57a4d9788ae109431188250f5608b46e08d970ab64d7a9b9d13f08121b2c9b090ab13c62724119808f05aa4d449b7d1990b4e3d9c8ca847ca6a33fa408a8f6708f946668cc8198a2b312e42758509102e2064057907f21da285489f8a470d564d444f549d793ae29149138a6893af12e42758509102e2064057907f21da456489f89d7244e29ac355935113e1275e52389d71479456650d91591429479650091e5141d489e25c84eb26dd479625c84eb0a12206483f8817015e1024348909b22b227f450384652706489a071c0e3133226b48de89af09721b2c34889d7134a3f842a283a709d63d9c43e899aa37b12e4275913f135a266c348887da136472c43b481f8d22207c84d44618e9646f2071c4eb0d9611840718fe10a8a0e4c1d38f6723ca21f28a9c6ab097213ac28491f7102e02bc9bd487d8d96288c34e887d22a629fa8f2c6870d961a748a984b90a12205c40c908b20fe46048fb913d068a279a8c0d09b1449454e36085330a4a1d2c8f24f6786964d7a071c46101c622d427584b90a12205c0578f670d5647dc9bd4f6794d21b2c349869f14fe288c1a8874b1ece22de19c89f8916b12e4275913f14fe1aac2848817015e4d444fc40e38d961a7c0718691097213ac284881920fe43b450d89d726fa4d841a8874b139e46d411989b713ce085477840e38d961a7c1a5913f0d220f2425c84eb0a12205c40c881b211641fc41380e30d561be482f89d70daa1b443898721116e22d416882510bc617ac2b1846322a5038e27584b90a12206c413881920fe166c40b87ef015e1a4453590eb2302123c24886d504ce3cec38b80e309ae112c2148a60a3031a449b98267219e12348c0844b14c14dce38b84db08960394938c09b14c144fe3a5905488c313ac20484611fc215141d384650972142440c907f102e422c50786cb21da1a748e489fd0cfe4e0c180913f142111863659271140e118450752279422489c9b9446189d612e4284881926fe11849bb89cd13fa1d2c1a7823307194c361a8930ca7031bf49c053858bee14d28ccd19900d949f693e8676a70714043a5834f0e0e3e9435684e70c4a18b4203535b944a4d6c19c89fa9d1b3a347545381862648fa9bfc68f26c14d6e512935b13f54df6512846114fd4dee9a889e6a6f3026410880b8a2971a3c2f6914aa6ef284450789d78d1e275a9bac34f22f94dce9a889e48d531aa49b8c0f714614dbe3498faa93af1be435584b909d6275a9b6c82726d51aa63548a30a6d71abc8e2536982e24d96026806e9f570e6c7d546a98d5226a29a9c55b0d391aa63548a6ca28b11041de845e9eaf154c463d28d2482180a461c4650a023e62354ca770d524d9240fc86d067a422c89e46ad8a021c1c7e683028d5313cc25c8509102e02bc3548a790d564d4a354c4f30972142440c907f21da287c1a586c5238e183c8f682450e0e140446488c5102e1fbc4fa80990f6e296c8ec85370d5211948a246a989e612e428488170fde02643db8a5b0d22231c461881b104e20642cd80af0d961a7c53290eb0d52136c07284910daa099c7ab8d768d5313cc25c85091032166c87591590d22208c3bd881b104e41fc837871304ce178c40f86d301721ab4354821522a54d9e27990ec90270e2482a446189e612e4284846110261a3c40c907f102e13ec27980dd0dfa202c2058712a6cb29dc9aa84f30972142440d882714161abc8645363809a04ea9b0d07f0fd613cc2f69190a6bf472434e824506014d767f4847ca6b703749acc09901d14d5e0ce82f2a6ab0b24505535393ea4d461a2809910f64d3e26d80e8a69b291451d89eb0bca027c99f534b81ba0c3485a5349862e) (ReplayFast.packedGroup 6 0xab43f6c493273211c2065c4f3019642923f4c6b5089a1a441cec4f3073a29941cd8471100a1f5416783171f8e0dda244c3312279121e16f8d6c8817026c1fb84f309f6037419186fd01d2121c3bf848910110f5e41391728197032c186832301ba13cc436887710f202bc98487e90faa41f4074840b06e6123c05983d688230fe42268a4087f308ac1679334873b08ac2f2858b0c9e212c1c8d07f0fd613cc8c842f388124eca082c2192225039e19689fa819b13cc62640cba6961bf4186832301ba13cc38c886d10ee21e405787bd26121fb43ea80e7020a0bcc1c883f907f60dcc06580cd0442068c20887a1073a0012626c3231f192136198907688c728d42318a310bca2134515809b267e27a2426c449146a118c5188a270b1612ec2f284f30d2227a404c821d0c9e2124425884d015e41fc41387130da2136c24880e48e4708744f4446388aa118c51a449387ee4752231ca270976118c50984fb01be27a404c8723146e1d242269055145602b44ff83f70776313435780cf09251c8e51384bb09e6102435586f9068a1c8c43f859b27664ea4516446388aa118a856c09913d1118e51386fd01ba13cc27d80df13d202642318a370e92113451580ad07ee0eec62690aca7873ae40e68e8aa7830a6c25653bf897a11ea9deccb51936071c667506d891a41b2814c39520514eee83f8714a7731fac83f9190a67f087499f53b7873210429dac33f16ad4ece25e922b26e54ec63a49054a75f022c7e853ad84564cd618b9334a7574d1c42f5335a66a4cca9d4c68f21b1121e27d8486a6731b1439c448787ee026c99c80e5090e20243bf53a786722d5a980c3990d0e4c029d1c1b71c693f367e68f98a7431abc16586d4a70313cc9c04227a7422dcc1138afca743084c10d8b1aa72f1a3c38b531d8d861d0279dcf3b1412033c1488a2f065249fc9d18a709e774e5c1488a2f0d9629c42798691062e4c74539850106ae1b1482a8707238e1d6c312862d13e60cb49d0869f1e754e9610c90e4a74713cc9a453a1881211949cfc4e70106101a9ced36f09cd4e663fa8800a72f0a449cb829127314e6e3a0870323014e669cc832d06462cf29ccd399174d4e5e53884f3272d4e6619c8b4ea72f4e5c51751d18a3247429cbcf8d143937166e28e211de6097c6e8539582760f0c2bd8440a72715f409c524b8a32492a97ec5310a5a0e5c97e53918a3e149c2db418f831e405c0cc52fb8a4e0e54296839725f53c2e12d8f0aa71f01fc053800701294e3632f8440a71701fc9c1538987362ec20e7c1cf0c114e1e0eb926aa7070124053537f857e0adc360824c852303ec148537d87ce0f940cc91a78076469a1d7c3b1075e3fa401a854f0331137632a873885eb1d7c26e41058206041417a4291852229c29bdc07f014d4dde28d851d0e1943ae23e8fe121d64652881c58b220504ce099813500ae15f29b9c4bd08f61a94989536f811206ca9b1c1c31c7d389e12c8e26882b0d141a18b3288231044265841488c71aac2314ef984b63be2881c21d220517462e8855509ce1c2c30150af87ca42ba9aec70706054d4604c821d01714a3621a84e68ba315542e88602a50300bc2a483a10fbe1e3c18d8110a497148c30152298e223dd2913c49b093a0aea8f2c67d0e1947161e0806707e546f628d852b0d3946d604d8428a333230c9274f2b809201aa156ca6b0736291a148c0fb06ce037c07185e5055a0a441c486911efa3d6c6f982712282390a148c2ad05221a446cbcf331be6099c7ad4291855a0d9c06f80e31b2e10241c1838b052217943488f2d1bda099c7a94d65843a02647fa80a71ac93c9678e82711c4d0a463488f250c123cac0e98557251a0a444f95181856e0afc069824c9e573a848ac8dc09e4b1a448ac8ec09e1f3af479286451e5521760c8936303310ab636582ad0d3d15160e688ba8573156401c9006855b03ec15c42ab855a0aac25642b986ce037c07185e5057210246cb885d1eaa17946f784090d96096c78785450d223df22a2cff10ab2151422f5159843a27ca8a9c6c50e7d42ae7618f310c8a3ca2712c1db0c11217623286cb118643ac301869d0ba2173c23d849709cd0ae61c486cb1b2e1d441b380df01c60e0c1c585010bca119420486cb057242ac8a9870723da1ab4273808f072e389408686cb25020b44362824310ba270a8a9c6cb081242ac2f28a1d06223cdc19c89f29c4b3c646e986cb0d22096c1388f2d1dea38948a5c67f26a542ae87586030e0a42aa875c5530aaa11f2855c8c30d3a4a3423d849b0e81230e28e852b0c050ae6232860905721c1c35688c306050ae64ed82b926053c1e1898eca9bcb0c4450e4d9786ce037c31f80fb01c5330652b90d914752c9e1a0899693af0a4c51148bf8aae2c9245dc081012922063558873897213ac9144863834e0c0a42ecff50045207e28c90089017156c80447e58fca0cf41a28b3c8fcb1f945e447ad8d56217215cc311164d038e07182b9134d161e1998a9685730ae407186a90f5a161a3ffcfe126b91eb63ff8a730f5a29c23ffc74b069e22d431689f3015a0cfc7d98d7e8f5b033c35787818df245844f946658f0222022f5ce9d1cfe070c7044587943a1c6c53842b981c60ae44d34475a4d638d215cc0e314120ae453844638132218a15cc4f309f61aa415c8a7306a2)) (q (ReplayFast.packedGroup 6 0x209c87693dd01cd0ff64eb8a0e841303943a58447097244fc36283510e761bdc104869120de0c6c1888093139d082689f8a2315ea1d2c1a886c50e7e183c5b5809b116d039625c80e5041229e44fa83f581320d1471b8817090e1422104c0e509721b2c282850d102e206440d908b20fe209c10484ed0ea20fd4348936b23d628421fac4ed0972143440d8827103241fc40b908b23f21a4484d86b5144a27241a582d5071a08bc38a89e2841312e42868817041238dc4fc420994fe039625c85050c261c1c1a783030412494c40d882701ca1a24348936b141620a48d943498fb620ba072c4b90412494c40d88270c260d9c282869101ca0d249b593b914050d261a48465069e1ab438383030a02139c2ee8407086646ca1a4c69122521b2c34f84b90e0e0d3c929881b104e1a443d3881d109e0c0c1b386c520aa46cc1c5860f0e3a13240d386b51f16037c4f68d651379039625c86130e0e0d3c10492531036209c40b87ef10321a443d3907f015e13b417385010e3e0d9c365935108ca193427383f507fe4dac44f889b140a026c1fe842b08520d2407253518972494c40c869120fe0d9c0498715099144a625c9253102e02bc7c590df940645244f64f8b86ce14149dc47a785860e2436a86a70e750396072848d09b6437a326d1ed048a1c1c8d986c50606140423284e707fe44a415f849d1ecd082630984b914ee143440b8823103a02bc3d3877b109e3e2c383834f0606066c82a91b307120e2c30789f9043a026432682090176160c2c6812100ba065c4e34f8b9f16283a83dc09b233d20a604990588f8f12e4929936d10351a261b380df0d111a3604c8b428d13038c5274613897250242868817103202bc83f861323f6501c4fc461389721434411877b26a2279a1fec0990c36467a1a4c09b09da12e4286881b104e206483f88170fde123c24880cf085210b426c84d707fa184c83d90df06921a2434688290f8d437e86f86d0a8171a3c3685409943e12e44fa8a7723f64274929540789da43b28fdc0dd23f5498e3c180af0fea205c9318428a3e313ac2848817015e1fbc8f85405899e1422a01c6c506a21cfa8f8c3f70136468a5b5c6c523e22daa45bd26501ba22dc07452658f0602bc3fa881724c947ee04c91fa8187090c061530f8b164c3aa00c61d16a14c2e985873a85a30b444dc53ff859628228d9c6c523654ff6096805aa7f71f4c8589288a7f31f243cd53f78b1619329fac4790d4a11ea9f9c0cb1625472e8e587d2a7b312e49ec53f1819e0ca407553d98f961f4c84590b127b14fbe086810905812cbe1948b2ea7db49b43264a39819628e29f5c14925714fa6086810b05fd4f9e19690a6a6db1a449b650f9819e0cfc87c53e58aaa154c85951078d224daa401c0cf067e200c09191068ecf186c3b353e38ff21e1c07253e1975a0ce45aa4bd597aa0d145a353b989da12e406f80e30bca14249dc88188e2b0c6c38a53df86261c629eec2c913f9039e34890ed01ce1b52821c0552085485e0248022896b12d490b439d8d1e0e728c7c4f3231d4f6e0678a0ea7b348d48ad50e78652033c87353d781362daa9eac4f10d1e4292597c32d165d0eb61d6847ca7774eec40c53d38faa0dca9e8c22b06e54f3e18c93cd84420dca9e5d34b13e94f269a589ec8e2b179c38a53c780a6029a9e2cfc706e54eb625c9252a7530c245e35399893e139a9a6c4f121494d2618686fd267a1c5a9a1c21b06e51e16115809b0f094cfe84b9252a66f135c2659344a66b1f243c8533389da21926f3d0551bce1d6a8b9c32d06522cd23b3c64d0ece10b2832c3170d220b3c1b887cf104e45cc9a484cf20c945ce2429172a6570c8c1968b42a38717b48e1884c87af12141eb53098c5a35b235ac2d10d6946461cd9190873b13bc1cd858b073948fe1fb8428a3ab0c5c9995191896a13bc2385113900a139a596c221165943961158b728823026c1fb8410a0ef074445d4f9b8432089457e4f3b836a45b271bc099068a4caa6f3c7550cbe35b63628357238d0e7625d839c998341641814c1987363d1252dc053032521362798319247d200627990a48fd33c246f3825f1c6d1706348869318310fe604c83f888c7124407543f9813627ba148c3f72369032e1488f3b08c6032c1fc8a77059e4d0c4fc4487899e13340748f9b22b50fe623180cb0d960b3c1fc8a230b82037c226874914be4154056809b090d17060658463059e29fc4fc8331043202641ba932b0f95104699b80ea87f3037418483d5a16a27e21cec4711002166c2e0885f07a9032e34880cb08c610441fc839c8d6b1634369439d8d961a7c16780df1f8e02b499a831714b6026c6bb40e78d5e27f2066c33101cd032e231841107f203341ce86b501961b2c3f448058e0e1ab418187ed8bba101a3f4c46509fa1c1c27384c3081211ec8de8f83080d1ad62088463109a0b3c9d68a788913086405c441188aa032a1fcc44901950e761fc8a1e85e708644f342ad9f72139a065c46305e6032c4268a47082228ec2058a15055a2904115934c855b1d2482a89eb189a2802065c6b50fd21a441ce86b509e6032c4028489055a1d243f6905519820e6c23887fb015e1fbc24989ef22922812660c9f1140e313610c82cb019e43923f6ca1b14320e6c3f6480590fe220c2cd87f509263302156ca6b14c2) (ReplayFast.packedGroup 6 0x38ce35c873e8deb15d480143f18b8e4aba09cc49d054a04e20d2c5c703490f861f883e082731bd409c80570959387622084589b9b3874781944704e609646e64e1da892387471982631c2d387612d82751c3951266cc8d9d04ba368aa23cf031b8e09846f04f0384ee09c412f8f02a88b190c9625443854e31c22dfc6e907d616faa20c7710f4550fe3cd87a5287b04a400181a2a87701248475439866217ec10c90faa05706fc8154e1fa87250ec6d2825b1c3d50ee13882591b9d50e671a8de304be3c12a1bcd3307a23d1aa1ac01d001e0252a19c559232950c626384c508bd50be2018440a85b08941148b50a857004c00c80aa924319143238f7a91c724c4490897912fa1c6c47154299ffe40242a883f2a6671a449995427a196509693a80b8a8470d648be8fa50956183407a54218cfe0922a0fc53d106a0e7c3ed8794a83b02140d9541b8e0e140488952b18e0e42dc3068302a4ab495494380d501e93bde0a392b08363176c0d84e279c4e387478182651ded389e7138e3304a63c72713c2511c4d506628189bca82f505c8468fc4a82f12e428654158fde422c2155413a1161fbc30e906da0da1c82a08c6a325d21a729dac03302394de602181eb025148467058e23029637e28d7c367059e3e1a14ac6b3052945c62ed81aca19713ac28550a788ca11a4351507b865e4842394c327214d10b68d79148885710b4215848d22e1136e82a86c50366176c39c4491a0f6205c9da9378891f03ac074848f0922136426d842f21961ca29eececf24ca205c9ee540f8e0e1ce28e8c6e30a9a47442de540d87a20e7a6eac2f70c753746864904a9b3737446ea82731b35502619590e1263143a618f90e8a1fb08ac87e850aa80b174c81d52438972490a911c08d0126488a9f1c0dd064603a2891c69522450db6162836ca7bf16a42cf90baa7bb03ac0748485280941ee3f780af20f548161129204a4cb1e0c93287f5090210b29bcc50b0a1a132c9bc53d389da142a8cfc09b015e1fbc767831d0e7e183c8cf536f86722d4a5a0c32d168144a6767881722514d3e00a801b014d0ffe27683fe8be312c42f850278bba4dba812c2a905ee409481381b2a28f13fc8a3531189da4c42983c4f3260d4bde1e1844090fb13b443e51b58cfe1a8a2fdc3450bf545ee06e908b015e1c0497b4b69813602645b450578af6415a7cec0cf1f3917ee057934f0bf544a604d91290a1a133c265848101d245ec8da53cd810a4f1a9bcc48526f14d3e04c934ea76b133c285537981364f8c215536d862e0dca6bec4b104ce09a46be52f38456142c18b9263a7a6208a868d0d126e948d60b9823ca3f30b341bb51298a163b3c40b50f18132421a59bc329065a2cda5c8d2c3276a2e427dbc09b096e141c1dd881724c61fbc7db508581ce141406f912901f9417e1229130a01716c437940e78a0a037c0738f9f86ce03f2393c0af21161c9439384db25e535962ad86a289170cc43e587d31f3e422c85892350915132637c8317058a4212073c4c901cd1c5618d90f08bf7422c0578345091647ba264c5fb01263594264871523f129ae35d86f28e2b13b4285881920fe402c5358a790d2a1c52805c6f90636417c38c86950bce29926b2d36d07ea29ec1fa8a7d0df2359440b908b20154dd640b850aa29b452484e850a8bf74534049809126ea13242fd831b23f329a47c488230ef64de44fc45fb8e9e378c9e68e3504ee09ac12f8f5b23f23c147aa867f0bf61a8a9e6d2371fbe3d6c16d93b984de3c7a9bad14d26db107c974514d87ea29f41fa8a7b088e29748a689f6a6b309ac6f153518aa61a8a8fcd351070a0e248fc8ed0a6a33c7c710838b038a3ae21d6d237075a2c92963c6f90e3145361a2914ca3f3071471a51b388d611a412551a38e8641528a6c6f9251e44d444284852162494a89ad28f110a027c8a65129869e024c59f4f9d8d663e72878c5e70e31437e260847aa19346fc442500b93ee29f484f8a749f170d149474ecf8fde02bc04d8e3781d603a424791349acb142c2768a7a99830b244ff4b83865a0c8c59d4489813212225b5c03720ed2d1e19c8b82967f1c1c28083031f9a416425091c6965f02649634af5865a41924ebc32d26b122de18588b693a708ac10c8b3e937b119c4e948b7841e0dca457c4ed0e3122b604c8b46913f3d4c74d81bb1d9d137633484dc91370c3c5d6482989da417a3d3c09319811b56316875a8d6b141407e46898626179c37e864d89da184e9298fa90e3117c62748470890f0c8c597442984763bc21ffc6fd0bce4f7a1fec30b27990fd607180e78a0a037c07e40e5859e4322071c50501be0d9c072863f01c6039c1fa8a530a0a0d9c06f80e3115a22bc35584b909da494c37c88171032206c858908b20fe209c390869120de1c4c36a86d1063614e42e182510ac617c433c900a87eb039c25c83f513f21be4348906f0636024c4e540e78a0a0d9c06f80e50c7e038c25c80e714aa294c9298817015e437c89f8a1723f627b2073c4b901ce29fc92988170d220ff423283ff20de0c6c04989e287ff1bdc1ff8a6109fe43c21ffc09b0fde02bc26d84d723450ff653f86910d961a7c04989e3063641bc65a8cb70dee082620c84e681cf0394280874b0412039c383834f26ea0c0c25080931f99039e25c83fd09da494c40c881b20fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc2968527264e16c431b53278a4e147c32d85ba81b7005c01082d701ee036a92cd0c90e8e1ae428084c7264e49641a9c021002e500c39f835301b5496686486b90a02131c993941324b147a626382db23d1504e2638393001e0e5490585af05b6523c1f9510fa82624127d5c4b11f55432646c82e70a5a14c446a870d219241e446050c989da47dca0c888e9c2b205c9304809813a244a3bfce270efe3854130477f9c4e09a413044f7a192443a23fc4eb07ee13dc06e809b0efe47c423f8808a9fb1d1c71954f982be053472a5079881603ec454440b91aa41e4a7c888f11660c3406e8323081622c42298785119153ee3a2874d130d41e683c88c0a9f341e4a79c0f9118141e646a84ed29e641e445c54f787fe4c1c44a94f5812622c2a79c39325d123c69a688f0a60b4c149a6c35b003a005c06b934c87af0c7c1eb54f18e0e53be27e89bca9d71af4a75534d815603d242fc4b50d1e217c83f934ca9db1be47d754eb89fa131499353b5830a4ed2a74c4e309be12b27edc5c30a8617bc7ed9294a9cf509428454e596f20c845e44be797ce186c5ab4bcd86462f329c2c5fd2709538e35e86c50eb1538626287450dd546d62ad91b4a9bf03cc9c152f983964be2405c181101553762769079a0f2481aa6dc80b0dd553664d9806313d5535e85893d2a9ab494c241913aa9a716c433b54d1a1da27daa67ccf7029237eaa66ce6725963d62a65c21b29794e9644187f523713ff69d289ca9fc73f8c7fe806a8283050475d516d89ce10648b654c987363b82a63c6bd05b2402aa62c6bd0b620b6437954c386a21b1416b87471cb61cea15dc6c1048a0aea8fcc22523f13e1607d89d0852b033c7c28294a01713143a6900a88570cc421550cf859e433a215c6170856026c24754c18432272aa5fc32f139552f68708724a3cf40cc94a44d189a21d7c26a91e6a9770d6c8a954b98d7a12b2a5bc3ef08bd3e5e7cb83068b3b1aec2ce86f2a96b093415d54b39fb60442216c4eb08595036014940ca963005c01080db264d52be26086f29cb71ae426393df0de5392672d81571c9152b609d8196a4071ae471992030e7552ae7258d5f03ee39c2147c501259604cc27191ac818f031c14750f9a1f2031c8a454a9939a033c4ca50a3863e428aa53c54b0ca21812857c41f215d52962a79194804b009403253f587621a949df93f508be115c24c866308814e4e25682a727253bb62b38eeca947158c2ca882d0f2607e441a4fd78ace0544776c5951dda3f5aa50c1b52929527e4128622a93b19d43ad4f6382a2159c1e880290a82507c41a85e91ec5526e0da8fdea93320cc2c85497836a21a2a4ac551023d524e0da80331fbd52460da926aa91f012c03547e187ce01b23b7c7e10ede01927f0c03907663f84803548d8eda01926c0c5671b014be601992f8a3af00d48eb548b89521baaa44c52b0d45521e0bd86eca6af14ac3054e37879201b23f8c18700e11e0e185935688571e1c44387830fea026c30b842a8eff1fc43bf8e36a90b131c35e82d923d1520e2a483a123bb47740885481897e01c2a3fc05301554d163d884ac8ffb0cc49a247738bf61dcc3fe51438c3a450a87fc6b921fd49d693a9204a8fb08641b953d9a7b20dd2a3dc2cb27f74fec1ba533f861a4cfc1b95479859643a288fc049223d51de3a294758d7245f2a39c6eb0dde44c416e54718d7245fa7eac5710b75275ea12850a8913275c7ea8488a8df209c25a45d78bae101a83ed09b10da21dc05790b120fa51462429252a2334464a28546d8a3215bc35186eaa87b131c88e42b7821a042415b540d8a7a50329f3c70706b20c0a98ec5690b9207e4a1e4d858f261e747eb8515108d36060948eed0b25338e3318d851b020f446714135826a4b2c98e47278c321c9c9f3546b87ea032aa34c54b0c05519e7ac8e9d03f2399a8b7c30d22dd4d1637c831921c2456a45bc321116d436e1848317156d3dce2e38f0296f711a41264767813a1d9a437cbf5043a2d4a3e0c21d15251ece10c8b7a87af1bf43488317059e090435783d7099e4d14437886d090a1eca1ebc6af05e2436c1eb87c09817032c5fa4aefa676274410f822316152b8e34a8c0a95c33dcca3346938d262bbc34a8ae08d271a443498ae2890f121ca348a9f06422a3aa34c31f064e2a425fdc5010e5a3e0ca3084e697d72fb45fd869517d5519e4b7869513155196348869316e1518e59c8a93066a2cc2a30cfb10866101a867c6ab219d517e33a823aa8bb0bec7e6504da0aa45c493787388b7316ec2dc86bd209948e6a2e923b247239c2a2ece0d1c5e06ec70252299e3e38d40a08e66a1530c448544f258cba4aba710d2291ef1366e7ad86cf1e9d21866cd88611e4938561398e1484bb0974713426184c2095c1368e1684c338841308ef290c7218c011545b8cb64abaa2cc0f30159515e01392ad20663e02a2ac1ed0c45459e30e809d22ce1c82836c7ef211641b2a29cfa924c11b5e12086d7221d514637e831326ad45de37c9176a2af12e48ab544f896e472e8e58372a89b0c3419083708e4f1c9c3e55151a2a214d2a25c059026d51260bc806ea55f21c438191a8a4871abc921516f84360c841b9448b8f96122c3be908b090645ba648cf551c6a06fc74e473399221ccc64f511186621c9c88850158a961bb2781d015108d) (ReplayFast.packedGroup 6 0x242e0eb92ea8fdb0774933408981121fb2484c445013d241e10c821113a104c615b8130920317649ce48fd813a4d0247cd37d075d23de251932491e313c490342d1859e0b42476c02f074523aea5786a291c303748fd83392231237e93a8506919708ac8738375099e46fc3e948b98a92232c08848b38a863e02450c1e500ee4b3a0a0c8a1028248440a3814f1c1d22864508e4902a6056c72748a19bf237d40b08dfc828304fc0a28140912b146ca4447fd8d222b8a3c2c54325291c963928e6b03e6354a392c1ed03d6362a176ce511dce08146b140e383ce172417681a081b70cbc8bb40b18f0a25f204fc0db0162027c07d80e31181036e75880b101be027c36588b30a62007428f801701b61c944a4894329de1a2c383869b12821a3c06580a9127e026c6c884530ea51c9606d8eb10162027c392897d137a25fc19890648e4b036c058809f01963ac4a77870729ea02c404f88d511b2225411087fc81b7027c1fa80b191e2230444780f7111e036c452872528321bdc04f86cb25fe127405884b9003a005c055850d01ea205c18e908b22b62362392c09f097214b429885270a3e506437b88a10d561c9445c897109d2237c48848b9813e1aaca0c86f7097213b445c890b11bf0cbc43d48b9a8321bdc45c4725813e228429886cb0a3e1a6c28280b10eaa25044a4868f0e4a241245cc09f0d1e13b435584b90a12455c837881b06d251ba450c09f0162253c4ba89251322506437b809f114229548378319012623e2450c4e91322506437b809f097222449304725916614b4293861d0c7a3dfa070c8f712a502c63839418813f027c45c888e813f02c404f88a8816303ec070409f81b6229439288d101c2027c450863f01622362450d4fb20aa2362392c8d50df20cc407088d1013e53ac06488b3013644d40758787110e44ec392848d082240342298908813f027c45040b181c2234429685270d721d1431b940e813f0ca406788b3013e02c448a891326322214834809b01d502c606d890129e2038204fc0170a4e04ec00e88b901620ca41b388d101c2131427e88b30a5a027c46f835d036635446ac81f91af618f435c94b091bf22cc04f832906ce0384a7880170a4e04ec00e88b901620384459852d0c7a0d8c66d8d7b1aa249dc0f681f9024653bc4c38d611ab223b41188fbe81c3038446048b981c253ca45bc8d9114a337c4644721a82a4dd2213c16102b633c21fec4b723721fbc70a40e19172234406d88b307fa338c45b80e10c1e109c24888de884f183c45984270d721d0c8be831d27ba238447487b7234a4f4a213c60f1166124447088e911d60fde37c83f681c314b429885270a3e0384474893911ba2644247891081c3109c07088df11ba23aa070c4ed0e4223744b4891511fa44a419f89272432257425b8fb701c247c247ec94f065a44a246ec6b90e86503a390c93b0d721d0c8cf88171b0d109e45b86f9084e44a49e99087091e0cc440b87ef0e42124c48288fd2432241a390c48f1211109e37c88e107ee187446e43f789d60fdc213906d0e42205c241850899c7141422d43fd91a222e446a850508b603dc45980db114a337c276850b102e0ff449f894f0df2443a1fec0db114a13b466f83fd19c5427626383f2891f027c30e834524ca123a83cd09d27a5403630e900c916f026c45b48b991a23ac44de88d9219222e47c4881920fe23544de88d911721a5483c50c98726130485988d50d0e13b4285881920fe41e6414831b01262252806c61712193ac606d88a49b0f4f4c49c4ce391aa142c45088d9102e422c98c4cdf8d721d0c8bf49bd8e0e14044de4cdb8c3a0d046bd43fd803a005c055912681b70ff406d47858d1e25aa1fec3fd01f623041fa8784924b25d43478990921f25b4347898491ef1a3c4ad47858f0a223a45bc09d11b91e1607b83fd916e22a445983fd119203741918785061a23521fec3fd11e303e444743fd87fa230246dc2cb06e90ff646a80db115222dc1fe830d0dfa0e4c9d6906f10321a1c347907f101253dc4b648b791b622dc281934d05ce23be23392fc91b71ad446d83fc916f0ff445b88db88aa230245bc0db115222dc8778924916f12e428688230faa51e446a4809897e42ca06dc0db11a10ff61fe880908b922469a3881890130ff407c801701b622cc00e80a90d1614c428f869b27222354468888f119222e404d92ed0d1e361a1fec0db1166007400b83fd101203e405487490a62147c345869b11aa234445c888f0d1e026c6c8480985ce119c27e92fc87fb22a41fe895501b62564877895a87fb23041fe88b301b612dc93088170fde455440c907f1122501c4044891813a243a1fec8c101b60ff4944881920fe259c276889087fb230425b88a90126236c06d850d10461f5445b890f282e0ff448a8323260a237246dc8b3096e036c47b88ef19b60c84758821928f623c446d4cdd9d3a3b440dd8f5499b723dca0b88f8912343b44b1478386421e0a345c4bd25fd102e345900c86a70d6c87940db881622a4459907905ce0e4c007852d003a149c00b925900da22ac06d889100c606cc05581371132027410a8cdd19b6337c22e81f90ce6338a06dc0db001e005c92c806d219241e4173852725e204ec1a952f185b61ae4298802106a252d21a9d2f108b9036e92c90c90e8e1ae424e835301b6)) (q (ReplayFast.packedGroup 6 0x356e91c923b0392356a975c1831fcd3a3e24c948a9bc313bc6f04e81868a29ca3f2ce810fca2a5c19d8aea9d0f07ac7234e818fca2ac26dac4b90a1136be019816b1fbd36b66d68daf1d1e098c7404dad9b5a36d412a8e869b5b09bc12b8daca5a7156c08f514f8a32453a962c57d2581458635986f9019e4582051c0a31f4d4aee2fd86191092192a81ac2ff206a0c0a8c0cafd15120d145904e2b8f0e221c8254dd99e2a38ac1358dd8a17b460485e52b18d721cea8e0d07305c1388e27287370881383e711815902be383a711cebb02aa388a8a1c09d22851c5627691c1260d17c627687148b37206c41388190b3612dc2f883d10da14a9e40b90caa4ef1c1c18350e186e61f2c3e98d51a11642c4a6a4b4784320cbc870913c890f121c6a88b4706660cfc5564b47968e2a82356c1ad0d5a06ba3bec08701e90dc606e83230efa0dc2890c4c70d721d0c890527589423ec485f526785b644c437651ed86b247b2932c0490876492292cc641258945ae320916aa493021405552438e82198439d523388761162917c53f02ba3e0290bd0a70dd51a160858dd50d09484e26084aca4230a8425651fda3fa48bc2588a6ea3031c0c38386c52302500c2bd813700260364a5a52078ace3c0a8f8cf3d1d3a07d4733519d9e7a47c478250a18e061c14850919ca3e30bbc74e51bfa8a617128dcc57d0581462e260918aa36f0e5404f8eb10c5a11028c5d18b0d321baa8cfc69f1eb53e8ea158fa2a3233ea4389518b8a9e153485951778a72170c2c98c3d987a18828b4c0f106b944d635c84c5239a15343794b0584aa378a120cb0304822c12894c4bd1ecd44664cd8321132d443e0299248a1e746dc73350ef9ffe156ca0850e583ee07fc7324c6f9c9608147664b7b88d62dea093c1ed024d30ee0f690e4985730ac0ab8155187530ae615816318dd33263888cc8a1db052c8644ef783d23bda0a0c191028226c2808c5630a7605843679010a1cf05ac96050e5828e0a04093c569024d436628887549acb058495d4c8783ce4a9a642c46908ca3592641c033030201aa41ec7df107a20cc289859498ab321c271846908d6320c181830504960a5c642826718a9320e234846b049a321c641825b18a943262b39378a0db14fc0a285670b2941361e48070a057196c3dc500d8a96199c2dd4fef83da4faa66dc3d119b53f2e33986f29f6f010c10081249f6b00c4233846b00fe485a7d5c56925423c6e9fc8622972f2e5c7c04c6d8cea117a430c5190a3618d203ac0f306fe03f428880f328b213fc1bf90e3086a01d41b1835d0e0e503c25084e680eb01d421cc0f326f501d621c945909fe10d463680f306fe01d4871877f089a08ec11e84e70942128c2878053009221840eb829703293a8623284e69b4703cc07e4439a8b203cc1bf84391b4608f221ccea1020e01d407990e328b210e48c58eb106fe3eac1b08f1b21753eae750810700ea03cc87194590872462c758837f1f723c6e08a8da304753ac600b801d014d3a86a2c843900ea3a847588ddf032a0acc15a94e89d6303cc1bf850f01f93a86079800906fe516402480fd089201b2728d40f06b9389e258842c9bc312cc86c4ddf85420a8ca744da3889a03f247bc07f278d2186049800900fe1514053830500aa53a23bfc35d26720d8203ac67300e91cd64308da31d4236741368de084bb09741308e2684bb09743bf407586fe03cc39a84e301fa01d41ae88f706c101d6079837f0e6a03f4250807506c6438c288940e80eb1cd4271837f04760734182823d0312119403a817f1bbe16ac9098da29bbf11946ef473586fe03cc07e850f0e69377e7e58da390c23a8413282691b451cd6079807f014e014402a8017002a0dfc11e817f0476516427f84ad0ae239240e6873506c60aac7dd854d1b991cd621a873491ef438c288933883431cdc273407580ea0dfc07981a105ce0d7411e8189208a23da0d0ce5106fe08f40c5813d047606d48228ddf00ea31ec64381a1186d01d6758807506fe08f411d945909fe03cc03f80a7002a005c02a80510126139c78d82f90e121c2c89891f31f1e511a7d0c56928ad3c6e1ae83610d8a1cd41ee850f08bd377e03a837f047a03cc0c490e31bbd3ac621a94589bbf3c6c1358dde834317240fc81a11fde4ae2735c5c9034307e40d04e5186fe073411d4e499f420d7270ac1251fde208203ac37f047a05fc0c5807498db03cc1bf80fc80eb33dc8228dfb06fe03cc87186731c6208ec11e81b5027a31b40538075010a38142e481f91c2931b61bf8673047a51646368c6b1c9216d41f5844900e63ed471a4e4986fe19cc11d8e490a2238d2727c6bd0d720d8a724c09308bd385695c8fef03450bee17d84e69bfb08648724df981324f5a393c3310e4d37d627684b9246645926c5c68f2321243600b801d122603e40534905921a251410e8904921b08ac10c890c9b0f0f441d04d7b80fe10eca3f4d598a72158c42b91690b29354e33187b889170cc42454139895604e26a8c48728c5338e1ac92b099b700a4a0f48fd843a23f245cc02f1171038e0dc80e295c70214a6f4991805e520a4bfc6c520990b26164924292a7150c815494f81364f7249dc4eb1f5523de23588f691db152447648a18376228249cc6b929c1249e2e694a6922b05dc9694913a5f6027a405c0331015) (ReplayFast.packedGroup 6 0x3a64ce80fd1452032c51880e927c20c742f28f5515664dbc5d54ab3898a1ae494588c681d328d42f28f5501d22eac54ac6b9098a4f5a074c0dd0b8a21b405790ad01d11f066108a951da2308c559822b152a3b446118ab30f822b5451b4aed89e64b1a54aca951c4a3d5256ac33d14252a5654a8c2315672acc5d48bcd17f12a561b08f3d15da2a545c08ac4952b179455e8ad529962a52576caed0bca2e045d68bfe95db2e945ef832317792ace5608aed064a2aca5d4c331067a2ea2611c3611e792eb619e833117592e96198833d1749308607d9401241a17849f58ed11842182465d8cbf01163fec9bb854b09ce3d3c32294611eb130866118c0d17862b9461084f322f6504aa97cae90b8a2b4a906d4011eaa4fac7688a712a7a54bc5368647045217947a7920d1625550678f8e352452056495b8d32aa7f1ee47ac552faa5e2932a9ecae50bca2b4aa97c5e50196307a9f5c20d2a5d2ca65948c2127d6303aa9dca4d134e54d60658a6e965714e46c04b29aa6a2cac2f28b28a8030d84a0050498a3a4122a9cc5db0e1954de0da823aaa6b179c2f68c0c85130a2459953578a3a4d5aa99c341235554c634a921d14f52fde5fb85e70bd22f725fbcbf70bda2f62a97c7e5267154b610e8215163554a610e833f2671549ea94837b2a4d54ae0fa8e70aa533c7c1c18f149f3b0d0c7ce54018fca3cf25f1cc1f043a2dd230bcbe30c32185c5a54be3a8022f8aa93c3891e79487e7dc921eaa4b085476d55238e9e5312a90c33b06822e1a98fc61d013a4c7aa8fc2330e9e0e328aac09d22a92fd61be83811d712f6e5fa85e517b55476a898321170d1df6281877caa3704b40c95519827e38d242ec11510b943ce7ac90f31af1545e2e480410ad207e4a8ac12927f21882a89c31f064e2cf2a88c6cf1d91539610c8b32a66f4d344e543dd87ba16da3e7d245133510be3e587cd0f9e1fbc83f8827266e10bc240848d01c950b63e38998a68728041cd8a02a0f70d7479e5061a0f641849a14213842650b290fd21f0605537e03189c89ab319046ac486f862e278214ac34305291ece3d9886ea8ab15a4a2a54578286515aa30c4e128c1381e1b38e06a4b314e492c4d878a7a361a09cc4a302710c1e3838306a45f009c91751358e8a44d2857c039215d528e31486250c5a027c29a53a5811618228dcc151294543fe3a190fe900b13844025173a9be53928b5c56322d53c0672b8d69040a3c025e8ca25064626ba5c0d3a517020c845e84af3a2e62a3c5794f979f2e1b1c8dc4ad1952a0274568550f93362bd44f3531390d24c4a043c707224e021c6b64ad996d22a6404e8ad8a603189c0d49406a5e30e541cb92f0881b17943f5907f081a4c049984fd585423f527cbcfb91f2e14d29a1c32f2685232e19488ca95572aac195832715393f8e2328fe2a5870cbc961550d843227caa70c62d235145467dc9150a34b46943db53a5865e5382947c61d274a4a3aa85c46527ca3fea8d2d1a50a1554267fc8604aa0f0e6c7a35505865e0c9454855038d761adc9c24a8f865e2a3aa80c2c5059a2c0aa7fc32f06562ccaa7dc32728f953de197947ca9eb0884a604b21973a2c840918b78a3b70b648ed54f3865e279aa6fc32f29bd4b0e10c90e0951f0d9c19592c3151d50568259061282953be2bc8fbca89712b42be944aa9d7422c8ba54e1864a2d0aa6fc325167916ee50f934d13e9153e2a785baa03b1bbc80e86f2a9af53a41824aab95560cbc54754cb8c320cbc37c94caa9ab186419794ca8c031a5461245f98c0217e23d9c22b0f65217628c85a710b952d679e836b1e3d52be8bf94af290552c6362870706ae490aa57c6c31f814b76362835b25b9529e362835b2911522e39e8705283951eea3d90b6a9131d6c39f50b99abe42e4738548386b23e92637cc6f1abd51e6a3c873ea8ff45fca3dc35928f312ac07a430786b20c1aa37d0c303bd518e3cb81dea8a70b145075447858a28228dbc397236d42068409252802b0054006806d0fed505e2929416a83f42ec8d64ef3863a2dba72ccef31cb20a2478a505ba0b6138c2b854178a5618daa0ac21b064e0dca394c2cb0e51504e43692c68ecf0eec3b354078806177a9f5c5e913c14aee10e92baa7bb1ae49ebd28b23254e8e8ab81f122c94e762b786f2a61700248c150a1a1424c2a99cd3391da20dfc79e533987064ce29bed17123591d9e10e87668c2713b437e83110c2544b6896850ca6eb45ec40b850d090a120c87a534d864251f2931c43b01e92dbe931850a92eb51945b7497392ea25cc0115347806201b29a0c35b2142414a99cc38b1d89423684693d2a64f0c5c870532589721aac1a290c6a60b088c4eb52ffa0ce4e8297ec5510ab61bc297dcc310bd547d6133827523e94bc6220809ea5db535c43b52cd8d721d02380c3891da11b5e19e80dd0e020c4436b52638456498a888c6190436444291dc08905f530567c793be8c3748ec60a861b170148ee30c92cca3bb4774476523984963732861c03702393b066998e3502ba3d3a75ac107021a3732708c9b9058a26d26ddcdbb1d82098c75a4e0785a20b344e24dcf85a23e1a364c67b0d912c166e782511609373e78282671b9d380674c81f31aad17ae2f58e0127463b42700d0c30372384a6add2391ab638040dc81c71c0d380670881c11c01))) (q (q (ReplayFast.packedGroup 6 0x38d47a78e67245e14fc2b38791102a093c2cb433381ee089c147d44715c9089e07b8bef17ae2e2c5a7821d044e2fcc30c904b1106213c89c8bf0844f520c3dc947e831f08f40a38ed0808f15b40238128814743b47334085802a021405141358b5e3042042c0fd031e269c042905506963cf41c682d7075e0d141134085831e269c0428f3d071a0a3c16d8134851f0a3c19f822796c6032c5ba4085831e269c768837b10ea04d42d889f3081a3a7404c8d79015a2b8c92d80850332074c7f5413595be131c09a8d79089602b2100c4351af1063e07e820d046a4ce456f89f3031e52c490c89a7068a0eba0c7c9a7068a0cfc5ce9073051d053621d8fc08147028c00a4147844e2fbc1148b08814703f426b80a31da21a3438c9073028e0b6c1c6834b029a35e4100840d1d3a2b8c0e8818e840335e422d8cbb197e2de459990870dee4a320a6ced113e607ac20681f31cce3a7482b8f58828f41cc768868d15be131c09a8d7900123cac69981471e7a0e348c082d702924b247334147863a0d2ca9392c929f22c6c57e9529160504d68398ed1026a3cf41c682d7040104d665d8cbf063a0d2ca9381331cce07ac0a38afc8147135c106822f070a4ce478f813500123cac69980a3230205340b28e67208a3d3a09ac37f070a3c7c106933909ae08bc6bc8135230227cc0fd82071d3a3d640e5954084030ccc103820129990cce54b841516f104d682a8707026a399c10082831665028e87188b4802b005407c80a281d306d404a40a3963a028c00a83331da203a459e833b01d303a407b8d792a1a2d3c0f58215013a02cc7338b0917c234cc096844b268d0cce00a8b1d06660cec59ed17316750cee4f980f717e62e9c19d8b3b81e63cf2199c0a313e635e43318f5903fe0cca597d3171ccd2c760518015163a035c07b835b06a652ec82986c51e7a4a6c38193ef1d3a528c5978d530caa3b4466e8f9b0432272c08a81de965f2d3c0f186631da12c76051801501ee28bc58e80f31e7a544ca8e8b32965354347684b1d9af227cc04e8a591af218b47ac81ff040a3a74733902708820f149ca4adf80e2270c59d8d3286bf2d8c5ac839b16d90a26a1b8f4e8147005407c80a2839f176ca0e40a388b600540518a6c81d303dc07440a388be028c07b8cbb01d2035c0e786bd286244720e7c1cf1bfa45cc1b987cb21160a2450e91ff14e50a265bc8b3d1f8a2dd20e7cbd7174e2d3c5f991ff10fe41fc2e28bf081d30d7c79e917301d254845a740a381ee028c5f78bc316e637f41908ed11e7a08f411d835b036a282c1628f1f039e093e1e4845e839f04f40c4818702f605bc7a78d331c6a399c29f9295170a41b2051c0a30d7232ec22f9431223a035c07880ef039d028e07b824f01462932127c0d7294e0d6c93140a388be03dc0518f3d039e02943dc94890e7a1b0c382813b283a519c5a795131665073e79e80f528f235e47c884ab01aa18c439d813b0e06399c127820105123c12051c3bd01e635e40e78a2f1bfa2b7c7ac80a3285e07fc0d98e9c95bf0c741b987d1109e183c32585e514e10cce8168e9c839f2d3c5ba93ff15c903a65e48b9d06662de200ac0e9002a073a51cca3914852b4e513806313712b264cf80631325073e0e780fd08aa11340568d7915922b4ca6380711a660264a6c4ad38132026c5b480cb16c12b260568fad1af123e65978abf013a2a4a3fdc2e31e3d118610a8ed087ab4fcc58e43af9822032c613428f9726032c5cc424185ca3c7a00ac01501d2090423080fb0fca3cf41b2921905ae3c7c99c837f051e476ca9185b10d0e13047a783af1e8e23e43fd83d491f32d8c6008099286e4c2c6bc47fb8b5e45ec3fd8a3f1bc2298a2d7cc1b0736300a230c0fb15a61f9479e836524320b5c5648f1f26720dfc1479523098223e456f424181f6005443a87e515622b4c5758ae722ba21fc83f936715d1005607d80e91652090422b91b70d7218b42308e330e061c1418e837b06fe4ce4a93828f0b62005493391b124fa13049a8428f80e234cc0af89c284831ae484892190b5e131c8f4837b070a3d3c147924d1da2399c782814b04812cee0318a3e95bf541c56f4b2981f654ea572c2df1e3d2b566058bd895672d240658b52955f026410e8ed100ea35e254aca29019628ca43ad53514991f064f680cb13ed1c6638c80cb17c51c66606821d16c51a36572821d152d10360f081e503ce43ca0e7c48720f503a620680e901f62ba45588ae515a654bca9e88751eaa213c54b821d1da24ce489c81cf03fa3a72206c0e9081a1f0226bc60916523d52206c0fb081a25ec4be8c0f0196309435c845f2862530c8f48b7717362c7c1479114881b0d9c2068c0d17861aa460f86b916e60ce499c952d23d2117a206c4d7176e032c2f28bc5081a3d5226bca4d019617942e28f5510da02bc20691fb16e9103635c919328624a2a1ead389177d03a63e080fd01d20f544d49119134203f44d685e509e63d5454a93d10f9a41fc98393310e322ad434784d7081a2aba1eacab301960f543468bcb01ba42d45be468da796287a1eacab315aa4cac79e83d504563b4403a868d1af10f5606e83d495ab17947aa8a9515aa0c8c5a04ad594424c1c43c87d527892ace5598bb918264d2c5b24ab397063cf4559822b1da201d46bc809916752ace06e90b513d9) (ReplayFast.packedGroup 6 0x67c79e41a781f6112407c84d6833f01c469980b329b235e40f892331eb104d665d8cbf24760bec22480711a6602cc100412d826a044e07d823c819b021400a8113019904ae03f8d78822703e40958113197632fc1808113051e3b44a608cdd228217aa089c11301f204ae07d844d09ad044e1478ed101f232ec65f812b1e7a52d40968241298e044c2fe935f1eb64efc3498219066251945bf41139e7a3b4407c82e7197632fc7aa850f089a02b46bc81ef04da027c9f481a70112139c38482fd1c3e044c08a8fd11f2d04b6226812c825703e409e82e7025617f40ea91411d3a3b4422a8e35232a3d1c91687890f3a067c6bc844d015904ae768845501f20b9c65d8cbf1eaa0ab40ef8fe91bc64ecc7a3812b298e1a7c7ad846f043225d2095ce9d06ce3b44206812b04da393c80542ad889a48ea147c4550c7e03e41738231055a0ccc74e828f271e35e2199ccbb197e0c060408f98855b19b47aa428f851e06fc71a817d02fe059c7f48d331e9e399ca1b85391fad0a3e03b813d139606940fb87a11cce1e340b9816702e23d3c71a8d330a724a52136ce9d036a178441081df0f4205a40c181810ec2399c7a788351a6504be73385c31f5504b63839112819b021407d80cd1da2021407c812d089202b46bc8fc711f104b60668ed1120a005404280f9197632fc22c812d026a09b49f4818f025e131435e82d90dde1bcc2a685a11f72139c180840320bd09b682a8459120a03e465d8cbf063a09b426286bd05b21bbc379854d0b420a3c6bc934f086a0ab2147c54d197632fc14784e705f61c2c7dc8e9d0c6a04248728902851f32fc201840528c23d64a3481f31eaa190c5a8426d8f6604bc55d8a931582440c56341359f8e3b42096c459019a3b4400a808501f232ec65f812d082a1c1c273836f026a04bc0c7ca93043a2b02097cad5043a2aca096c459002a021407c8cbb197e090438384e7031e0dba066c08501f203ec066856d019a005404280fb047606d41af827d0666415407c8cbb197e0ebc79e93e90862139c384870b025a35e47588009230604bc7a7826d286e2f5455d426d9e3e3fa43528e3504da3d6a097d131182a3e3c5f58f5a825b116411d81b504fa0ccc78f9055197632fc04b828f122604b42618fe9294a461c2e88e351e9e34cc0ca8f55245e04bc3c886350a6a1d947ac855910ae1bb46cd8bda898708ec0da813d1e8e16bc71a81110f121e4c7db868c886303ec11d84e5039a0c0a1d7c0fb047606d413e83331e3e03e41738cbb197e01d46bc828f08621c62147c8ad1575033600a808501f608ec1af905501f20a3c26184490c7202b47ac8d79075e3cf40668fac875f09f40da813d05ce32ec65f923b1d3a0ebc8238e350f421e343b0811125423d1c73383db05520ad415994d6851f415407c828f1e7a03344d789971352532c4d6428f81f608ec0da827d06663c7c1738cbb197e01d46bc828f0e33139c17d82f91d3a3c141d782531c690ebe0da813d02fa059c0ec8d331cce3d5401f81f71c290a3e03a8d79047606d413e83331e3e04f421883af098a1af4379923502fe52947338e35051e3d1a218c23b036a116403a812d1af209f41998cbb197e1c647f494a5230e065415a82b30a1e10c42564719847604f47a385af1c6a0a3c346ce67246a05c414445af82fa05fc144428f836a04443c48793051d0ebe1678a42851f010c1478124825b09f41998f1f027a001c01e80d9025a0f14733805b031605f47a78e35225e1e543c581111e8e09b43528f5a86bf0054042835f01f210541d7856d8892135e05688f91af110561b18f3d17222a845498341158d0ebe22c8015010a0d7c07c8cbb197e1c1c27383af06df1c1c1b743af826a0b7c78f8f8726aa49a4557899c86bf03e465d8cbf04821c1c273835f0892201491d8305025646b42da89390bae006481b435f997632fc07c82410e0e139c22c835f06df10cc39e435f88b203e412083671976063a19dca39133d0a3e0fb81cd1d3909061b383631e7a2a3c59b8aaa831f04ac09ace4f228d04ae1b382df235e3c7a042c18f010a005409580f7145e04d456f80f7224e035c65d82410d7a131c42d911d211d09067038240826b03dc1aa8a2f1e7a415414794c523b6521426091cf1e8e0d7c1978134851f3cf482a827d051e0ebc768836f06763c7a1d7cb2d044252fa1b7c13d0c7e06240b7818702f63d3c7338d331c6a159c956879b102a1f2483683c90cda198c22b8f551eb2109410185c30c450a3e1188b28844f0f2422b412b810a03dc517818f010a00541478cdf02563e6c7688cbb197e2b7ca8084c70266399c59094ff1e7a0dbc3e5908b00ea35e41138b331736081437c94bc844f50245bb812326322c7a095ccdf075e16c47a786cb0c7e1054113813d197632fc0b7818702f6399c6998e350ace010429f85931b0220b43c9812b064e3cf403a8d7903ee517474e441584623b44a72821916f213245bb4227a9ea3b420c7c085002a03dc113912720aa063c5f78b4f17e61864a9f418f81ee063c1aa8f3d20aa09f426b81b51bfa3b441998f1f0676521422f433b86760cbc4f9433b859e309a199c18702f606240b78d331c6a3d3c733853f0ace515a113c015010a135c0da80f7031e0ccc36582271bfa3b4419d83afa88e3c7a19dc13d030e05ec0c4816f1a66)) (q (ReplayFast.packedGroup 6 0x20bc3c9878b025200047c041399c6a3b440188505027222ec74e82a71eb2195430441398a0a04e47a781570bc206d40ea8e9d054e3d6432a87b908be35e41e483e703ca01dc7a3922d132222e43c484e91f121e7440c81a30fd6172c20942a782723d3c29f8157054e0f241f392a51e8e20bc3c5922c854f079c09c8f4f0c8a055c22b91d7084a3d1c7c99335245904e633394b68227044c09ac66d1c4904ae936926082274504089411d8caa466a089cd331da238d428281131e9e04741e4812b25f648ba095c53f02aa1e4440a80b3075d047671a853f1a663b440aa845f0caa3d6409a8f47286e4a94417878b022202cc0da85eb280a35e2089ce351da2152c333811d036a044a08ed0af1e8e1524282866708be0f240aa85e1252a264445c878909d23e243ce881901661fac6bc841306de0fec7ac8c8718623a72051c015023a028c9c38e350256141471a81391e9e05145974241854e12b2095cf550a0a04aa0fecf2b1af104ae01885451d3a06fc2a185c702723d3c09583c907ce3d1c1af81111eb205863c88815081904ae09c8f4f0062151474e845f0cc63d642b1812b264601bc6bc804d1e06399a095c0310a8a3a740b882311cce0254781812a827319cca5b40a3823a0054768813901464ed47a7814b02c2399c78f804d190504bea47806f07be0fb49c940a38a0a3b440188f5525223d1c2a090771d3a337405183c907de10547a78d790c8e228477687a11cce20c42ca856121cd028e01890771d3a3b447aa845f08ae10941208d79025e22847a786770f4218ac3b090e7014504be31f818525a2067c32d81d1009a3d64a33812e82733b4408e8cbb197e38d409c813d02a6055c09f8f1f1e9e399c0268c7128860a941f09320833f00c464a41399eaa3b4471a811d002a04e41e481c50a860f9c1f78f471e9e04444c886470f223e243b28815103616542cc88270a2a15942f78c6704d612d209cd15f0a0a117c22b8f5500623b4471a8425027219dc31384330c56100c65f81df25de067c7a383b10d4a3a8417e8f12833f35e47a78f551da238d40e281110f121e4c8768e67258205d40fe41398c7e0714941865b1e8e3d6408885c30f122094a2a8e67009a512208ec139006e04740eb819f07e304f47ef419f9a663d544858f4f03ae00dc2a280951d3a01fc2e38d79033e0fc473381f71ec621a47a343f183ae00dc04a801102ce046c1eec519026d067e4d88167240e399a08ec139006e34cc00a8ed1033e04f40b1811d1e9d067e01b819f036a22ec66e419f8a0a0f747688d3307e20f240cf84159eaa3d3c29c8ed10c8e00dc03f809503a23a742e384051cce35ec7ac8677254a158c0f3845b105a1094a4f440583c2159c2ca8815287d0fc676883f11a65100e92e845e87bb3d547688d33033e14146998403079242bc7a3802920563d641ee80411fde52343cc4403833e117c22b902b0c7e10947ac85c302ee0f76733857502da400a0bbcfef27f2515209ccd331eaa005471a854302723b440aa81c50f0a1e4440a8177079202cc6bc83dd1e9e191c952906d1eb235ec73343dd838a05541e480b31af201fc28290af1e8e26442588f891036209c8158f590c86160c0e281550f0a02cc6bc87890f2632ec65f8fef1fb6399c2ba80530dea029c80b85ad0b6a16cc07b80d707ba1ecc353940a82ef34cc00a81390a0a05dc76883f188be115c92d819e83fb3c7c9ac8e3482ef38d47aa8ed1038a05543c287890f260054282845f0cb63d647f78e67016635e437a817726b23c7a09cce351eaa32ec65f8139036a06fc1808e9c827338d42a18d330a0a32ec65f81390f0a10143c48791215e00e43ce88250eca20547a785451d3a07f41e483db081a3d643318d5308b635e42198d8507e2399c79e857b10d6139c711863483fb171c28286a508be115c7ad863f0cc610947ca8f5909da1c3c2b1840d1f26164c30f84b703fa1b3443d41399c6a34cc65d8cbf027a3b040a181590ce6399c78f845b08be15d42df8139077a100c256440d8c824a8a202cf470a0a34cc2a181110f222054202845f079226443c7876d004e3e24411877b0a0a117c1e4820d017200fc03244058c7e19cc3318f4f1eb20f449514403854e04ca1d7d2a51af23d641b7c6550f710d7e6a992b71af2399c0a28d85055b1e24088428fa00635e2136c1b5117d0906019804924b6061403741a582d64ad20afc1b50c1104d62aa91948227181c2e985ea819b05147a74085850644ba00ac085019a0054089845500e234cc09a81a51da2057c4d8821318621fb42f54213997632fc1808cdc834b03ec11b415f997632fc0aa814902be058c71a8e671e3e3d3c96a85750aa20a9415385bd098a512a09ac015010a033408981350349080622681a781f202b20d2ced108aa01c469980f9089a02b40cfc0b31af104d60ed845500e204d40eb86731d8104d60e681d71eaa3a742e381b508aa01c469982e71c6a1e1404587890f3a069403b8d7901f201d49e38f3d24f6399a096c0a31e9d044e08982391da203ec577411382263b440968fc7034e01c46998cbb197e3fe4a3485d11e9e50dc0b18af9043a2c42096c12d02263b4409a81a700e234cc0cf816328de3d3a0cfc135034e01c469994d9043a03ec5854135826a08641158afe826b0d9c109412d82263b4409681a7026a) (q (ReplayFast.packedGroup 6 0x15be22084568adb23749be456b9bf22a6a2b2cd47037e355a2a7c53f02ba4b84917407380e6423a28ac4652425144e1b7850122a61cfc24d813289af4c8c225943a89870efc1e1845688eb17648cb43cb806e024c1e5873719124bac91b893888633ec49cf44178286344220ac69720b9100e292857728d90fee99d8907043e2bda1f8c2fb12010fa685394110cfa139a1f0c50326890f7e3d880f483c30f7c6ab81e11a9d0f7e0f28e8687b33a8434f43cf9a8e35a412f8d3e879700dc049916c87670b648c443af8ad254521d1c6bd05b90dbe25084e30e710d7e1108944869316048f043338dda46b435c870311d50cae3ce931c85eb3fbc0f68ff6851f38040f381e51ae904be0268031025d0a361468cf702c638b2146c15702aa34b2145d4cf02aa04fc680428783da4a7a022d4b30089084e3e487ae83fb158c2b48e608317109430f4125970a044208ec54325261e12089d00f207501162a19444805b0f241d940158ad23c6c95c4005822600b402280151eaa00147a7811d1c6a075c092926b1a65049608e8e3503ae049473381731d3a102420f8f4719b607dc6bc866321c603dc11d412582ce198c11c411d82e63a740df811d1a664adc7338145256e399c2b381731d3a06fc2e38f031af2012421d908e823b1024917878f0fbe503420f8f46800b00b40228015023a399c2b7865d1eaa10244858e3502e63a742e381bf024a04f40a18d33223e35e40218077108e1e8400281fd1e8d00160178004824b242c71a81731d3a06fc2a1856f0cba04946bc8d850f121e140888d331e8e062c0fec3e90a9d04960b98e9d121638d432e818d1e3e0494699818b223d049694a87890f2604920c6c189070a08f2092c04100ea3cf40fa8283024905ce2ec81aa823b00b4022865d002a05cc0498238805b044c01640058fba03fc1c788ed000a03146f1402d808a3d5401681b5023a063474e81bf08e9047601681b51eb23d540228015081207f401b890b1e9e14e420f83f1023907f671a8f55005a06fc74e818d836a0cca08ecd33023a3d1a016cf591eaa170c0228015081206347a785630c82496441b883b0f3a20943ee8213050e34cc0fe802d1d3a519c82386231af21094a1d402da5f2156c2ae8f5b1e8e00b46f141fd806605f47f28e9d208e07f2143c2131eb20054204925910761f7441b8793008a32ec65f940d1e8e0a2c7338151106a4a84a3382031af2105c0e582871e790a2e022816703ae3f72109cf59002a102492c883b0f1a20dc3ce8793008a38d49178d3304263a748238d790516399c0a2931c851705c4024908f08864c8a109c0150812496441d878d1c6a48bc6998831106e1e4c32082131cce051483692a102220f246bc8f470092461a109ce35245e34cc022817120a206ae0e69208831b06344858044831b3d54022818d1a66062c0d2c3ef00e1063671a85431eb2011400a818d1d3a069473394670082050c2b491e7025106960138543081241140b98d79208e1e843d2878d0fba1d943c2895302b23c7c20f8f4711da0e7c34a83c923a23d6a0c6c543008a32ec65f81cd031a399c0a1929513621e240c487931e3e4a8481e8d791e7a477c143418d810201140e6801502e626c40d592d502b23c7c14f82992445049e416882f0f261f6c0948001073d01f60da8926808f0d24952404582260634023807d002a3d547a78409083e011409381b520b23372093c5391da2191c20481a51cce052c2b3807b1d3a04060e89058808b3d1c7aa8f4f1da232e465e8f5900d6399c02281b5042501160f6814b0202158c2e1838f0a72191c8b59259079e0f2c41b883b0eca1e4c412851710621ebc09381290c421ac437f8593045a0cac02291d322b501ae019804d02d601aa0c6c047276a01f2037c04900dd01ee2e381e1243650fa023cf551da238d40e2854300fa0054204841f1e8e00bc0238f4f0c8e055c45991dd0f2211b43b288150a2617d42c986cb0d1e467a023ce35005e3d5476881c50a8632e465e85830272399c09f88b3117247743c4879109661e4c3ce8765288a3d641458e9d03be07844d892cf008e0634001807b1e3d0a2e02e8cb9197a02049328d7903d6010c9bc8047024a15ac1ec87e3100e0a341458f3d1baa3c1209cc04d02f2067a03ec07d0227108400a407d9eaa044c768807d036a337482c8f5910d204e2143c2fb262904e67a385411a66005420494951e9e058c08ed437281a0d24206407d9eaa044c6998ed1002a102420f8f470a8201f47a7864702c650dc41e940c80fb3b447aa811d1eb2041c2a8865b0ade106465d8cbf016635e421d809f09ce42ec7de407b8b8e15043c4878f0f221e4c3ce87df0eca04949678821074617cc143828500f601f427886fd05e9047620f8f470a821024a22883710761e4c3ce87dd1fde50347338f4f0aea05b47f381d11d3a22841474113802a108400a84091da23d5471a8543038a34cc013815511661e443b294451eb21e243ce8113023a35e445090591d39047671a8ed1038a18346bd8e9d1cce07844e5411381260052051c0532491005600a80a3026a044c09c81dd25a23d3c3f6816b1cce04f476880310a0a41dc04a8e9d00fe4e940f08d790c7e43b43cd87c925a23d3c2ab9291023a3d1c7ac853d1f263bb4153c425044d04e609c8112834714fc2b3906d105a) (ReplayFast.packedGroup 6 0x288450e834387ea266a164c0f706860b241a782db138e0b5c16d8485936a2ca44db434381ee0b2416b834f07120e141a18a0f144626b453b833509090d0e1c2837b071203ec1a782d70686282c4fe83110f590d0e16b862b168212141148ed10622266c1a18a2496834934854899b143a13b459ed14d13cd270e30b8b868c5718ac4d4448584521212369c31113cd185e1888004859303dc3698a7b0da60b2416a89c50da60d3c510861714e91b4e07d8b3d059209f41a786d31386287430b8a6c8da70b0c1a782c905aa491425c89b7143e494c2c686910da52cf6538871b87ea26b2164c2c90e36283259bc3112a4d1c6e07d82c9069e29ec51089ab14de41e48d042c981f60d3c16489fd141e491450442c981f60d3c38d8b3713360b244d6471b8e36287259bc7c7097244b4511471b94e2269c504871b14dd161e19a8586965320344c94b27a50a518a4e1c9c305aa28223ddcea31e1107fe09e81fe8f5b08a4768448586f63b6a19bc3370f7612143d64a89901a269a30bc3110c2d07fe10a812303fd24be10a8a891ca921664978931214107fe726885925964b247398ed703fe3582544c85925964b2473f8eef03fe359a440ce81134d0f0e1df83c308b10d3e07d834e8977026c25d4781a1aa45f21a7c0f706f61e041a78881138627cc4d3821507120e1482a8e811db522063c0834f10e70e144e189f3134e2ca450443d587aa2a22409cb37135d1e0607b878105ae0d3c40989f9135a271c53d908514a621cc5968a7e90e712e489f8d6d14ee183c10b858d27da4982409c78105ae0b0c43989ab102626bc355933290e71e0416b82c3210a21cc59389fb13ee22044f64b27964e432c40b85fb166f0fd453e4b2794aa4c94528487390261e063c08a0f0f022c9c4d6834f058627e44e3887314fd2c9e1a791c08f032c9c839878113ca26645088b33a10a280c596c5fb254d1e065939073069e0b0c1c4837b070a1e044c989b322c22722594c123067e085404c8e4d259235823c0cb29132e26bc3c09524965342142768b29090643e486889fa9653478c52a842d13f51aa63548a4e964f0d3c17046d3a0ce1b4a439c12305291e0659389988d7f26a46e889988c2f08a430b434f81f603dc16d834f0d7e26ac16d8a6f05aa0b6c53d84ed14fa434450646bf85aa0d3c35f89a705b60b541a78b290d7f0fd49128a71141229cc0678780869f01e416d834f10e61d2c35f917c90e70b6c59689ab165a269c16a82c3012626b44cc887313412cb61a7822f05aa0b6c5968b33183e2e645ba833f0712491a599c2db05aa29ec50684ed165f45344fb4b2d87ea032c0498a4c90e71abc4394b29935a50b44d549139d62244a431d3e910c52bb61498aec963b0ce419a8b349637203450147cda5da1f32588c80d14212c2ea748740960708cc986480393ee27144018a0c95ff2fd478f4aef84522bba57cc35527d11c8604e872095df087457b4aeda48a2e82572d02709cd2b8e35d91248d7f126c35f8f66849b3e441264adf8d0e4172390c61d0e411f862fe92ee8e034b2c96a8676851f21641474617870a1c0217ac63f0c2d05260a482f4825f05d409741a3828a068a01ac0350fc12b5623695309577128455d4aaf8ac62aba423d1af108d16b613285ac8b031d0c2c043fb836a0fea206c5390819036606c93fc95831c2c98044158d6e1052342c5d90d092aee24a92169567129c93a4aaf8c8245da555c3512179021e2818086953713ac8d24a958612428a547c1431f4126c610e864e92eb27e46e88a7e89170cc42454953a586279a403c86d1aa221da267c325100d122e3e5848b015e422c26784cd25e91e0e26784cd0f05249e276908092071194260944a8adb1d0c937856c9203432c7d490cb10321fac8e148ed8442472a0fdc1ef03f639fa475c695243a299a470c0cb144122fe04c821d1ac50db61b69148915b121c6bf4875a39e408c376447189e611c23f9c225221512ce0a28d0488e30e6c2598695222e11c227dc4f301c9134607c89ac86db418c1b644bb877612ec27d80cf0d5e13443f94869a69627aa42dc8e113e91fb63f68a7a909b0cc4a82484799823e1a30bc61717cd20f697e811e90432b141a18b8e900f0cf44ce4719a0fe1c62217c42f06ed118e231913a900b1a3c52547cd8bca2bb2277c5e506e61f3483f8aec85470a8c908440f89de103a3f6ca53019626b23f1c84d041e4cf23d9c84d21ee4f3a072c6f90d564eac072473d952a267238cc4f1272d1c3e2fd87cb29ed058629f8161245d1bfe41280ab084a188a366c00b24710a96045923084830a9412046b19c62351c0ff8e048d4f33dc676825f1a351a960148d8687e3140439b83f08d1b0304123462b901a287a313c4350111183604090d6869343541a444178aa64052145c4170516392a2bac16d0aa215d496a46098cf64d4a147d2c925960a3c85c443980a610e2146c28d1c1a34440ae8ec88c0f05b41f7803326c916e60f98ce08aeb15d495e80590b7117d60da81ae8be708142e183ae83eb35cc0dd8d56809f07d403a8f368097012c02741e183c252aa094c0010251105e14584171c1916e602b85b88ba3004482a863a8b97154480245bf8baa18d22dec3d11fad16be2d68e1704aa36722d6c25304d6371a168c2d11c0e28ca2c9cfa52915160646e81cf2359)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x81e75892f0819338ac8a440c781f6032407b89ad04160a4c07b80c9045e031c1038ae72a3e0d2c3158ab08417031c149822f0466032407b820b2a3e0c741a5874f24321af498689af133e266c40384b710fa2b7c35f422f819203dc4d380c9045e024c07b89a9135e26844cb861905922124429908b216245d42419260845f0cf4105c0c9040e03dc4d540c981920cd453840ed811e4eba064c29301ee0cd4117871f04f21f9437c833f0d7a031c6f28a1d13e60324536874f0009032604c80dd23fe186410e887f110622143df87a920d20bc410580ed047e048406482bc84f308bc38f8293067e1af419a80f7018e0d2ca8f8a6d22b227cc82086190132220444188850f5241a4105812104f20afa117c335067e0a4c1178a72867f0cd41038a6e867b08bc1494335866a0cf438f833f01ce0d3c8fb8342869f13ac529434397762cb45a1433fa10a27e45968a52867b081c19a829314f629fc117c0c706a208ba19ac33d09da0cd419f91f701ce279c5968a16867f41e49ad433585260cfc063834b2a3e0d0c37c908509da4f4c40b88190bf61fac83f89ed13ea17943898695066a27c21a1c33d05260d2c19f80c72a3e421453c89fb14aa026410e9426867f0cf410380f701ce204c4fb8b2d14a10cf614980c706a20cf4117c747071a08bc555433d840e0a4c19e8a7527a6205c40e80af109e0cfc51091fb13ed0cfe8428d6d13ee2944307833e840f081c538820701ee1c6a103c0f7040e024c365953a840f0fd41038342868f0a9c311434381ee1f3a103c34301260a4c07b83f50972494c40c881b104e0b9c83f8817211642c427686cb04fa0d9c40989a11112223437c86ab22ae4594348871710ca1b4438982510ac614e42f18679101e1f141a393a3040e509a1a1c0930d9603dca9d80f707ea1f3c25c9253103a213c1fa8293067a024c07b83671ada183c35489a1132e0cfe10e9138867b031c581429381f603dc14942c9843a186489c429385260b2419f8b9b1552039c5ca860117410b2614982c914110cd69db92e885930a4c19f861705920cd4063951f06ca266459989e4866b282c4cc89e50df2423484f42c985260cfc5084293852629c407b82c90df20a4c4f990f1134d0b26149833f14e50a4e07b8293059226b2149c0f7066a0a4c27682c909ee266a149c4ed05920cfc30b80c7066a0a4ca8f834f063a420c4cb84b70e42267c22589a2866b0cfc16480f7135d0a4e27680f705250b2606f833f05920cd41a142c9867e421419e8a5313f229fc275842d091e0b2425b8a5f0896291219ec33f09da43448a689fa866b0cf419a433f8c2e1d1c839833f082a270c5cd4415867e185c07b9073143a2a24538433f818e185c3a380f70d7241cc369905d0d0e0cfc4cc8a0f13fa2794276909b242a47ea19fc0c70c2e1d1c36980f720e6105412486d7135a27e419f84848daf1d1c83990a909da2cf44cd46d38c2e41cc3698a07141e53744fe46d38126185c07b86d314d2294c4d68e2713f11b4e83981230a16206483f86bf229a20344f346bf934a23c44cd461781ee1afc53786bf14f613b430b46bf81ee1afc049953a8d7f1afc1fa89988d7f0fd43e389ac8c2f283459789aa8c032cb459a45c18b82180460b45878b4229aa242cb052a4e3be46eb447f99b2330c2378c5e88c3099c6f9434f818e0d34a8f434394fe288c89b89ac866f131c57142e1a5ba0b5e6b68ed9224d056671e8f2902b234da164c97514ed0a4e4d786bf132d09e606491ee824713ac2748a4a818f03dc09182db05ae031c1a78485138d048e063834f024609e44e382d501f626b41498a2314f64f6c91e90f515d909e609182c904660d3c3a5827905c223a447381ff06f64282170c0fb05aa0d3c1708293984a0a4c5e342e185921d2c119834f06f60fd44c5898903fe428213cc123018e2a3459183f501f62c7a091c0c702460b541a780fb01260f5413c8a8b248a2a0a13cc3f51389048e164834f0586048c170827901f62b9c5758ab1066e2a9213cc9b704f10b86161874b01f60dec926834315622a942c382e0868709e49228311119e3c12170c2e1156242a455242e1966e09e654f87c71569048e1a7812301f61b5c27683f50f5a0d0a091c2e1059208cc1a7874b01f60dec926812311c607fc850885904f2247a0ffc51b022a1f82091c74b0c2e0d0a063c2c3069e118416b81ff135a288c58e8a0f13f2468409187c3018d07fe23082c903fe11fc1a7899b0c571d3c30b447f81f60b5c1a7847f067b1b5c588833d100511fe07d82d7069e0cd631586d683ff0dec3a782d704660d3c04992b129fa1bdc316892f05860b5c07d837b168204f44398b1b03fe2794502833908fd07fe19a81ff0da6549a5a0c9e713fa0cfc0ff46d7943a29cc36b8a08900713b431586fd01ba41d4588462b89da289486889fc88c3118453d8461135a03ec1fa8a7085270a4c5cd446181f618ac2308093100626aca9d84ed23ee204a401c0fb168249144d344618c560b2423089ab059218ac2308093071203ec16180dd2a76200ca01860f0c5a124452e446181260e2407d82331682491454b831108c12d061fa953a900704f452889f7141a200c241842c925f04f44cb8999024624ba594cac91a6526de2769245135647dc53e47ada3ee20345cf434386862882315c0fb069e) (ReplayFast.packedGroup 6 0x249230bc2790162046c298851f0d36027c1c98f711bea112c900459b91aa14b4293859b0c6a183c08d80950eb609e4058820709720d7c04f83f50c2e25b44728509103210ec83f947f27aa24ca095c12b2271185e10d84b924a6208c40e87d5109e45bc39491391256415448d459b812a02c41af890525e210a604b89d6840f09e4058811b012a25bc4c58963096210a43ad898124c2086c40b8819103a422c83f884f01b64c1c89c898d126a183ca418206885302c408d896f04f2258c04f844b12b22b8449d4279813e111c13c435f89d213b44b8427982362b8408d80950eb614c428f869b0126039c1af84288163046c04a85310a3e1a6c4bc897d016209e42cd89770eb6185c0498f7d0bce039a30bc11b012a250c2cd8977045625e405885310a3e1a6c3ad8ef10a5a076c302459b8d1209e608d809512d625e405889430a62147c34d809f0726257c13c88990432166c225895518da0e6c76f459b813e0e4c7b8839b0896255213cc95f023625e4058897d012a14c428f869b0a5a25dc301875b2181025604a8279023625e405880c70a62147c34d809f0a5a149c31586890c0a110c677427992fa031c07385e70bda25dc344895e816f046c5704095818e14b428f80950c0a1aa4073811b04f21d4405b88f30d7502de296851f0c0a14c408d869b013e110c05b86ac87ff046c4878980816f046c2f38987130225b44ab86ab1bea243c7c4859b0c1e206441192f120fe1dec04b8829038e02da13cc0c7012a1aa4073811b013e18ac4de844304f2179c4c0896d12663e2437e83130e32206213cc4ed023609e44c0896d1266243c7c486fd232109e608d827912de185c49a427989da12e4284881920fe0ffc13c89288d7f1b3c77446bb8a62046c28f869b0d5b2b847be46a992e202544c280c709d2046c4c580e7013e088c7c4881d109e18ac221895b27ee183c9788097260918ae0639434812b031c007801d0d12025227bc5111ed5122e19f838b1ab508ee18e873b0d8a121a08dc8d509ee223c08d88a9013e08ec22688c10c562364198848b279e039c04988b1165a2262315c23b236e13de08d88a9013e08ec22688c10c7e226410c88d509da13dc45b844b06420c34a2788aa89ef046c45488990cf2235211dc23b023622a446488d501f223049e988230faa18ac46c89bd09ee2292315c8a911824f4c40b908b01b6226211dc11b1152232411d852d0a3e235404988b10c06179407e83172659143618b8e5289ef45bc44c4467861a4d3211dc52d0a3e1814a1a809f121213fc1cb852d08ce007427381af023603f4073835f072e119c1ca84f727ce08ec31583430e5a4bc404b80ef0e5612bca12850c89ef039c08d875704760d0a11cc1c91c25046e06380e7001e14b4010801d0a3e005c08d823925be03dc1c584f7236e1814592833e89ef027c27f88ee8473046c83984f70236031ca1a82390d13111c04f44f781ee1a2208dc0c7001e007404a811b0e8e13da08dc11b20e613da08dc09f09fe23bc1cb80f7002e007404f84ff08ce0e54053811b1c46139a08dc01707261aa400e8021018e003c96f80e70a3e4ba46ad838d00f2046a354c0c7013e14b428f860b088e181227bc0f709ed1a2611a89128cf30c5c961462b92ee24c44be85e71e0d185e258868886bf088c1af43438686337473f81c11dd5178e34a893a8b5b048c28544f7813e111c489435186a22a445a2833116710d461a8832d175d0d4655c832f15590506276907c81cf039c4f1835113c213b42f189d109ee224c2d686870c2e206483f90a5139e3f6427b835113c213b42d686870bc6274430b881920fe42944e793e723da0d644e6860113be1ae466f9471238e3fcc42086e10dbe08ec0a04617a7a60d42300c4b925fe4eb22d6c89313c2178c4e884f706a218044ec84b11f12206440d907f104e16b44ef868f27aa4e844e78fd9139916b61a8860113b23e2441187d513c2178c4e884f70d7216b44e68617061a273c1ac93e719c6471c07a85d909461ab230bc5e313a253ec4e545ad86a218044ec8f8910461f5444989e10bc6274427b8fd90b5a273a300c60121be277a300c9e106a218043e389cc8c03224c4f084f706a23f6492289ce8bc703dc27bc35109ee0fd44ca44f789ee277a2d6c30d266d13de2d684f70bc621bc4e845e3a0e6278418889ce89ef16b427b89d10e8e001227bc4f706a116b607389e2899700dc96983ad0ffd039e265899506a21c7c07389d5165a272a27bc5051f3d132e07b89d106a2272c1978907264e27821b2cd7d06e90d464ed8f8506a20d9419889e12982272c04c8462882b0c5c78f4365882a276a1a8c9e3099627444ed80f9132a27841b289db06a21d144ef435193b6105427b89cf099627441a889e089ef132c4e889db20aa03e44e6899529520b147fe44cb81f6276a231c31706e61f2c057908b08c50dc6276830d06e1123e36a8754890b2cec6bc442d865e1c8426684cb228612348b3441581f226521b2caf513950d469a589ca869f048c284434b838e06ec74a8e9b0d9e3a2a1a1ccdd0372071c757433f99220cfc71f81c11c110cfe0de81c91d5d0cf669b81431cd10cd663c8ccd02ba3102178c1c11a850af6108933885274b646ad427984464c3a11fc48329d508ce6e285ad04ce09446cc422f8d764e72105c09916cd)) (q (ReplayFast.packedGroup 6 0xc3c18d868b26262f1c07b83f5156d1a2e187831b179d1a2678c86cf1e911a160e08e728cd71a143358ee28d0b06e40e38ea884f309e434281c1113e544475c46859cfa39bc3678e768cd7070473b462b838239ea195c793065506be3a580c7116a18940d740ed8d7a0e4c15f400f801e03b230bc00f24bd180600787808bf3003c43142a5801e0a921a4c00f06910f2e00783ca87c3003c1f043df801e0f7a2dbc00f283d16be007921e8b37003c8a8458b801e540a29ac00f0bf114ce00793408a63003c85f452d801e2aca294c00f0d09149e00790a08a3f003c9c244f7801e396a267c00f240511be00787b08853003c87f43ff801e3c921cec00f255d0e5e007945a872b003c9ef4393801e3f421c3c00f22610e060078c8886fb003c8f94379801e47621b8c00f1f850d7e0078870869b003c86a431f801e42ea183c00f1f710bbe0078fba858f003c29a4023801e008a13fc1b91d1909e677186bf1d7905660ac827902b605746954279a20a38a2130c1c11ce9094e5058b8f0bca2e22128ce11058e0b344ff4233899e4e9c563420791723dc20a0cfa50d721d6a098ceb31b6e11bc753411b95aa299a072c52b237a4ba435140e181c2039477a82631e590396070826f04aa3c32070cded1b92095c6e9409f801e51cc006c00d013d008627684b901c900364698021001a04c408d888b1146042c083810d248a050446680e111ae1d0c05890a91139046e083810d0236228a098c021040e04c49f4831d0216041c07088e70a6614bc2948521210a25945968910840f008409892210dee4fa418e85330a5e042c08385290a422be4070892312220b1484488870faa4332070c31701c104c605b88d681c3201c27692c721c21784106801a801b04c4451800d0042038428280b70eae077e18b800481c304c4010800d126e038447389830a0a14cc29785290a42043448881df016e1d5c4c786350e4e18641288f1083bf042c0869111131e49dc1ab8923033b0b1446540e193061414299852f0216041c2948521021a0c1c0708757122218d419786191e2239047b2825906aa5054491413191a604c40108141061a13b45b788c482830c7c190832511ae02c447d41318042041c086888b11a6046e1b882c3061a09840a040eb833a0c2c74e40e182160434183898e8043008445e40b18d8a0424086835b01ae0b0204ac2d90479008604a80b7013e02c43a288a301c20c8c01040e181f2222a05bc707244102c6083810d1c3d025604a809f801a229a04ac8bd01f2222c46b88d3062e1c3c44b4021919a4194469401f846616ba00dc1df1ab6039a006c0c701ce042c08680b105fe038429781070a4202dc0068021012a467470b81bf0cd63a12006c00f0216043417f85330a5e041c00f800d00360424290809f11fe03ac1c38dd90262245c13f8e5881d7042c08491f0816f031c073810b020e02dc2f540e186360c3c49b40b78216041c06380e71ab6148429786050a661d3c9278eb48163031c07385330a5e042c0838521021a03ec05b8d5b0c0a02c43a7837d249e0972058c10b020e031c0738d5b0a4214bc30580b106360c3c4bd8937069a421447340b7818e039c1c080b10636234a058c0c701ce042c083810d1c6a3c1474e85eb04a606dc1bc8afe813f042c08682ff02123bec7418cff1cad025601080c701ce0c3c08382ef1bb20e1c79e4021818e039c187810b020e04347418e0504a63a2c1c3919c803b146492b40178f961f4c05790b128a203aa007c8d5001e046c34588c10042506437b801709da007444893ac803b00744544021801e046c34580fd003b0074007811b0d16230200ec01701ee0fd4447401782362342007c0b7013e0074010800f002e1124036851f0a4e025408d85b7016214c434d83931ef234f47b88f5b07a2256c186892929e22432010c01d013e113401082070a3e14b404986028043007408d809f012a00842249390804302c41b3811b012a1d4c00e89090a62147c34d809f0892008413c895712b2256c2f280e129e23d4c186892884f30074484809501620d9c08d875300420e4ca788279131625c44c2858b073613da13cc0b102360e4c13c830d06be17948628f41073625ba1afc5310236147c34d839312da0ffc60c4279823624cc49a839d1259008628f801d013e1124058853102361a6c4b3802112c625844a8858b1e9a0c34a78892a816302c413c8948840f081ca1a4279803a031c4849434816302c4103862b127d081e484801c8163102404a801d013e18ac224811b128e250449e839d1289025600e844d013d007608d809f012a02c413c801d1292251c4a0893f0d1e24ec49e844b012a00744a4811b128e25043478279127e14c428f869b0a5a180c3ad90c11289007600e88988043046c4028962803b09e404f8393072e0e542cd801d12e2259c10c802108824e3422586632992256a010c0b104320d7c214401d8b36081c13c80b1003a292c34784b9013e494c30088171032246c845907f0d124f544b49309125500762cd80b1040e12e41af811b013e185c2258509102e422c344801d15c202c41af84b90a12206c413881920fe20049d08021127624b46b6891c804324a46b68918803b02c40078021003a005c4b9892512762572344c32f2279185e2cd82070162025408d809f0c1e123c31686171bea) (ReplayFast.packedGroup 6 0x45041a1485982ba31da3f9c0810be91fb63a186b9098a0e5c37947c18e861ae44388e330a364a2c2ad866305b51d7e0db914111511d363a291ac8e334eb484b86a88d9b03e456646858212228a15bc87d0d0903b615b80ec81cb146c07241ff846207fa341c23110b9199601b86cc85b74a1400d414f85b6031a042c14f010914ce32a92aa816302c429945f781621c622d7c683113913e6084888689ab17dc42c44d382ea4422268c10d0cfe0b1a1e5c107079501ee0dd807a880b052c20242a5811e0a92240d3e90b5d118e240846309a1120623180f908a614143f684810e9a118ca638a0e89030cc42318453019e134c240844d14a6104452f44d3819e134c2318455089a29141dd8a5e89a713e426a84d31f3913e627c86b30ebe19923a6c463138e08943a6833108aa1f04031844d14763b3c16690fa8f8308943a683310a2211540388d351a2e01d46728099013611344f7474d8a22115403880f91326267c56487f30cc6113469d89a30c3a265a231c74d0a22131422680f908a602b423189ed134208641978367013250e46bf8d670586393c7e5446381f2118c198832f132d118e3a6851108aa118c262844d0df203e41b380ad0e3e0fe46bf8363298a01c4672806329b24a3c4df474d81f2114c28287c101f226ac3a689f68f8322343e0474d862e1c3a231c0f908a61d34455844d098a118c18b84c9154653140388b2888c70cc437c8a3b0136421c50094c51376089423148b1a6962d723a6c4530e9a03e4455c505067522a662a88a90372070464b48a9991a06ec65748a784860b7a2b5c56b1bf22b6a1fccfb307f2265a452c05b0045228ea158886913b0bf4a9c4899913228d41858a2291330c641898a12912f070c632889398e6071c63541c39126070c0e48c96912732bc0e28c8c912331f463f871118f5221627184e1110a3324655488f9a6634f43888d38911b0b3c082488b811e0bf415247c18f82265a444c88b111a2224678488d838a071c67b488b9a2a33ec0e18d2e91130724688488780fe014c0114885998e33142734881a16e03f243fccdf01f921f60c094928baf10cc2eb48738f1a22ca386caa120aa2ab20fdcebb0c823afa0f1c1fb1aba078c6b3458b8d061c320a9c1531a2514d6006858b0a69194e32991850ea921c63a1852690b713cc7c647239c46115a35dc72301b919ee70786bb02ba382a29ac67b249d0a8628082970542425482d8534866700341a687390666472235dc1631c1d10a614b84288d0b00cc97e86d28c0b00cc3e141418282471a2ddc7432561155e3a194bb06a6414c8c6862d1f4512261ac872f15c911de29c856702a216521b6c5570c090d161a2836d1daa06e474f436d838e1a121a2cf371d2206ec76241b58a62145206ec0dd036a29b206ec0dd01f226a20dac36d0126293c1b680c714620d1486588230faa06d450594fb13e906d61b680c71462293c86588230faa03744d48345036a29e423b80870b7511de06e89a9036a29e41ad80d701ea141427187b923090db653b836d036a29e406e89a909120d6423b8a1e89130db406e89a914ee06d453c850101f211dc50f93e70e0e1f4c3ad86b90fc203d425187ac88ef03744d480f914da28c423b832113e911de4808a4f044213b41a2934911da1a1c25884b714ca11dc520436d81ba03dc4d4434581ba26a41a28a7706324dc21a2ca77018e0c5c51842bd9f121a549dd40dd857a29b407d89f514623f1c0da8a79057a29b453b831715ea0db453a8a0b0e8a415450f80dd09110af653b82bd14620c5c4fa8017865a026400b947c857b06d453c8a77018e0d1483982bc868b0fd453a42bd90b6287a0dac1b514da1aec53b8a31062e03e44d4870f13e906d653b81b5018e03dc18d89a913ea0d1415e41b594ee28c418b92c313e906b60da81ac860306d4180486f836a4d5a265c1b509950a4e0da829281cf2c9c073400f801e039a0ffc1ff01cd217642e80e68bf317e407340c7818e039a408c1b5102115b60da856c907b06d441e42a5854a039a432c1b525cd18360da860c822706d40894863836a412242ccac101cd214e0da93128b5f16bc073458b8b16039a29ac53501cd21460da9508908306d47f5483fa8de039a409c1b525d5203e0da92d2901b06d46d74805836a4b6228fc51f01cd200e0da916c900306d441f411f836a047a3f2c1b512fd1f8e0da945e8fc306d467147d3836a508a0d8c1b503611f3e0da91708f8b06d48ef43ad836a0eb23e1c1b5246d1efe0da8b3e8f634f0c07347ad836a3f323d4c1b510a11e060da88ba8ea706d4994472b836a4b42394c1b51fcd1c9e0da93148e4306d44ee471b836a44aa38cc1b51fb11c5e0da90588daf06d47f946d5836a3efa0eec1dd01cd07660ec80e68da706d459241d183a2039a0ebc1d701cd076e0ed80e683ab075407340938126039a047c08f01cd074e0e980e68397072c07341cd839a039a0d4c1a901cd022e04580e6823306d408c4237836a08da2fbc5f701cd08c611880e68bff17fc073460b836a182a08ac11501cd17f62fe80e68c0b06d430246d1836a3e6235fc3190fc51aee07d8a6c8d5b0c3c002436d864e0db2354c32711b50d9641191cb0faa0d92246d31f091a450a0dbcc550d5206e40db8c6a8d5332340de8c648d1711443ad42db85b601e41c481b5000a))) (q (q (ReplayFast.packedGroup 6 0x121c3f441b5813e074c0da825b04be096c0e9801c84bf505c351425b836a1d1407c809f0d721cfca07874d0e061c14351851904b60d72117c31b113506d63a284c500e600340e986b9231606d42db82a104bd06d63a286b923161314039809f001a074c280823d04b20dc4291822f0af206d48388e1e85431d140e98073047a0b6407c86b910e1097e2c3823c84b701cc00681d30e8a08f431b82d9226a16da00fc01f1b8909660bd87d284a7097c1298c5904e231a2129c25b04b23142039c2a1013e00343a284c504a601cc00d808105720e1c20183490bae0fc4a3b818c870f0dec00d86b90a02462c34b837905b651d491d841905f50d2615c82a100e6006c0e984451f810ae61508073003602043a286b9281e1d3438281b2831f1d34272800d03a61d1435c84c5226a1bcc27b85b70ae63872039c745098a027c00681d30d72156c15c86f300e61d342db87030e0a1a8c877885302d20d2404983c280e7027c2ad850100e6111422484331fd20fa2039c09f098a1ae43a282b90de6156c12982a101f600340e98501070e11645b5880f0f2e04f416c8169282e1a8c039839501f210c41b887070e6e1584a108487078e063c54a89d2878f359c7398e4d1ee63b521cac501098a1ae412981d3070e116403984c50d721d1415c86f3013e0e1c3cb82d904a603ec3a2850101f210c447c87070e6e22b21c3c2530a020f2a15cc09f0ab6094c3a2800d03a6140415c85a10b6a16dc8578387079611621c3c43307d10ae604f855b0e8a003437184c50542074c35c90ef100220fc29285b7203a112423a42538e8a138c958831d06de1ccc07d81d31f8e074c35d418f941608ac598818f04a622fa150c1d30e8a131421093dc84f70c5c13d429b85362f4c1888ba285370c5c1848bb484f70c24511418d86f60b6a04fd1cd127200340e987450d721314280827b031a027c0c185a10b560b64267831f0b6e0dec1c382b908d24254123829b002600641e38529088a0a821bdc5d90b9a006a15cc745001a24e404f85a10b5616dc26791cd030606340e984c5070e18dc84a844505ee0a869ee801a813f063413d893903a61d1435c84c505421d342cf900520e6415428d851d013d0a860c6827b1272074c3a287070e0a0ae43a284c50e0a1c1c271818d04f6473449c800d03a6140439b837b05420e541e742a186f614049ee854b10a2403415091690ae1167e0e9874d200a406c2e5851b05b50f3e16d835d0aa23f521cac50101e20b6c2b885510b6d0ae6719901b0b960b6a0c6d1cd1272074c0c6427b8e8a074c49c800d072a16d48e685a9099e0dec11e859f0b6e131422793dd0d72140413d801b028e1124218427b810214a20e9c74501f603e4229844d0a0200341cb893903a61c1ca3a91a311ba02b4312827b206e0c1491d8c85057216f412fcca318d6097c62d42b99892311c12c8c4483a71d140068397127213143f6845501f603e422987c106ba09f4a62829f052e0f3c40281d327660ae481681d501ca0b6a2dec56b062e23e229bc071015a23e45698ce083a7074c0e590ef0a56039a1e7c3cf0e8a00341cb8939098a115422986b92766230400d928b26a2195429285b6879f115403880f9089a02b40068397127203ec229863f0e3e198c11b91a90e0643bc9d982b90d4614dc1e785bd0d4e09646c98da11b3e339c6ca81512a2d1a9e6e58ce91b322a3c6d345bd84b609c47018e1b1bee38646a285bd19e50f3e03886a7079e536487286b124e63c02460c797218624e245cc45301b913d60248022868313d4359834123a646aa459c1670479224640781d6910b075c0bd886f870a08da431c4e303560c123d2c46525c91d9629c856700f5051e0a39497028e119404991a68bbf218c669456582da1ca21bec08b0045069e0d3822504522fa20d3cb0704562c620a3c49f092a051c48581d729220fca0a3c86f028e22cc0634147a28200dc437810709c61384234849f092a051c1f994290b6615441be816d023e07442ef85650f7210ec0d34565811615920a3c86f092a4ed44598b6b18aa041c7da805d228200dc1e4846b0942022c011803d238a01343cb90090a6e051c28894db05ca0b44654414781fa037c0a38c57191a09d464d4147828e32bc62e8275199d051e23281470c7e1d946218c4904ea312a3b2c5c711421e943b285ef112222140a58eec828f116c0a384250246142c411877b016a0794450807728820282459cb6b0ebd21be083846b092a024c01b8117023e15448e288b290c7071c64f47d382fe1bca3d4c38b00091ba63e987a88da731dc63c84e68c1738a472186cf1c79109e2138385186245040638427071217aa213d1410e6a154c063860b0b9e057c437924f0d46429c07284c12456465490584a71e750a6e37484ad05361a3220dc03710c21b4a0b2c165084d06de1c580c71172218c3a788c1036e318c2a9924f2392106c437486391722304063815f0846218c2a9941091830e2439a411ba43a046a45dc091116522e61c5801a916f01fc046914491670234011420b84162a5c04e8ad68edf0f44a0680290edd229628d811e8acb128c24f846b11490bc66a4856503920bc46a448ab900a0cfa451d27115ba027454e489d8f8a0bec3e7c7c50f9e139a446d49b0232002c8184887aa563b1242ec85d0bd521c6728873e90bb) (ReplayFast.packedGroup 6 0x203c7a9415b806a056c0e841cb80d600d20adc0350066050c765872b1e92158c0ad818102d63c6473181791ae6072c7a99011105a1e4c77b8c3b1e6e3bfc17b87268397181401a4179806a43b43cd881520221f0c7a9415ba92600d20a1c035028618bc0e54143825e00d474b815b02fa05fc0b38d2f1e92398c02081f902864ae43cc876d02f23d041e880251bb905e6a4b80348287075c01a412f827a050c0978034828704f401a8ecb028634bc0b185951e92074441f4143806a3b2c09e806b00e2398c0a583ef1e9104be2d78125846e075a01ace2f006a04940a18d2f009204ba0adc5af0cc904be09e8caf1962067c7a4814502b604bc731414382ba05540a18178834b139c17e87ce824b0a1c73181a5003600d46578cb104d64e2c6978301024909ae1438e63006a069403f801b070232bc65880ef0da2024c09286271a5e01241354287806a069403f801b070232bc658805311ee028c077843504d7139c36a888b039d04960d28ecb1c5e3fbc8198124834b069469780351c5e18bc0638125039a1e243c88e97102a0cac73190451e9214fc2b1866504623d5413585970d964cb4a4e426b87920f447a0841f00720ec49b9845e8387107c01c8810834b19ec2d78187203238bc6ee802b0b5e0e543f883c907de3d2429f8563172d05e67658f49208a398a09cc26b1e3103fe0598d72806b35cc07f8ecb006a02cc6974125a45e04447a490af1e8100d607f8ecb1c5e00d401e804d1cc604fc14387950f1618ec0888f41083e0f9ca198f530a76377201ac035006203fc00d8ecb1c5e15bc7a4806d02ae14fc1e4845107ce4a9430681251e8104be0978f18806b03fc7658e2f027204f40e18179009a3d2429f863b012600d47a081110f22205495283c90349070e09c813d01fe006c0408ecb1ae638bc7318043050e1e543c5825502223d0420f83e7034b4cb422f413981fe3b2c6b98e2f0272398c021813f050e1e543c581a502223d041f38070834b03fc31d4139806203fc7658e2f02724d947a483c907ce14fc0ab92a51e8220bc017878b03863e0207fcd731c5e32bc65880ff1a5e00c434481cd1d2e411c3d0878d0ec215340d28e6302724da40978f4907ce3c6429f8f4102b600bc7c0454d827a05c42a641a5a54205140d28f488d1316bc07f8d2f072a19ee78c85499c5e09ae1358ddc81ff01746b98e2f1a5e009c01f80ff1bba18bc0e68e9700ee411c3d087a30f1a1f749178f49215e3d041c7854902221d8c03180c5074119967e48f548c5f16bc301c7e31ea916be1c58f548a9b4a8473144d18a9a13422cac16302aa3d243948e2e8adf19bc7aa454586b2128c25087e101e90d9e1b382df0829125e32a92f708ad06f663b81bd1975122e453873483eb07d46af43858e2e0cfa178c6630479098e01b880f293652847a6826302f63c5c1378dda84c752848a08f491d9206ec74a8081006e1d4c4078f4d195632b440187070b5e3bf41318dda824f159c0938594836311fc33a8497070a0bc400d92db112e11fc3aa808103621eb223fc33f01021b543e2825f25c6139a178c4530a2211549d991bb09fa0bc42458a4b067e020423f86d085e303e4229886526f613f4226856b05e2020462786d08917144427e85ed067e020466986d0870b122c31783850e69125e31d86750c06125c37584a1094e151404686d1067d151637586b70d7a19942a2833e892f180c31d86751d1e198c26284c7092e023403f80830add125e24b84950c7619d433d87ad067d19ee31d86750daa0cfa301c6030b6221bc2d887290c77006c317c08104a9180e2d887290e690f0e33d83c289eb00c403f84f48b7b16f47bb8f750c863b922ecc4190bad172e27690fc8b7b248477586410c8e3bba2dbcdef1be219046f5452f8a4214bc30183808b57107c01c87808b533ccc13a8dd68b430c7424387072485167e0bf94868ab74ac43818073020e149c1af855b2242024c0eb927c8af30204401865f03621d5a176c72505d915ce337845c8a53071c0e08daa87bb14a41ee4279803600dc3e194a104f1151e0dc8d0c869736cc0dc8dbe84ff3b2c7a486451ea109e613c8529069609fc34443dd913e0f747744529913e071c0dc8eac87bb070473e411987ba04620dbc1b7186214a20d8c707036114ee13a82771c5d14a61c584f7803602040638255912e4b6c36840e184aa038223ac1b30c76490222cd11913390fc62e3840487d3132450443cfa196294a1e5d2c313e10f1e87b90a48787348c94b8cf48747028c0c9425584aa06ec6d64395830e08da1c3ca1d145e0c844f94257869a1d0212ac2551b750936893824c838708340e1801b25b60c020e1c1c31125095612b826f04aa3ada12bcdc104ae36e202cc5470a923da202bc05900ae52e40994381820e042c00d43718842057a1a4c7431c650b66569846329be291a15cc03710210a864108bfe84bf32ec63b81c919a5096e33a8e3484b302f43bb881d2195074e1fa8a84836b38f46ff815119f9068637583a30dd9063e1c587e2813f14f429d85391ed902567a48cdb1e8101d628e8f6680e703ec039809f001a14040da8445012a44d41c090a700ea063c21981a0812b131435c874500e6074c0da809505ba096404f80f910e21ae431790e3086e08f416c825b25620d748a391b310c5096e3838e232842)) (q (ReplayFast.packedGroup 6 0x3f240b6ce672592014ca5d937a82b708dc3a5833f116a2012093c13901da00d438f863f0066056c33a867304b63d646998f4f0b861e1408e87890f2210244128815024e0a9c23b4161839a3a72093c5c3024d056e004911e8273198c07641278ad2187a076c0350152006c0048033223e049c0768ed902b503b638f80ed25924f3416b81cf230903b606380ed1cca392c0f88da31cb9049e004911f006a02a4063801b03361c7c01981210272150c0ad8581024e3b346888a8f04fa0b8c6e787b0824f049c69881ed1365049e063863f008201ac6d18f3903d2049a0adc0a9018e0024280862d031a02b43838cdf05ca4b746e78093194a10c209cc71f0c7e38d47068cf7008201ac32f8e3080d7170c03541278f0a1e243c992b9106a3d643378f4a81db0a2c31f8e671cca37ec68085c30f0a1e2441286210cde07f2044cdcd05321cd2000c621000221cc42240459eb235e47338043808617ca004c035001203b41c0801b010202a40638045031a022404780fd024b0d641ef40898c4a02b40ad83590cb2169c3004045801203b400d804502b6049401a80a9027a1c7c31f8033011e024c04484570792049c09c83e702a205840b4cd47016633da0b0c1611ae202cc69641618a86170c2b1840d105a20bc412878b0c424a542dc41519c1a3b240b08d1082730f241c080330abe202409c8e0d1d8e3b240888b85081904e62e1871f02a207cc09c8e2d0ac630f4206415182a2351a0add43b074505466b88d6f1aee35640a1c695132104e638f81f3027204447a28f3f28ca2aba09cc1f30b86140438f87890f22209440a8621081a1584655831f09cd049e09e8f4b1d9a38c4093943b07ce35d47a18735022205d43c48e650f264322093cecd032634c434280b31ae9011601a80ed0152002409e80330b6615cc85784571da238d47ac8f4708120112092c0ed024e0492097c1a909a247b2093c74329a5049600480ed003602a404980890102140409281b30e0e0f62092c5010bb63a8435040a98036020428081b10e2e1f1440280a90be903b611881b1024a05cc0764125846208d401a8124801300d43168009046a08c40d880ed024b0cfc07fc743293903b6280808103561f1440280a98daa146c2958ea111ba1a6a004c035001203b400d808101fe06bc05440ff8c5a06cc81385db285e12a41e2873908ea19bc0c98199053e4e52076c01b0102111c31685010c1a03b40d990270bb64e64a1740ed818e02a6316947b01f90026316803500fe002406382310702006c2c080a9261213540769383216e0d3416f868281db4c2407f823101da064a07fc707250e0d649e640ed89aa031c31685a7069a2202054c0090462006c063862d039e02a49c588f7032619bc3bf859281530024118801b283a409c0e7862d230a14ac118801b0b02140475086a104923732004c0090e4e006c33a833e801301fc04a8009088e03a204ac50127ce47b42a287c5034901be6708d771a7e06041378d6a80d707b41d7404f9b9e1fea01ac74901f2113405683f91af100ce0198035009e3b2a019c0331ea24cb47aa865f00d632bc0498bfb0ead01ae01a8ecb018e013e11180331ea23d54023c65f01b900d62d780350c063c640eb8548806b00cc7a880350cba40e201ac0351a5e01ac71780331ea205cc74b80471cc63d243018151245e1e243c98d85106a013c6b9406b82f6049201ac0331ea200d4a9b81d71c5e08f40c38138808f16bc31780331ea24adc6978663116635ec6b9803f1c5e48d47a4922f0f1e1db4178813d0116024c04785d91bba00941e483d127ea3d0201ac6611ea900ce01a860f02863b2c0198d2f016635cc03f806f00d6398c0b4816d0872014c78c8f4904fe3cdc1b5856303e2011c0e88d651d2e1eac2e486fe808f00d4037806b1cc605b47a480331a5e050c76580b31ae604bc15c81c308123d04a06853d07a2011a035c0331a5e050c76580b31ae600d40f6806b0572070c20494a1012901ae0198d2f02863b2c0598d73015201ac9968da28153050c76580331a5e3fbc3ca879f006a074474b8e6b025e3cdc054822b064a545a054c1431d9600cc6978fef1e6e4cb47aa81210c1e00d40e887950f3e3a5c73582e700de07b40598d7300fe00dc03581490c7e09fc0c18f1905062cc407694e327361d62037c1431d9600cc697806f1cc63fbc3ca879f03da02cc6b9806b025e00d457b83fb1fda08ac74b85c92a2e39ac00a8325084a516479b406f806a00cc69781431d9600dc0598d73103e400a035c0c7006634bc097803501ee3d54035806f00fe070c15c8f410812037433784471e9202a401e876e80df031c0a1930280d7050c765803301fe34ba019c1431d9600d4019806f018e1cac7a481271ae601ac7318f55071205e478c4127806a01bc0638033020e13d415c9183088650aa037c03504d600cc8c181430c1e00d4037818504fe3d240e58e6304d63b2c0ad8e9703ce172409783c907ce049a037c1cb1cc609ac02481431d96056c74b81e70b9200d4019812f0c1e01bc0cf83c907ce3d2413f81279e8214f4093840508120ae2135c14302b63a5c01a80331d9604bc6b9807704d6398c0b593650c0e0f241f38f491e8214f4952882d0f3a2034643426b9ae63b2c74b85c9025e00d42b493791e061e6c1fd872b102a06047a48f192022) (q (ReplayFast.packedGroup 6 0x1374293831f09ca368c24b414b898e1d0c039809324f901c60368743098e19b41188ad300e2223c51a412780da01cc6d18348824b01b4128412189da4bca08ec06d05b903160628dbc820322e452940fb80da0d72076c93b04ea11ca066d2fb018f031c06681571c6903360929362818f3b440928eea80f31004295851b00f2174c971825f0b3501e606680ed09cd01b603c806d09ee0e2c036847f018d01e6210842680db01b403c406f80de00ca03cc117018d01b68a0806d00f20e0c06380fb020222742ef8cba8203328465f81c719a903ee8a0806d00f20e0c09340f7823a357a03cc37f00d901be7a786411eb101b6037806d018e03dc11a838d1026450433b871700f20bfa07bc0dd018e01bc0a7806d029600dc07d81010f0203a49ae80f70106055445b812082ab106c063414f98620c0c385836c8297031c48588130719040607d806d00de031c09f82ff00f20e3407b803706061c1c08f880f075a21842cf81011f9d01e616a8078827f020409cc8a50be9048605680c70242179c1fc8d8c824315ac30d8d8e80db01b4037c0fb027101b6063811f0a3601b43f982fe80db031c265880f2282525c01b8389071601b43a7806f0f0209e409483dd02a209bc13a8c1d027e3c82037c0f701f6031c08083dd277a01bc18041018d2642142e0406f99a232740e38cb680db031c40780f7023e147428d8519294203ec0a5803707120e2c083875101ba04048d9824b0e42004c0ad883d094e200c17e9141101e0f7409494a1006e01bc221806d032e04840aa9085029d01be8a0880f07ba04a4a4b929d08ba41ac02e8223017a1ddc40e8163041609d40374163a10a4f4c4d6415b898e01b4a56415582a209bc5cd8c29052a2ba20a7c1511359040612186bd200240fc7fa849926f618d4080802282971efc0634079818e525c36b888d08fa01e209cc0c70272052c0aa814f036e38d42f58ed1209e055e0e28032829f031c09c814b02aa045c8a0811f101e053c019851b035a04a41ee826f027d055609c80c70f52052e18d830f178d04e6063813902960e2c1c481b72282047c407851b035a0f740948151863609bc09f80328297031c09c831b000904e609c80c70d5a288a09cc0f7135a288c1fa9375027104a609480331b6206ec6de413f9d1606ec75c413994fe1d1c53d412d825a151c68a412d8382071c68341298a520d2a093c343018d04960e38238823b358c0e08d5482033e9c22e40ff8842006a076cc8b0da503360de8c54815314fc0a2902e809f159c3c68761025244ca021c65f008618b4000810700663b4402781150a4e040474e80a928b235e2054c8a101661e84699876102d60614096404f82020d0a021c0010086031c3a58fed0685010e316862500021404021874319763b441fd80a90e6e156a021c65f008618a40008ed1009e196c7a7404f82c6052c69990e71ccd010e31680350cbe3b440218d79019a2bf409f8353009d03360f581e51cce3a7438085d1256502a61fd808981264e7a021c0351da218b400080971db202b4a1d8e671a6603cc316860f020e149c79e85510aba07a47a78f4715f62bf454d8cda8013221c7254001806a010c02680050e96527405480010cb20a340478124800300d4019871f001203b4021804d000a1d2ca4e80a90c7e02242a180cd1aea357c67085c302aa000494a8d4f0f12209407f86210ac619bc6b840ff81fe086458681d3161103fea3d8353051d033601a8043009a00143a5949d019a34c40598ecc819b00cc01a800901da010c02680050e961c7ca4e80890a8602a431f85c30cde0a340669295023a1e2420488250166054476483c90ac6062c22b40cd9a2207cc4d9408982d23832026c7430009011600d818d0102136a021c009008601143a18e6702724afc82891a305b501160048045009a022495980cc808b011402180351cce37ec3a580ff1c96055c3378e6081ff527473340458086002401a804501fe04e2044c501257e4b0436285190a4a15fc093924309c602249628241055e09747f1869a811352048a780888273399c95b92bf0a26049e14f82a9003d01160218009008a399c95f905120aa0b6a022c031008603b40048125019a353c0228e4a819b4afc8288d6d05b501164d981f303de399479c92bf20a20d5c16d404381da002401a85010e3e18fc01980cd02720e0400d80a9006202040228743024a049c000804319663b340f58afd16020fd4540846f091203d2000cd751abe170c2b4806b03da0002092c743006a02a400d8081070203b400485010c4a18b40c6872d024a024c1ea813f18924e7a09fcad907ea2a0404e8a86808b00d409c801b01020e0409080ed00121c7c31f80331da235e4022804303d618b40c68afd15f604942488a8082730484076871f0c7e00cc33981391af201147a783850ace05cc7b98e9c827300d407fc74b01fd049e6a380431c6103360938673019a19840ad4127824e19bca8c8ed0824f49e4764813f1c5903b600480ed024e048409c84d7051504e607681270272056e004815b018e3f240908e35245205147a78de304ee3d6c80f8e1e8273048431681390cc21974066c0cd1c69049e0768009024e18b476c8e670cc204e6a1d828a824f03b4004812709ae0a2c37a828c824f00240ad816d018e3f22076c00901da04e40ad80c7024e) (ReplayFast.packedGroup 6 0x1b417a430f80da368a182c06d17ed0bfe036848685fb01b472442f180da3f22172c06d21b10b8e03694e285c301b45f542df80da379a16ec06d17d90b660368b0885af01b44a642d580da252a11bc06d046d08f6036823c855f01b455e42a980da2d2a153c06d14550a7e0368abe853701b4516429580da1d6a147c06d17b90a360368b0e851701b4514428780da28ca141c06d13fd09fe0368a3684f301b44dc426f80da284a135c06d05c909a6036875684bb01b45ff425180da0d82124c06d16a9090e0368b48847301b45a6423580da2d42117c06d13d1083e0368ac2841701b454941ff80da2b120f9c06d158d07be036899c83d701b41b141e980da2ff20f2c06d1719074e0368b56839f01b41828303048a0d8a0e5c06d0e7906f603682de835f013434f41ad80da1d520a3c465028e0ed20c5ca6913f229c40c58a7e833b01b416c4197863200ca0bad4af27cd049e2a882c682430864354404380da2d4a00bc017142a049c0d68043148a0134090817514860f5c5004121808606b40268a45024203e451f924516b905d60938321148a0c340d68043024203e451f835b1e7a08643a1933f0972290a090c99f0242010e02180dc8243048451f81ad009a0fd409381751162301a0bac121147e06b400b83f5009a2eca090c1ad00e6114c2828a38802f04840218197002e141452380dd00e6114c19d40178242010c51f801716b62b2c60281af024d005e00b812702ea01345214017824e28fc0908197159e302418b801716bd04860cb812106b2291a090c19702421c1c523412181f2010c0cb8127148e03740ba85bb1485010e0218127033a27ac19380f9147e048452241b7812e0f7a0cec99f035a049c021819d147e01cc5218c4d13d50676021819d024d010e5008043035b065c5234043824e29140218869035a010c1fa80df0d96285419d87071ada0d5c3d34043948a049c02181ac8367179401941ad836606dc0d6899e836f01cc36641b3836601cc52141b3948a28fc09389eb035f0c5c00b41ad948a28fc093822b06a6025c27689d6833f0c34002419793d6049c0cf81a1032d067e093819f01f2267c88881ad024d067e0938a3f033e06b618b8a448343118c06e419f865e4184a6a821b090613348e5418b89d2062a0cbca3f148a0c5c96189ea83170cbc2588f8904320d920c2c32f04324f620baca4502ea010a0bcc2190e3105d61fa8a3e82e701b482a93090eb505ae047837c82d301b4a9b40fd80da1ad2021c06d02d203f40b48a3f00860084523404382d21b2c0b58a0106b6010c186816d059e1a449228b5900da0c34365944d04320c843e58f1526923b143de82e50f0608c20b6c06d0eb60012021c6cb062e1a4402186f70e0e41bc5d8404380da414c8c2875b0ca61984021416b80da0b2c13e86cb0f8e0f5c5d891ed05be0c5c3488f1f1e3a1d6c928914b000105a607c899e82c7140c8c2843d06a5056e0368a3482af01b417282e082ab3734370801e829701b43838755019904be0198c7504ca329a08bc1171bc502c60588088822f09dc7ad410f8b5209a423040e780da0682058c27304e237ca044ce431c6a09d46d2404d8296013431686250c521d0c05885b1001a140407381ff15760c7c04440e7821e1d0c08b404d80da01343a186b9016216c41d9810f001a01cc28088dd069246a41b7867706ba1c0c382928b058e039c08bc56d10b9039e03684e50126368c0788337092d02c6036810f001a01343a18073022e0b74097815501620d248d486770e06377c04984c30a3d02c6036804d0e861ae4006811705ba04bc3759055021e1894073928b00da045c16e874300e602c40a741558fca2172073c18d1002039a097c7430dc6169421484ce822f003402691b10d721d0c377835f0cfe007c036800d009a46c41ce835f0a56194435c87430dde16740878073022e20fc073812f01f9043e08781550e86198ca5d410f80da1d0c02686b9001a0ffc37980730d960b7409e823102f6061c0b7810f062a08bc18d8cdf0e0e503c5f88ac50b425384307894f17c9043e036863f1e9e000471a8e671a6603f432b86e9021e0104a338d8081d701b412882dd1e3d0136075807314e201b4039804d062e03ac260874302ae1a542788f5b0dca3c7ca239055143a0e1ca86934882af01cc531414b80da01cc43f40ed862e4ea2075c06d093201cc07594e10c5a13941a48da3088103ae3a180eb25620c748d6860f02aa414c66f804d098e1304076814b062a024a0a5c7430982131c026815519be03ac82991ad0c1e4ac418e80ed095e12140a584e92132472c16289e5041e024a0a5ca57013a27c2076c0ed0296055c52540eb82aa131c039845700da1c1437b874319be013426084af01260c540d6885d046e056c075864d124e1784343859f115503ae5e080eb16e1056e3a1804d19be024c18a8705035a217410686f71f5e4b5c16182c50aae283a076c317061203b45e04157947a0ff452b415580e6053e03680fc81db01b414d8317061203b45dd414ba1320b0c162887526863d1a026c06d00e621fc026407180da28ba026c06d00e208bc026412780da289a038c00d072e131c26084990e8601cc03888950dca053c0a58663069246a404981270e45053e2fe8655066501c6036800d072e131c3a186b900e601c40a585fd0bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x7f61d2801683f70f6c00b41f98b66005a034c069002d07d62d1801683db0e9c00b41e18756005a0e2c3eb002d070e1f78016837f0f8c00b41b587da005a0d5c4bf002d068e1e08016833b0efc00b419b898e005a0bfd2a92219034e0da833d02ba12ca061c0d3018505de31f829482cf161430a8648826f16d400b405780ae04da0b2c44f002d058678781fb0c86191c79341538a021b0c256414b853a4f020a4ce2904e2375a0a0c04f04a20d1208cc66b00663b240dd8e9480531b7c0144117883e401a089cf751a720f447b740cd894603d2062c30b000102fe18a80008147112400b4085811202c408b407b84ca099c6d2406b89d6539a032c3c302ca383c0a98cf880bf0a54063404f809e08cc19b404f909a2f4201ad09d002d00966728d8307a23622001cd891b0a3aaa000c00302d2000c0128001046d00960018025006a30c40b481ab01ca06c201ac035009e000c01981bf031e3a72027c00304b605a201ac3710cda000a000c13d02ce05ec0bf80010069009620f9497004900d601a8f1e804b00e43c08003004a063c19f40298dc20652012c003084619b40af400987e6005a001c003084200241b88002801319a402740038c7600dc04280a300121594012806b00be005c001802916d61f3c228844f113a01ea001c0250c76021405180090aca01ac02f80171d8e00cc76485391a220ae46bd8409089e3b34001940d000a0cec2b187df0d965262014c0251ce2040c688806b1d8e00a41c7863b010a028c004856500be005c7648037070207d401f807700ca1024227940d000a1f643ae80bf011a0cec814909c80cb009473881f500ee344401f810300d618ec04280a30012159443280c500ca04f408c4065804a344401f806b1d8e00a431d8085014600242b2805f00c903166888ec700520e3c76487690ed61d743ed80c50d4901aea4b863a804b18ec04280a30012159401281c3083e16ac0fa80b300d5028e31d8c8d028e028a042c63b191e5284a4b802480130c0431d80cd0226525c7648e4b0066021431d8ec700be3d8c00b81e100120ae422194588227528431d40cd8066021431d80b303ea070c051d4a10049021668881bb1a15009611182110442009411a407b800a0d840a0826880d700cc44481bb16d6342a012c025186e30e46998669006606ec1808d0a804b087c0598005000219a401981c5037601ac01282b90036225c96d86270225009622384510146009400b406b9ade35c40fa8d4707a22dac030c451002d013e7688d33019a02cc15c8d7880831cb4134401584560d42001c3891d9a191c7a540018cd219d4001801b0a220004049841925b60a4c44b814b09cd000633a80030cd2006c04082550cea197c33480030326144400080330c7e00546888d011a5a33dc69885670b8607b402781a3108a0d1a00ac033002a3b247308f4b1c5a3fbc8198784802b144400a8e651bf607f42a780278d960b9200ac0330ace00540428e0d03da38c200ac0410502009c71840038a2219d4001841f08a2005c00a805f9a220e3476440158cbe000c20f8451002e0e1c1c286690c7e005402f8c371872342c18081d080bf07b401985c300be0ebc38f802503a2098c0308b2a804b3a541e88e92802b107c2288017070a197c1c381ed03fa102433480330cea18fc0cd807b02c20a042a08f3e800719a4019865f0cea18fc5b58015079205dc0358e4b1cca3984723840d0376079c41688331b521e743b692cf00060092035c06b1d9239c47668539237101ae05981490b8e01aa0a4ce951d3207b4140406b808206ec0ce8f4b1ae23fbc03581490f2a1e7c7358325061e3cd20cec1bb033905de6888d011a5a342c29c81bb07e1005600b8fe908ae0e141c384250b8607f400a8d111a1607b4a2a87c9037650fa00ac01502ee07e473842818b8614e40208d81075e1c7c030419d8a7210120b0cd111a0234b43b28d0a810b153c030c6cb035900d601a8673058618fc33a866d0cc63d3c6998e6700663d6402085670a720184118819502c210348dc882d1d3a1e4c956808505023cf438d8f0482c30f24144841f1fd1018601985390ace34cc0208cb90c7e08dc0b083d300c20f340eb825b0002153c7ed814528ae0b2c14282d906820a320b0c2370a7234cc31f91b902c100d633a844d08a619cc16180f908aa02b400b83791fd206541a58463006a06744518ce086f319cc144402b86f21102013c145004e00ac6768dbd0c8e41340d141458ace05143da43978db21cc40d641a5aa164b920a5c1a502aa052a1cac28b0bca056a1c6c3d11d8d0e2e039827e8713190c3208ec8870f34c47a183d11e950e166808e5f07a23982130cec704c23b721c1c0fb05fe0d121bfc35b06a6461430b846b0ef9019e033801686fb1194281870727ce3a842ee8333093601d41a643338e0e140c8e3917f0f4e0ccc218436f84d200121b6c60f15350dae1de8016810f11942fb8093010d065ea1e80168213179c0cb40118212001c008805307bd0d9622a801680db01b46e643638d923f82036c06d09150d86036857886bf01b422c42a180da0a821aec06d070d0d5e036889886a301b457741a780da069a1a5c06d0a6d0d26036870c85a301b4168433b80da1a2a0a0c06d028108ce0368232847701b411d433780da0d42199c06d091d0cae036884685eb) (ReplayFast.packedGroup 6 0xe41db846500da06fc0fd841d08b600e41db808b21d614d4006818e820f3d7c7b286411ec101960368233043e00ec09e813300da08cc0fd821f037e00ec08f803b00da06fc10f81fb0466041c01d806d043e08cc6168065027a07ec0df80dd0452051c0734107827a041c33a8065185a039c6158147992631940ae8c2e820f04f4083413390720bc4069411f827a08f433a810782b20cd40738ccb10b230fa073c24102650286073826a80db028401d811f0126089c0a3803f03a200e408385210bfa156400d847b21be3734036814f093a0bdc30b80f483a3051c08f803b020e146c2fe82da828f047c33a803b020e02162ac8084823f028420f824e814302842ac810780720a12050d3bf007f00e4049825a80773ffc01d855d028e041c04991a7005a06ac0ee81d7011600fc0fc80a106ca0c040fd823503e2053c21883e10ffe14b48e440a18aba00ec049802d007e022c8d381ab028e02841b281fb020e053c23780f507c20e5c3ff40a1807e08042ae803b012600b404591a70356051c08381fb029e0f843ff86d90c1100fe04580930076051c08381f5007e0a5413486b9023e053a01fc1f50426037404581d703a2077404991a70aba051c08385bd08b6175c3dc84ff007e08740f18e7f1ace3b6c0fb8e5509ce15ec3ff8fb1060e1cdc8f2403f842603740ee8093007e028494882468143191c6c4929100ef02cc69b403f83ea075c0e881dd01263bac73f8d6700ee4b3c948845b0f46345c2128771007e028406f814e83eb084c06e81d703ba157401d8093005a08b403980a30a2207d2123cd8d016634e2116c1470aba00ec04991a7005a07740eb80dd0426028c28884fd0b7a10c48e487fe842b3d3c3238ed08427157401d8093005a08ca0fac6390b7907c628181f483cf0d641374103a3da09ba071cfb10aee0b1a013c02701c6075c13140e380f2009a03ec67501b9009e687802700fa349c0718d250c86091c06e40e39a56144401386671a560a5468780270cce0374210824f026e0052013cd0f04c6009c17580dd04460772013c2631a46009c1778d0f027a349432380dd0a7234740e38d2b0cbe349c2b180e303ce215c41d88310b223ffc690838f03a21e5c6848d290206102a0f3cd251a3a1c443cb8d2881c73494687864701ba34ac32f8d270b86158c1128215027a14e468e81c70b1e079c11384250c46210c41585ef0086349468e87111a52071c3cf8fff25d246d40e88d1901c634220f3cd0f04be3472013cd0f1a46349432380dd0a7234740e381e704320c5c695865f1a4e158c2e18857106e20ec41288310c42404c38f802683cf348c13182ef1a1e349432380dd1a56197c6938d1d038e30d4619821300c2356420682350622205413787af045a07c40f38d1f24763422109cd0f1a4a191c06e8d2b0cbe349c68e81c703a2024c684822703ce109411682131f250bbe2888d2a85d719a469542e985de09ba03ec07d04c733d468e827119d501f632d80dd1a1e08ac10e807d1a4a098c12185e50491098e6878d1d0842097e69281c7012501f603e81dc848f19bc695423786ca03720fac4fd029d072632f804083630daca15410d9c6e0942085c10d02164fa4137919d03620bac1748e888363043408593e904de1eec8ce419d9e5e3ca43208f3080ab0c2402a405180a2029a0c7c3e1029d05f61ef814e82f706740fa800882df3f4c7a68de904e238ea0b4c44d01b904be31f823c823f093c22d819b06d60f8203cc18f005300a4097811f00f104be014811f026a0cfa08fc23702fa05ec01b87c3021e000203cc421067d00a604085f50a36047c03c8001186202040b485f50daa1f140d88029025e072433a86d2805308dc0b792e3005246f20b7c4e71d42097c01486a0825f08dc0b481b102de02042fa87c50daa22540978ea080f302042fa8523100a1b540b4810b04c619d403c40558622056a009cb7b00260154028824702964dfa180c5bd0cee0372179c31d05d64d741374243843a090a172cd6d04dd0b66047808b036e275a165cfff08f10af618b8032851b19c411e427b846a0372137c26f057a287414680dd059628840268a2304f6254c51242cb857a287451193ad10461f541378317059e0bcc1bb42bd851a0374137850501f20684229899b144a285c03988e0851b288c14682bd00e60b6215ec30104de0c5c15e8a17144a10ac2228a18857b09bc1158a2509de09bc1988300851b09bc18b8a1d051a13b44fe8b6f05960af4a798a24859713b4137850b103a213c40c907f05ca0b3c510831716de0c742f3871d0be24b1c30786f7259a289215ec26f062e0b6403982cb143a00cc2768ef305790c0607c899a85b309bc51082cf05ca0b6450e42e5862e172a16cca2104de03e4a8742cb8bce17940498a16857b1b1431f82bd09824f9404988c6857b17840398a1d057a286a15cc3d100110a4e1ab8000851b0a3418b8a22851b287414680dd058a43f42768a22851b288c1468a21009a1324512428d943a05e44f34285812600b2140c04d01b9027618b8219013a10ba12ac84104a9099e25294ee847703b403841cf8e12073a022d055008904b60968000809f08ec0274265a7d21802131c60d0399045e01c811680b314fc02c425b87920ec200bc3a9002d09462218016846b112c00b423387ca005a10fc3e7002d)) (q (ReplayFast.packedGroup 6 0x2b633980dc814f19bc06e40998c7e18da048c63f0c65023631f8634810b0c0c137406d848a09ba030c63f04d1014e1aa826e808338847a74037823a0494013806329be09e44e384c91369005603c8041002a00dc020c0ff0102014a00ac13f04da005400088a9025a107c03682610082018418c80c501ba09bc04281c1190208243838065088a18e430d8e7a810b0054096841f000201b4130806101ba22a464c82090e0e019422286390c363b9a036c41f044606e40e380dd00c23a92020c41f002a04b4454826100c2010403684fd041101b620c88a9068609a428084e680c301841e883430cde0462020c41f04c20054096800101ba01040b2844507a208bc3b382a6808303741a1826900821c1c397826f068a0c4c17982491cf639e410186411c8a159408c406584d20d0a00ac08d00a6203420c842100ca22a404c806d002a140c07c84e703920d0a00ac4210702005445d808d00a6203404c806d00ca22a420c8091014e05040428342814f106404f81cf014e137c2ea80ad01c6012c287814e815b146443084470c79029e0f88208813f140438384e6802b0234029880d013201b42108065025222a41c084190122027c05380c3002a07ac39b8501041100569ae8345002a1f0c1ee887d02a1029e454880d070205041c1850107261b14273887d0e6e0afa04fc50307be446c2738fb105f21cdc2c54099812250ec024810c80db0194210806d042231bc6a682ed01ee0814315406d88420234029872b0602144403281190832024420f806d04de021413481ad0c7e0184365904d1c6e1f0c09e803d013e360404c83130616092204cc0331c9606ec72340858a2222a41c0850109ce1cbc0be406d88420234029872b060214440a78421011a014c39583010a220194454838108320244281809507be139c13482f900c241340c087c301c10196046813900a7095407f404f9dc2345c1e88ee4809b0ce4191822e808b51fc137401d835209ba00cc2e721b60c440ff401595e60a82007c06d00260d9406e80a30466144400a800f08ca334c66581170c82007466b400f802a003c009851101f201b4051836509fa08cc0fd821f037e00ec00c804d01f60bf402282a3095a021411e404d802600ec03681bf043e07ec11984fd02ca0d9405180f90a22003c00a801900e61c1c9cf851b0a563d9c08b4019815a18e40f5830105460aac11e81950fee036415982a4802b01b4009836502ca13f43d285551ff5003e0368013014614441b2816509fa08cc0fd81bf034a037400784a109c6334c665873b0c8218e466b400f81f2042c05680dd009a014c00e941b04de003c6bf80150ad6005c00c400f81f2013c17f831f001e054a029c1071f4a454c17f404d81ba18e4037804d05ea0c5c30d404d815a3dec6c780150bca15aa00cc56b0032026404d82a88033082c15788fd053d005e18681b2802b2b4404c809b16c1004e006804d00ca01b40fe801708ca047c11981fb037e00ec00980dd08b608f400a84ff0036022c00c8053024a05842eb87b9031a053c17d83de80a7003400784ad05c61af41688ec28033003408e826b01ce052c15186bd001e0b02009c04d00ca01b40fd80530026047435e81f10a2a035c0a7401380a601340368065002e07ec0df803b003e004c0068465024a053c39a903700320f8436c814901d5014e036804d00ca07b401d826b003e3fc439a40138076019400f806d037e11ec045806d046a0034032801703da11940fd81bf0cfe053c0f883e105560ac4363824d0902004c055404d80ca01b40fe81ed08ca08cc0fd821f037e00ec029804d001a06f400780a70462064ca8d82990549029e22d84ff029612b417186c10d3a3c4a026c065001a014c045803b00da06fc10f81fb0466047c0f6801703fa1194053804d10d605ba026c00d08ca116c118804d0036064c94c83010dba063a053c08b014e116c055823114b5029e045800d00a213fc28a86db08f50146237805080a7022c032806d03fa005c232811f046607ec10f81bf007606540cc87f7039a08c422d84ff02ba0774291886b1f62014c27c9407014e04ec06881d129d10776045806500da005c0f6846503f606fc0b7c531031d0576036806503fa087c01d8233033208c422d84ff032a022c00b846503f606fc0ae843500a613e427380a701a2446ca7482b1221d0576036806503fa087c01d8233033208c422d84ff0fee065404581bf03f607b400b846510d6053c23783df07c215f415a834d06c50196032814e810b0acc0ca406580da08cc01d81170ab205bc01d806d037e087c1198065023e021408b855903c2077428d823500c2022c20380ab007a014c0f1801b05b6064c31f85031b9a1cd413591630d961664416879302ba09f48978c5318c209dc63f41e3807601b40df823300ca047c04281170ab207840ee8235012e01841cc820d046202e43ba87770fd620742d68b151626103c58b41dd8a42146c04583df1b9a1cd40a382310cea02820a3c01b05ee0b6a042c085083e116a042c1170076051c04241d183a20654158911a83a30a7488d414780da09440fd81bf0076045c290855903c20a540a382e301ae53a41bf8268828f140c0ae87350dba051c256415da366094a0a3c08b08dd047e08f92e482671734a17411f80da047c11a841d0aaa119427f8ffa823f) (ReplayFast.packedGroup 6 0x26cc21689be806301f4069402d805a09ec026802d008e026c01880670116007438f803f001e4ba405580f500aa062c18b94ed0795019e0cd80670026068a02ac31d003a00fc04d815b053612c4a6e90c700a61acc1414031802a007401f809b0a06000401880e900fe020403c80f50ebe3e0c18e86f700aa0a2c0ad85ed0636201c4574055802a000402e8221062a09648708a52808f003404d80d101aa05ac00080310136066c0788046800302fc000831b02b5011e006846f01020354068816b01ae12ac096807902a206cc42e82b702a900b600a8055010e011c91590df0d3200b49744087802a00fc25b80d90516056c28488171032422c2f1829b010e1a1c86f4087a0fe056c01f80d9001a007404d909b045e54cc141805301fd015600a803f0982011c145815b0bc60a6a023c015007e12dc091850910461f5400e8047062e53b4a7b89f0808f013400e871f0315007600a801d04fe056c01f828b09d60134140828709721a442848819103641fc413909b26d6042c141401d803a011c00a803f14a627e486588230faa01549a64047802a007401f809b009a011c0758097010e04940b982e514a60db452f4087803a29fa023c01d002a00fc52989f9141e514c8658219064e434a00ec015021a007401f8a551202235c27689fb0432041200ec281013600fc04e89012196208c3ea811f01c2079c08c808724aa007405b832b037a0c5c1bb8367041a08640538047136604540c840878136079c02686c5010e03740d2831711d632d208fc8230faa206483f803f09da119ca68409d802a0a044f68015007e29449d688230faa026c026846702f20384501918502e6183c167809d1491043600a810d14aa0a0400a8225027a00fc04d8a51275a0b4c41187d506ee0c340ab8a0302f227b2082c3170209043601f90cb00eb208c3ea8074820b00fc86588230faa026c1b9831d05b101d618b91f8807f013403a803f050229ca01fc04d14e201c41f48015009a01d45388a4d00e20a0453986f9007e29644f9832f091900fe00a810d009a04145318075050229cc526807113e60864197827b073600fc769807d1eb900fe00a804d149a01d413d828114e601c44f9832f14e21be435f8105007d043600a804d020a298c03a8a7101360a0453986f9149a0c7402989f30352123452c847104f5041600a804d00ea29c404d828114e61be452684f300e222f407f831d00a61ecc4f9821926921a1c00988f481ff005435e850301ae1454260846501ea4ba486f807f2086156401c802d0362008a03ac121020a04340268a6f013629c40b18a73023e014c03a80ff08f5058e00a81630e063d9a090c0150136041406b810d009a29bc526807114c629c4090931b27aa29cc43688770d8a0d6c1a987ef0fae025c6c5827b14b248fc3db83b90c1e2c2a090c04d020a04840858a728243005402691fd14e229bc52684fb00e104160268a71009a026c090816903ce04145394169809a29bc50483d700e1048600a804d149a13cc5378a090d5e49fc08680710242217c531847b0d0e0f1c8744121813601345378a090d5e49fc03888bd020a29cc0d78a63024212d2082c04d14de49fc038810513e5048643387d5024227ca08fc04d00e20c345a389f2821b005404d804d095e29bc5268071021a047c0b48a7309f629c20b4c49b092a01340d2411f802a0134526807114e213cc0c68f8c821b00540268a6f149a01c418e810d10b629c2086c04d00e2026c02981e7141229cc2648a7082033d6c9dc8de281b3005427684eb051d033e00a93d3079d026e0a7804d81f205a428281c70342013404d89a314c2032c0398a5c8137005402681691491013600a80f90136268404d81c7034203e406789ab135e03644d684f3059e0d9c071804d1f19033e04d81c7034203e403989ae813708dc1dd81c70342141404d80cf0522032c3fc87870ef64f8c9f89205020201cc508811f1391040653e810d1419033e00a81c7034208dc0e78a5501b2033c0808a032792038a0e7c015038e06840398a54838f00541458169054e08dc07c81c70926455410541c7802a03e428281c70716072a0e4c0f903dd071e07c81ef038e1fd44418f8b045d071e37c815a819f00541dd84bb0652033c2088a50832b24ec34a815a82c31304165404781c2095c0238160809b01340ca41c18442084411740939de23b443888eea802b005404941a3826e068c00440658c7e019204fc09f04dd06fe31f87b8837718fc12741b98c7e116a0d9c2e70525021e043826e80bf18fc02f41af86fa09ba0d4c2e70475069e31f836e834b0ccc137415782ae09ba0ccc63f0b7d03b617380ec82db18fc0b640dd835e037204ac09504dd05ce0b9826e832b0b9c1af418d85ce0d720bfc63f0a5d05f631f81a682eb18fc13340c3818609ba0afc63f02bd02de05b826e82df0aec13741658c7e05fa0b0c26504dd0576137863f02e9054e2fc826e82a30b9c346414d8c7e15d20a5c63f02990526a38826e828318fc182413f890209ba09dd48304dd04e631f8860825b40d413741298c7e3d5a092c26f19be037208fd4c701b904669f3826e822f18fca34410d81ba4ec4137410b85be09ba083c63f249503fe9af826e81f718fc46140f78c7e4662075d12704dd039e85b826e81c7415413740e18e0e09ba06cc74901b9))) (q (q (ReplayFast.packedGroup 6 0x3bc470982771b850106009803b020e004c0208d3d19fa09cc6994041821202cc020804b1a96364413b8d40809714cc6bd843b03261f9c039826a80833dfc72082771be100ee7bc8f4f04e638f201cc013000a002c442803b22823df404980dd08fa0b8474780390302044c01a40398d2a05f2016c1b50141002e00280130bc201040688093110a033c00985e1000a010400780d10126002c01680a1030e02c4144402d802600142f0804100160344049812f0bc20104067800f08fa034404980b7030e05ec004802d1d1e0dac0c281650219002e067800f08fa02dc005819b04d6061409e82071c85002e28781a8800b004c00285e1016e009404980dd0349001600980051efa3d6c08380fb022e152c2e985cf001500160098039020e03ec08b854b0ba6173c002800b801a0c441748085052e092c058800b0306402201cc03304ea37ba012c189025d004e0128039011a03dc009880f0052017a009c0250d3e00e40d4800f002500e601284fd0d3e44a423284bd08f219f47c18038804b009409a86e10dc60094025804f112a1b944488079035e01cc03b805100dd01de201801c80a306541388e3d1c82034c71f404fa5d201e4007404b804a061c0974025804a057c007855301ca02b2012c6e10132031c00786e50dc21b8c36d809900360c041bd8025009e012c0488073034d012e047800d0db61b9437086e300a2006c040830109fe10dc0258e370146063a028cc9f19960344669404fa5d2100a012c08f01020c04006802502960054028843f080500960168301004a00240d6836b00e605d2012c04f0226009406880768133203c01d86e10dc6202c372830108f2100c8da80e5036206ac04c804f01a23c2c6f540998dc21b8c18086e5013106c60d89497001d06c637086e310160c04372847901ca044c201809980120dac04c41af835206b2087c553015900e6007803901d10406087810081b7037406c81252202036a0d6c1a7001e0dac01a40b986d6069a032c08f011606dc05c400180ca00020cec19d0001005e00b8000802b00540df800083570854000416782ce00020d4c01503760002074c01501d1069e00080150371069600080150485017e02f8000834700541ca80008343069c000406f80de00020ccc199000105b60b68000832b16dc000417f800200540bf417d82fa00020bac17500010326064800082bf00540af8000825704ac00041918f9a00020b2c16500010636164800082bb0574000418b936200020c2c0150ff905e600a81ca829b0534000412f825e00020a5c14b000105060008015028105de95d800082e72dbc0004139827200020b7c715000104a60008015025105a68df800081b7036c0004163885600020b0c7730001045e00a81170001056600a8bfa82af43f40004155a61e0002083c001002a041a0a8d1d5000103ee00a80fb000103de000801501ed04d600a8134825b42ac0004125a2720002091d307000104862e28000823f483c000411ba31e000208ad1eb000104367e780008217184400041098c8a0002082c589000103fe2c6800081e308a400040dd8456000206cc6190001035e2f4800081a7190400040d18c8e0002067c5e7000102de2f28000815b005481080008157005452640a7802a280a04cc099000102460488000813b1924000409b8c960002046c1770001021e00a828a80ff005452a407d802a294a03ac015134101b610b800080c3086c0004055843a0002026c0610001011e3278000807f00544f64037863600ca018c0150002057c0844021802a294200ec08d0001004e0d584788003000400e803f002629ec1438317258627da009c0150002007438f804d035a004c257803f0d5600c427680210d220a2c9309333218e2064161832b063a41fc913909b105201b46cb935300f500c600e8031007d004e00e803f006e004c348803182b60b3c0c289f88027005401880370d0e42cc000804d007e29ec1438a511202004a01bc0150002007401f803714f60a1c52884ed21263ea48654037802a007401f86ab006e056c52982cf1a0500de00a801d0d5600fc25c80310002026c27680210df20a2c930887b2666206418e82c3065641fc06b909b02de3d9a018c0150002007438f804d035a00fc091869f23fa00c440c881b20fe209c08d8f5b006e056c14d828723ea448a01bc11b212629a48678a7a80630054026800123fa0d3c01f402d893e30fc66182b91995009e04583e108d605aa000c02d000241340234001805a00fc00080472512208c3bd8027138e089403180bc804f011c016801d0e3e00dc01f80472512208c3ea8001004e00b400e809b001a00c402a80f301fe53b44e0405581d6119c4d9403189da089446f8063012e344418680ea8003000413d82a700aa08ba000c015007e0a2c0ad80010bc60a6c00792e8804f0054016803f0136140c1068047004e0b0c08e80d70d7a01d41458279032a0a6c48180ad02c200c203ac03f2512208c3ea807506ee0c5c4fc4027802a00fc023820d005a009c03a828b02b609e42f1829b09820b2c056807d02b101d601f802d003a4a24197882327f61f541668373062e271a013c9b3045e018c1668026808f00b400e803f04f6011c03f822f13f201d4067407f803a00fc02a82a70cf2297a02ac015003a00fc216861d05160fdc0ad404784f2) (ReplayFast.packedGroup 6 0xf7c02d8915003a005400d401d801e0dac0e1800b014a035402d817f01ba028c27f8551029a11a42708c9f0056013200dc17f00160f7c00d9025003d006600781c3003202fc0474019801605fc1b580a3038a006404b84ff01d2008c23783df004e11ac88d857110d61a0408b8127028d0066007801100060374a138a70802f000c53840158266045a009c0a3011a04dc146400b8146053a002c9f90007003c00880b7057a003c01881db001e000c06e8317265d000e0a780f90022003c01880dd00060c34091887710f21de43ea8373063a003403240038022003c00180fb020e0014005804d0d7200c407381e7027e04a42a580150586004c0d4819a802b004400780dd0c1e0494286885480070044007800b009a02dc019801703ce046400a83690006003c00880dd006202dc0e68ebc802b003c00880dd006202dc0e68ed4801703e4007819f0022003c00e860f000a06a40cd81a70042037400a8503016e05240058441012e00b40978eeb193e03bc079810700323b6c02b86bd29fe2c8472a402d8022003c00281a901ba00c427980b7000604dc01c86ed00ba1a1c05d877520fe1c4c37c8a72801700440078005034e008400a80b7086a03ac001800b288e3cba00ec011001e001406e80b70136212c83f8123029200b47758eef020e173400e402d8022003c05b80dd0136212c83f8123005a0c5c7ac402d802200140a481a90336069c2818433025e04e400181370b0e2aec0cc84e6802b004400780b701ba13cc285881d109e011c2c18505000a00c40d7805d04b1003e007802d071600440ad80712196005401a8818807306a409b81ae806b41fc1888120805f004427582d8802b003c13f8015005a01cc0384015802a00e401686b9005e173407380fc805f0044275802f0a0e20744278015007200b435c85e1021e437c07e80e70c1e026c02a82490bc608e2017c015005e045c016819b00721ae408786f100060044865881d109e005408b802d033600e435c810f0de2057c2f0824900aa026c307803505ca0472017c505002a00e401686b90b9a00ba01cc00f04fd005600a8039028207040148eea8073004400a85052196207442788230ef600b4007803904ba074c05b805503163bac0928583025e06bc02e8171017608147364039802a14140168149029d00de09b812e806b004428281a901c2432c411877b026e019c0d7805d00d2053c05d81e70206025c07a80c102a500be073814e802b00b4282804d0d7214140a781e701ce056400a80cc805b0a1c01783f5005900be01680df02f100b60e48011000a056a010c1a9017100660d48197034d003e007801102b608bc03880d900aa0634095823f1091003e11781a301f205dc0f74009801e0022008c07d010e004418b801909da055c16280a6803300840554011801a000c04383170042006401880c302d6053c029801125ba0682010c087004201cc017807f062e1c3c01f4021810e0c5c0168021059e021a017c0f900e900b600190dc80330064043830d00ea03e405584ed02e60c8401f4019810e4d2c01f40138de21bb435c804c801704cc20b80ac800b001404681de800b01c4009816f0026001400590cb102e02bc8fd804280270014a358013011a00640f280e303d2001486588170bf6010a00cc013000a13cc8a680428027000c046801306561052009c0130016001404680e3219620643f584f3016e2dfc98884d90825004e00290cb10461f54030832d26d9002e1fa8005811a002c0098005003200b42798db5103241fc40b908b0972206c413811502a2074c09d815d008a0464318814a805b1a440094019802612e405b8612800b002c10584f3000a004e0058a99011a13cc05b80430a1605bc06e881d109e026c307813b16fe0c5c0c8400b811a002c009828700aa13cc05b80db0a1605bc40e884f0136183c09d8a7c802713cc10780db0a162bc40b7882301c61f54553831729f5002e05b84f31b6a2074427800b02ce206483f8003011a004c02a8125031606340aa860f0216160c08280190276054405b802d0d0e0e42016c2d505ae41fc3f584f3016e1a449b0811b0e263bc47be86fb03b2145c156860a8033160c2798db5103241fc25c80b70dfa05a49c087130d0e1a3c367819d025a0764007860b25023c8a009c4f31b6a2074427881920fe206c25c808d031a05440f98013003205a2009c8270972441c1a4400b80da03fc02340059b6a206483f81508007000c00285110119001600283170062000c28886e7058603740d7837700ba1f443bb80bc800b002c03880030016023400280030016023402686dd010e0a6c25894dd029e039c117860f00aa04aa005c5110005001600990de8007002c001815f006d000e00980390112004c0028039000600ec007802f005a04f40588f5b02863d1a017c013005e061c0589436805f06a405084c504d500b601680a104d6126401a40038072002c0098003006645e47be4003802600e400780031ee23d1c1398e388007004c01c8089002600140058039001e0104025805501e203740ea805d00b200bc08887890f1e1e443c9879d0fbe2054001839f074211b42698131009e361498e80b50eea1dec1c8885505ba02a404e400382221e2401781d5011e134c71b803d0092013c0a28002809f02c47334041800a00e400980410097)) (q (ReplayFast.packedGroup 3 0x12bc00b8015012e185c03580ed0185005e0de832b1d85005600780a300160374009808d001a022c0bf808f08de03d4768830900a5004e0068001014606bc02e80110006003c06e8012801b0044007800b01ba028c0af80d71dd600cc026830b012a053a005c00b0022003c001800101ba028c0068079035e0174009c25914e1003600780110146023406e800d02da00a40eb8017219600bc411831d0faa01ec1ba400780ba003c00880a301ba096400b4001846607140008013000e009423c869f0201001e01b8001801e028c0e1800701160204041815f018a22a404f8000800f05fc00581c306d6006400380d5014a) (q (ReplayFast.packedGroup 2 0x1c08f80130b0614441d94001802a03e400a85050002002c0068011001e00240398002802b00040d3400f82c6003a008c0cb0021000e0018a7e8027000c4e3400d8006297a005c003135900260018a7a800f000c50740018146053c008800f0016003406e80a300260234768808f02fe00041b580070012) (ReplayFast.packedGroup 1 0x1400180f903520002001c14f0a0a000400580110012131403980030bf60584064884900c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30044 : (runProg 6 (evenMask 217) (s30044,get4 s30044 0) p30044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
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
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h64 h70 h76 h78 h80 h87 h90 h104 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1165,(R (R Z4993 u12 12) u76 76),Z1165,Z1165⟩,⟨(R u109 Z1924 109),Z5791,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2779,Z7411,Z2779,Z2779⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3883,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1362,(R Z5194 u87 87),Z1362,Z1362⟩,⟨(R u43 Z2212 43),Z6404,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2934 113),Z7578,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4380 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z5337 u87 87),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6797 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3121 45),(R Z7702 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1029,Z4712,Z1029,Z1029⟩,⟨Z1660,(R (R Z5586 u87 87) u126 126),Z1660,Z1660⟩,⟨Z2626,Z7155,Z2626,Z2626⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z1215 8),(R (R Z5009 u12 12) u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u104 (R u70 Z1985 70) 104),(R Z5864 u126 126),(R u104 (R u70 Z1985 70) 104),(R u104 (R u70 Z1985 70) 104)⟩,⟨Z2809,(R Z7444 u94 94),Z2809,Z2809⟩⟩,⟨⟨Z326,(R (R Z4076 u12 12) u76 76),Z326,Z326⟩,⟨Z1392,Z5248,Z1392,Z1392⟩,⟨(R u107 Z2233 107),(R Z6492 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2996 u90 90),Z7610,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z936,Z4496,Z936,Z936⟩,⟨Z1574,Z5411,Z1574,Z1574⟩,⟨(R u113 Z2510 113),Z6841,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3232 u64 64),Z7750,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1064,(R (R Z4929 u12 12) u76 76),Z1064,Z1064⟩,⟨Z1755,(R Z5707 u126 126),Z1755,Z1755⟩,⟨Z2663,(R Z7199 u74 74),Z2663,Z2663⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1255 26),(R (R Z5025 u12 12) u76 76),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2048,(R Z6028 u64 64),Z2048,Z2048⟩,⟨Z2841,(R Z7487 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4104 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z5273,Z1412,Z1412⟩,⟨(R u107 Z2271 107),(R Z6625 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3041 107),Z7650,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z991,Z4568,Z991,Z991⟩,⟨Z1590,(R Z5539 u87 87),Z1590,Z1590⟩,⟨(R u49 Z2528 49),(R (R Z7052 u64 64) u74 74),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3263,(R Z7778 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z1104,(R (R Z4946 u12 12) u76 76),Z1104,Z1104⟩,⟨(R u107 Z1819 107),(R Z5741 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2680,(R Z7236 u74 74),Z2680,Z2680⟩,Z3593⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3860,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u26 Z1316 26),(R (R Z5041 u12 12) u76 76),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6294,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2875,(R Z7534 u94 94),Z2875,Z2875⟩⟩,⟨⟨Z736,Z4224,Z736,Z736⟩,⟨(R (R Z1463 u76 76) u90 90),Z5300,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u109 Z2322 109),(R Z6739 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3091,(R Z7672 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z1007,Z4636,Z1007,Z1007⟩,⟨(R Z1622 u87 87),(R Z5559 u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2575,Z7110,Z2575,Z2575⟩,⟨Z3322,(R Z7814 u64 64),Z3322,Z3322⟩⟩,⟨⟨Z1149,(R (R (R Z4964 u12 12) u76 76) u126 126),Z1149,Z1149⟩,⟨Z1873,Z5769,Z1873,Z1873⟩,⟨Z2734,(R (R Z7263 u74 74) u94 94),Z2734,Z2734⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1171,(R (R Z4997 u12 12) u76 76),Z1171,Z1171⟩,⟨Z1943,(R Z5816 u126 126),Z1943,Z1943⟩,⟨(R Z2784 u126 126),(R Z7422 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4053 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,Z5203,Z1371,Z1371⟩,⟨(R u43 Z2218 43),(R Z6416 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2947,(R Z7587 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4392 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u26 Z1520 26),Z5377,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6808,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3150 109),(R Z7711 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1033,(R Z4722 u126 126),Z1033,Z1033⟩,⟨(R u80 Z1670 80),Z5664,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨Z2639,(R Z7166 u64 64),Z2639,Z2639⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1220 8),(R (R Z5013 u12 12) u76 76),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2018 u40 40),(R Z5868 u126 126),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2818,(R Z7452 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4084 u12 12) u76 76),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1397,(R Z5256 u126 126),Z1397,Z1397⟩,⟨(R u107 Z2238 107),(R Z6566 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3002 43),Z7623,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z959,Z4520,Z959,Z959⟩,⟨Z1578,Z5483,Z1578,Z1578⟩,⟨(R u113 Z2514 113),Z6846,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3237,(R Z7762 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z1077,(R (R Z4933 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1772,Z5713,Z1772,Z1772⟩,⟨Z2668,(R (R Z7206 u74 74) u94 94),Z2668,Z2668⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1302 u90 90),(R (R Z5029 u12 12) u76 76),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u104 Z2080 104),(R Z6134 u94 94),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R Z2861 u40 40) u64 64),Z7502,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4108 u12 12) u76 76),Z512,Z512⟩,⟨(R u26 Z1417 26),Z5280,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R Z2294 u76 76),Z6682,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3047,(R Z7655 u94 94),Z3047,Z3047⟩⟩,⟨⟨Z995,(R Z4584 u126 126),Z995,Z995⟩,⟨Z1594,(R Z5543 u87 87),Z1594,Z1594⟩,⟨(R u49 Z2532 49),Z7078,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3298,(R Z7787 u94 94),Z3298,Z3298⟩⟩,⟨⟨Z1113,(R (R Z4951 u12 12) u76 76),Z1113,Z1113⟩,⟨Z1837,Z5746,Z1837,Z1837⟩,⟨(R u49 Z2694 49),(R Z7244 u74 74),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3613⟩⟩,⟨⟨⟨Z183,Z3866,Z183,Z183⟩,⟨(R u26 Z1320 26),(R (R (R Z5045 u12 12) u76 76) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6306,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u104 Z2880 104),(R Z7560 u64 64),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4248 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1467,(R Z5305 u126 126),Z1467,Z1467⟩,⟨(R u45 Z2330 45),(R Z6753 u74 74),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3098,Z7683,Z3098,Z3098⟩⟩,⟨⟨Z1017,Z4648,Z1017,Z1017⟩,⟨Z1626,(R Z5569 u87 87),Z1626,Z1626⟩,⟨(R u49 Z2588 49),(R Z7119 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3351,Z7825,Z3351,Z3351⟩⟩,⟨⟨Z1153,(R (R (R Z4969 u12 12) u76 76) u87 87),Z1153,Z1153⟩,⟨Z1879,Z5775,Z1879,Z1879⟩,⟨Z2750,(R Z7285 u74 74),Z2750,Z2750⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u8 Z1204 8),(R (R Z5001 u12 12) u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R Z1966 u6 6) u40 40),Z5831,(R (R Z1966 u6 6) u40 40),(R (R Z1966 u6 6) u40 40)⟩,⟨Z2791,Z7430,Z2791,Z2791⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4060 u12 12) u76 76),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1382,(R Z5224 u87 87),Z1382,Z1382⟩,⟨(R u43 Z2224 43),Z6462,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u26 Z2959 26),(R Z7597 u94 94),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z906,(R (R Z4414 u87 87) u126 126),Z906,Z906⟩,⟨(R u26 Z1526 26),Z5386,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z6820 u94 94),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3176,(R Z7731 u64 64),Z3176,Z3176⟩⟩,⟨⟨Z1037,(R Z4732 u126 126),Z1037,Z1037⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5671,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2649,(R Z7172 u64 64),Z2649,Z2649⟩,Z3496⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3795,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1240,(R (R Z5017 u12 12) u76 76),Z1240,Z1240⟩,⟨(R u104 Z2023 104),Z5984,(R u104 Z2023 104),(R u104 Z2023 104)⟩,⟨Z2830,(R Z7458 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4092 u12 12) u76 76),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1401,Z5263,Z1401,Z1401⟩,⟨(R u43 Z2243 43),(R Z6588 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3015 43),Z7630,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z982,Z4536,Z982,Z982⟩,⟨Z1582,(R Z5522 u87 87),Z1582,Z1582⟩,⟨(R u113 Z2518 113),(R Z6853 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3244,(R Z7767 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z1093,(R (R Z4937 u12 12) u76 76),Z1093,Z1093⟩,⟨Z1779,Z5720,Z1779,Z1779⟩,⟨Z2672,(R (R Z7218 u74 74) u94 94),Z2672,Z2672⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1308 26),(R (R Z5033 u12 12) u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u104 Z2087 104),(R Z6174 u74 74),(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2867,Z7508,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4112 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1428 26),Z5285,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2306 45),Z6696,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3073 u64 64),(R (R Z7659 u64 64) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z999,Z4592,Z999,Z999⟩,⟨Z1605,(R Z5547 u87 87),Z1605,Z1605⟩,⟨(R u113 Z2552 113),Z7087,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3311 u126 126),(R Z7791 u94 94),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩,⟨⟨(R u70 Z1127 70),(R (R Z4956 u12 12) u76 76),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1853,(R Z5752 u126 126),Z1853,Z1853⟩,⟨(R u113 Z2713 113),(R (R Z7248 u74 74) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3875,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u26 Z1324 26),(R (R (R Z5049 u12 12) u76 76) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2176,Z6332,Z2176,Z2176⟩,⟨Z2884,(R Z7569 u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u80 Z756 80),Z4324,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1489,Z5311,Z1489,Z1489⟩,⟨(R u45 Z2335 45),Z6781,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3102,(R Z7687 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z1021,(R Z4688 u126 126),Z1021,Z1021⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5575 u87 87) u126 126),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z7140 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3388,(R Z7832 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z1157,(R (R (R Z4973 u12 12) u76 76) u87 87),Z1157,Z1157⟩,⟨Z1883,(R Z5781 u126 126),Z1883,Z1883⟩,⟨Z2757,(R (R Z7291 u64 64) u74 74),Z2757,Z2757⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z1209 8),(R (R Z5005 u12 12) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u104 (R u70 Z1973 70) 104),(R Z5855 u126 126),(R u104 (R u70 Z1973 70) 104),(R u104 (R u70 Z1973 70) 104)⟩,⟨Z2796,Z7437,Z2796,Z2796⟩⟩,⟨⟨(R u8 Z308 8),(R (R (R Z4068 u12 12) u76 76) u87 87),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1388,(R Z5232 u87 87),Z1388,Z1388⟩,⟨(R u107 Z2228 107),Z6480,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2986,(R Z7602 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R Z931 u90 90),Z4480,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1534,Z5404,Z1534,Z1534⟩,⟨(R u113 Z2506 113),Z6829,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3182 u64 64),(R Z7737 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1041,(R (R Z4925 u12 12) u76 76),Z1041,Z1041⟩,⟨Z1731,Z5699,Z1731,Z1731⟩,⟨Z2653,(R Z7191 u74 74),Z2653,Z2653⟩,Z3505⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3811,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z5021 u12 12) u76 76),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u104 Z2029 104),(R Z5996 u94 94),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R Z2837 u87 87),(R Z7473 u64 64),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40),(R (R Z4100 u12 12) u76 76),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40)⟩,⟨Z1408,Z5267,Z1408,Z1408⟩,⟨(R u43 Z2248 43),(R (R Z6597 u64 64) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3031 107),(R Z7643 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z986,(R Z4548 u126 126),Z986,Z986⟩,⟨Z1586,(R Z5532 u87 87),Z1586,Z1586⟩,⟨(R u49 Z2523 49),(R Z6880 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3258,(R Z7773 u94 94),Z3258,Z3258⟩⟩,⟨⟨Z1097,(R (R Z4942 u12 12) u76 76),Z1097,Z1097⟩,⟨Z1784,Z5728,Z1784,Z1784⟩,⟨Z2676,(R Z7227 u74 74),Z2676,Z2676⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3840,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1312 26),(R (R Z5037 u12 12) u76 76),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u104 (R Z2098 u72 72) 104),(R Z6190 u74 74),(R u104 (R Z2098 u72 72) 104),(R u104 (R Z2098 u72 72) 104)⟩,⟨Z2871,(R Z7522 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4120 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1448,Z5295,Z1448,Z1448⟩,⟨(R u45 Z2310 45),(R Z6710 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3079,Z7665,Z3079,Z3079⟩⟩,⟨⟨Z1003,Z4612,Z1003,Z1003⟩,⟨Z1614,(R Z5554 u87 87),Z1614,Z1614⟩,⟨(R u113 Z2556 113),Z7099,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3315,(R (R Z7795 u64 64) u94 94),Z3315,Z3315⟩⟩,⟨⟨Z1134,(R (R Z4960 u12 12) u76 76),Z1134,Z1134⟩,⟨(R Z1862 u40 40),Z5764,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2720 113),(R (R Z7257 u74 74) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3879,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u26 Z1329 26),(R (R Z5053 u12 12) u76 76),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R (R Z2203 u74 74) u110 110),(R Z6348 u64 64),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨Z2916,Z7574,Z2916,Z2916⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4368,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1505,(R Z5331 u87 87),Z1505,Z1505⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6788,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3108 45),(R Z7696 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1025,Z4700,Z1025,Z1025⟩,⟨Z1656,(R Z5580 u87 87),Z1656,Z1656⟩,⟨(R u113 Z2613 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3397,(R Z7848 u64 64),Z3397,Z3397⟩⟩,⟨⟨Z1161,(R (R (R (R Z4977 u12 12) u76 76) u87 87) u126 126),Z1161,Z1161⟩,⟨(R u45 Z1898 45),Z5785,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2770,Z7401,Z2770,Z2770⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3713,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1166,(R (R Z4994 u12 12) u76 76),Z1166,Z1166⟩,⟨(R u109 Z1930 109),Z5810,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2781 u126 126),Z7412,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3884,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1365,Z5197,Z1365,Z1365⟩,⟨(R u43 Z2213 43),Z6406,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2937 113),(R Z7579 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4382 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1516 u77 77) u94 94),Z5358,(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6801,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3143 109),(R Z7703 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1030,(R Z4714 u126 126),Z1030,Z1030⟩,⟨(R u80 Z1661 80),Z5653,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨Z2628,(R Z7157 u64 64),Z2628,Z2628⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1217 8),(R (R (R Z5010 u12 12) u76 76) u126 126),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u70 Z1988 70),Z5865,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2810,Z7448,Z2810,Z2810⟩⟩,⟨⟨Z341,(R (R Z4078 u12 12) u76 76),Z341,Z341⟩,⟨Z1393,Z5249,Z1393,Z1393⟩,⟨(R u107 Z2234 107),(R Z6498 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7611 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z941,(R Z4506 u126 126),Z941,Z941⟩,⟨Z1575,(R Z5415 u126 126),Z1575,Z1575⟩,⟨(R u113 Z2511 113),Z6843,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3234 u64 64),(R Z7753 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1065,(R (R Z4930 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1756,Z5708,Z1756,Z1756⟩,⟨Z2664,(R Z7200 u74 74),Z2664,Z2664⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3820,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1292,(R (R Z5026 u12 12) u76 76),Z1292,Z1292⟩,⟨(R u104 Z2076 104),(R Z6102 u74 74),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2844,(R Z7488 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R Z4105 u12 12) u76 76),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1413,Z5274,Z1413,Z1413⟩,⟨(R u107 Z2273 107),(R Z6650 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3042 107),(R Z7651 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z992,Z4572,Z992,Z992⟩,⟨Z1591,(R (R Z5540 u87 87) u126 126),Z1591,Z1591⟩,⟨(R u49 Z2529 49),Z7069,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3295,(R Z7779 u94 94),Z3295,Z3295⟩⟩,⟨⟨Z1106,(R (R Z4947 u12 12) u76 76),Z1106,Z1106⟩,⟨(R u107 Z1827 107),Z5743,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),(R (R Z7237 u64 64) u74 74),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3861,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1317 26),(R (R Z5042 u12 12) u76 76),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6300,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u104 Z2876 104),(R Z7535 u94 94),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z741,Z4236,Z741,Z741⟩,⟨(R Z1464 u76 76),(R Z5301 u126 126),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2323 109),Z6745,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3093,Z7678,Z3093,Z3093⟩⟩,⟨⟨Z1008,Z4640,Z1008,Z1008⟩,⟨(R Z1623 u87 87),(R Z5561 u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2576 49),Z7114,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3325,Z7815,Z3325,Z3325⟩⟩,⟨⟨Z1150,(R (R Z4965 u12 12) u76 76),Z1150,Z1150⟩,⟨(R u104 Z1874 104),Z5770,(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2742,(R (R (R Z7264 u64 64) u74 74) u94 94),Z2742,Z2742⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1173,(R (R Z4998 u12 12) u76 76),Z1173,Z1173⟩,⟨Z1949,Z5825,Z1949,Z1949⟩,⟨(R Z2785 u126 126),Z7424,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z4054 u12 12) u76 76),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1374,Z5205,Z1374,Z1374⟩,⟨(R u43 Z2221 43),(R Z6448 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u26 Z2950 26),(R Z7588 u94 94),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4400 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1521,Z5378,Z1521,Z1521⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6809 u94 94),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u109 Z3151 109),(R Z7726 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1034,(R Z4724 u126 126),Z1034,Z1034⟩,⟨(R u80 Z1671 80),Z5667,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨Z2645,Z7167,Z2645,Z2645⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1221 8),(R (R Z5014 u12 12) u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2020 u40 40),Z5970,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2819,(R Z7453 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4088 u12 12) u76 76),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1398,Z5257,Z1398,Z1398⟩,⟨(R u107 Z2240 107),(R Z6582 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3005 43),(R Z7626 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z960,Z4524,Z960,Z960⟩,⟨Z1579,Z5499,Z1579,Z1579⟩,⟨(R u113 Z2515 113),(R Z6847 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3238,Z7763,Z3238,Z3238⟩⟩,⟨⟨(R Z1089 u87 87),(R (R Z4934 u12 12) u76 76),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1773,Z5714,Z1773,Z1773⟩,⟨Z2669,(R Z7215 u74 74),Z2669,Z2669⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1304 u90 90),(R (R Z5030 u12 12) u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u104 Z2081 104),Z6162,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7503 u94 94),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4109 u12 12) u76 76),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1420,Z5281,Z1420,Z1420⟩,⟨(R u45 Z2299 45),(R Z6686 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3052,(R Z7656 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z996,Z4585,Z996,Z996⟩,⟨Z1599,(R Z5544 u87 87),Z1599,Z1599⟩,⟨(R u113 Z2549 113),(R Z7081 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3299,(R Z7788 u94 94),Z3299,Z3299⟩⟩,⟨⟨Z1122,(R (R (R Z4952 u12 12) u76 76) u87 87),Z1122,Z1122⟩,⟨Z1840,(R Z5748 u126 126),Z1840,Z1840⟩,⟨(R u49 Z2700 49),(R Z7245 u74 74),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3868,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1321 26),(R (R Z5046 u12 12) u76 76),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6314 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2881,Z7561,Z2881,Z2881⟩⟩,⟨⟨(R Z749 u16 16),Z4252,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1468,Z5306,Z1468,Z1468⟩,⟨(R u45 Z2331 45),(R Z6754 u74 74),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3099,(R Z7684 u64 64),Z3099,Z3099⟩⟩,⟨⟨Z1018,Z4676,Z1018,Z1018⟩,⟨Z1630,(R (R Z5570 u87 87) u126 126),Z1630,Z1630⟩,⟨(R u49 Z2590 49),(R Z7128 u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3352,(R Z7826 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z1154,(R (R (R Z4970 u12 12) u76 76) u87 87),Z1154,Z1154⟩,⟨(R u104 Z1880 104),Z5776,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2751,(R (R Z7286 u64 64) u74 74),Z2751,Z2751⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1206,(R (R Z5002 u12 12) u76 76),Z1206,Z1206⟩,⟨(R (R Z1967 u6 6) u40 40),(R Z5833 u126 126),(R (R Z1967 u6 6) u40 40),(R (R Z1967 u6 6) u40 40)⟩,⟨Z2793,(R Z7433 u64 64),Z2793,Z2793⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z4062 u12 12) u76 76),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1383,(R Z5225 u87 87),Z1383,Z1383⟩,⟨(R u43 Z2225 43),Z6474,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u26 Z2962 26),(R Z7598 u94 94),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z921,(R (R Z4416 u87 87) u126 126),Z921,Z921⟩,⟨Z1528,Z5392,Z1528,Z1528⟩,⟨(R u49 Z2490 49),Z6824,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3179 u64 64),(R Z7732 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1038,(R (R Z4921 u12 12) u76 76),Z1038,Z1038⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5682,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2650,(R Z7188 u74 74),Z2650,Z2650⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1242,(R (R Z5018 u12 12) u76 76),Z1242,Z1242⟩,⟨(R u104 Z2025 104),Z5990,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2834,(R Z7459 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4096 u12 12) u76 76),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1403,Z5264,Z1403,Z1403⟩,⟨(R u43 Z2244 43),(R Z6590 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3018 43),(R Z7632 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z983 u87 87),Z4540,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1583,(R Z5527 u87 87),Z1583,Z1583⟩,⟨(R u113 Z2519 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3246,(R Z7768 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z1094 u87 87),(R (R (R Z4938 u12 12) u76 76) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1780,Z5722,Z1780,Z1780⟩,⟨Z2673,(R Z7223 u74 74),Z2673,Z2673⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1309 26),(R (R (R Z5034 u12 12) u76 76) u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u104 Z2089 104),(R Z6178 u74 74),(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨Z2868,Z7509,Z2868,Z2868⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4114 u12 12) u76 76) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1431,Z5287,Z1431,Z1431⟩,⟨(R u45 Z2307 45),(R Z6698 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3074 u64 64),Z7660,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1000,Z4600,Z1000,Z1000⟩,⟨Z1608,(R Z5548 u87 87),Z1608,Z1608⟩,⟨(R u113 Z2553 113),Z7091,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3312 u126 126),(R Z7792 u94 94),(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩,⟨⟨Z1128,(R (R Z4957 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1857,(R Z5759 u126 126),Z1857,Z1857⟩,⟨(R u113 Z2714 113),(R Z7253 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3876,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1325 26),(R (R Z5050 u12 12) u76 76),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2177,Z6334,Z2177,Z2177⟩,⟨(R u104 Z2885 104),Z7570,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u80 Z758 80),Z4340,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1490,(R Z5312 u126 126),Z1490,Z1490⟩,⟨(R u45 Z2337 45),Z6782,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3103,(R Z7688 u94 94),Z3103,Z3103⟩⟩,⟨⟨Z1022,Z4690,Z1022,Z1022⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5577 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),(R Z7141 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3392,Z7844,Z3392,Z3392⟩⟩,⟨⟨Z1158,(R (R (R Z4974 u12 12) u76 76) u87 87),Z1158,Z1158⟩,⟨Z1887,Z5782,Z1887,Z1887⟩,⟨Z2759,(R (R Z7292 u64 64) u74 74),Z2759,Z2759⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1210,(R (R Z5006 u12 12) u76 76),Z1210,Z1210⟩,⟨(R u70 Z1979 70),Z5856,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2797,Z7439,Z2797,Z2797⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4073 u12 12) u76 76),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1389,(R (R Z5233 u87 87) u126 126),Z1389,Z1389⟩,⟨(R u107 Z2229 107),Z6486,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2993 u126 126),(R Z7603 u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z932,Z4484,Z932,Z932⟩,⟨(R u26 Z1537 26),Z5408,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u113 Z2507 113),(R Z6830 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3183,(R Z7738 u94 94),Z3183,Z3183⟩⟩,⟨⟨Z1042,(R (R Z4926 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1742,(R Z5700 u126 126),Z1742,Z1742⟩,⟨Z2654,(R Z7192 u74 74),Z2654,Z2654⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5022 u12 12) u76 76),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u104 Z2032 104),Z6010,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R Z2838 u87 87),Z7481,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R Z4101 u12 12) u76 76),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1409,Z5268,Z1409,Z1409⟩,⟨(R u43 Z2250 43),(R (R Z6598 u64 64) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3033 107),Z7647,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z988 u87 87),Z4552,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1587,(R Z5534 u87 87),Z1587,Z1587⟩,⟨(R u49 Z2524 49),(R Z6882 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3260,(R Z7774 u94 94),Z3260,Z3260⟩⟩,⟨⟨Z1099,(R (R Z4943 u12 12) u76 76),Z1099,Z1099⟩,⟨(R u43 Z1789 43),(R Z5730 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2677,(R Z7228 u74 74),Z2677,Z2677⟩,Z3579⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨(R u26 Z1313 26),(R (R Z5038 u12 12) u76 76),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u104 (R Z2099 u72 72) 104),(R (R Z6198 u74 74) u94 94),(R u104 (R Z2099 u72 72) 104),(R u104 (R Z2099 u72 72) 104)⟩,⟨(R u104 Z2872 104),Z7526,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z559 u76 76),Z4196,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1457,(R Z5296 u126 126),Z1457,Z1457⟩,⟨(R u45 Z2311 45),Z6734,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3082,(R Z7666 u64 64),Z3082,Z3082⟩⟩,⟨⟨Z1004,(R Z4616 u126 126),Z1004,Z1004⟩,⟨Z1617,(R Z5555 u87 87),Z1617,Z1617⟩,⟨(R u113 Z2557 113),Z7103,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3316 u126 126),(R (R Z7796 u64 64) u94 94),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u70 Z1137 70),(R (R Z4961 u12 12) u76 76),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u104 Z1864 104),Z5765,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u113 Z2725 113),(R (R Z7260 u74 74) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3880,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1330 26),(R (R (R Z5054 u12 12) u76 76) u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z6366 u94 94),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R u113 Z2921 113),Z7575,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4374 u87 87),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1507,(R Z5333 u87 87),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6789,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3111 45),(R Z7697 u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1026,(R Z4702 u126 126),Z1026,Z1026⟩,⟨(R u80 Z1657 80),(R Z5581 u87 87),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2614 113),Z7149,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3399,(R Z7850 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z1162,(R (R (R Z4978 u12 12) u76 76) u87 87),Z1162,Z1162⟩,⟨(R u45 Z1899 45),(R Z5786 u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2772,(R Z7402 u94 94),Z2772,Z2772⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1167,(R (R Z4995 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u109 Z1931 109),(R Z5812 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2782 u126 126),(R Z7414 u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1368,Z5198,Z1368,Z1368⟩,⟨(R u43 Z2214 43),Z6410,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2942,Z7584,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4384 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1517 u77 77) u94 94),Z5368,(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨Z2435,(R Z6805 u64 64),Z2435,Z2435⟩,⟨(R u109 Z3145 109),(R (R Z7704 u64 64) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1031,(R Z4716 u126 126),Z1031,Z1031⟩,⟨(R u80 Z1668 80),Z5657,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨Z2633,Z7164,Z2633,Z2633⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u8 Z1218 8),(R (R Z5011 u12 12) u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1996,(R Z5866 u126 126),Z1996,Z1996⟩,⟨Z2815,Z7449,Z2815,Z2815⟩⟩,⟨⟨Z344,(R (R Z4080 u12 12) u76 76),Z344,Z344⟩,⟨Z1394,Z5253,Z1394,Z1394⟩,⟨(R u107 Z2235 107),(R Z6534 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2998 u90 90) u126 126),Z7614,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z957,(R Z4508 u126 126),Z957,Z957⟩,⟨Z1576,(R Z5421 u87 87),Z1576,Z1576⟩,⟨(R u113 Z2512 113),Z6844,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3235 u64 64),Z7759,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1067,(R (R Z4931 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1768,Z5709,Z1768,Z1768⟩,⟨Z2665,(R (R Z7201 u64 64) u74 74),Z2665,Z2665⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3821,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1293,(R (R (R Z5027 u12 12) u76 76) u126 126),Z1293,Z1293⟩,⟨(R u104 Z2077 104),Z6110,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2847,Z7489,Z2847,Z2847⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4106 u12 12) u76 76),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1414 26),(R Z5275 u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2274 107),Z6674,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3044 107),(R Z7652 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z993,Z4576,Z993,Z993⟩,⟨Z1592,(R Z5541 u87 87),Z1592,Z1592⟩,⟨(R u49 Z2530 49),Z7071,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3296,(R Z7780 u94 94),Z3296,Z3296⟩⟩,⟨⟨Z1108,(R (R Z4949 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u107 Z1828 107),Z5744,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2687 49),(R Z7238 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3608⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3863,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u26 Z1318 26),(R (R Z5043 u12 12) u76 76),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6302,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2877,(R Z7536 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R Z746 u16 16),Z4240,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1465 u76 76) u90 90),Z5303,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u109 Z2325 109),(R Z6747 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3094,(R Z7681 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z1009,(R Z4642 u126 126),Z1009,Z1009⟩,⟨(R Z1624 u87 87),(R Z5562 u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2577 49),Z7116,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3328,(R Z7816 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z1151,(R (R (R Z4967 u12 12) u76 76) u87 87),Z1151,Z1151⟩,⟨(R u104 Z1875 104),(R Z5772 u126 126),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2748,(R Z7270 u74 74),Z2748,Z2748⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1201,(R (R Z4999 u12 12) u76 76),Z1201,Z1201⟩,⟨(R Z1964 u40 40),Z5828,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2786 u126 126),(R Z7425 u94 94),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4055 u12 12) u76 76),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1377,(R Z5206 u126 126),Z1377,Z1377⟩,⟨(R u43 Z2222 43),(R Z6458 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2957,Z7593,Z2957,Z2957⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4408 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1523,Z5379,Z1523,Z1523⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6814,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3153 u126 126),Z7728,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1035,Z4728,Z1035,Z1035⟩,⟨(R Z1673 u94 94),Z5669,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2646,(R Z7169 u64 64),Z2646,Z2646⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1223,(R (R Z5015 u12 12) u76 76),Z1223,Z1223⟩,⟨(R Z2021 u40 40),Z5972,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2821,(R Z7456 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4089 u12 12) u76 76),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1399,Z5258,Z1399,Z1399⟩,⟨(R u107 Z2241 107),(R Z6584 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3007 43),Z7628,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z970,Z4532,Z970,Z970⟩,⟨Z1580,Z5502,Z1580,Z1580⟩,⟨(R u113 Z2516 113),(R Z6851 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3239,Z7764,Z3239,Z3239⟩⟩,⟨⟨(R Z1090 u87 87),(R (R (R Z4935 u12 12) u76 76) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1774,(R Z5715 u126 126),Z1774,Z1774⟩,⟨Z2670,(R Z7216 u74 74),Z2670,Z2670⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1305 u90 90),(R (R Z5031 u12 12) u76 76),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u104 Z2083 104),(R Z6165 u64 64),(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z7504,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4110 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u26 Z1424 26),Z5282,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2300 45),(R Z6688 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3054,(R Z7657 u94 94),Z3054,Z3054⟩⟩,⟨⟨Z997,Z4587,Z997,Z997⟩,⟨Z1601,(R Z5545 u87 87),Z1601,Z1601⟩,⟨(R u113 Z2550 113),Z7083,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3307,(R Z7789 u94 94),Z3307,Z3307⟩⟩,⟨⟨(R u70 Z1124 70),(R (R Z4954 u12 12) u76 76),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1847,Z5749,Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R Z7246 u74 74),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3873,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u26 Z1322 26),(R (R Z5047 u12 12) u76 76),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2155,(R Z6316 u94 94),Z2155,Z2155⟩,⟨(R u104 Z2882 104),(R Z7563 u64 64),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z750,Z4312,Z750,Z750⟩,⟨Z1471,Z5309,Z1471,Z1471⟩,⟨(R u45 Z2332 45),(R (R Z6755 u74 74) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3100,Z7685,Z3100,Z3100⟩⟩,⟨⟨Z1019,Z4680,Z1019,Z1019⟩,⟨(R Z1646 u16 16),(R Z5572 u87 87),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2591 49),(R Z7136 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3357,Z7828,Z3357,Z3357⟩⟩,⟨⟨Z1155,(R (R (R Z4971 u12 12) u76 76) u87 87),Z1155,Z1155⟩,⟨(R u104 Z1881 104),(R Z5777 u126 126),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2754,(R Z7288 u74 74),Z2754,Z2754⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z1207 8),(R (R Z5003 u12 12) u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z1969 u6 6) u40 40),(R Z5852 u126 126),(R (R Z1969 u6 6) u40 40),(R (R Z1969 u6 6) u40 40)⟩,⟨Z2794,Z7434,Z2794,Z2794⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z4064 u12 12) u76 76),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1385,(R Z5227 u87 87),Z1385,Z1385⟩,⟨(R u107 Z2226 107),Z6476,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u26 Z2965 26),(R Z7600 u94 94),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z922,(R Z4420 u87 87),Z922,Z922⟩,⟨(R u26 Z1530 26),Z5398,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2495 49),Z6825,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3180 u64 64),(R Z7733 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1039,(R (R Z4922 u12 12) u76 76),Z1039,Z1039⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5685 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2651,(R Z7189 u74 74),Z2651,Z2651⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1245,(R (R (R Z5019 u12 12) u76 76) u126 126),Z1245,Z1245⟩,⟨(R u104 Z2026 104),Z5992,(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨(R Z2835 u87 87),(R (R Z7460 u64 64) u94 94),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),(R (R Z4097 u12 12) u76 76),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40)⟩,⟨Z1404,Z5265,Z1404,Z1404⟩,⟨(R u43 Z2245 43),(R Z6594 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3019 43),Z7633,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z984 u87 87),Z4544,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1584,(R (R Z5530 u87 87) u126 126),Z1584,Z1584⟩,⟨(R u113 Z2521 113),(R Z6862 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3250,(R Z7771 u94 94),Z3250,Z3250⟩⟩,⟨⟨Z1095,(R (R Z4940 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1781,(R Z5723 u126 126),Z1781,Z1781⟩,⟨Z2674,(R Z7225 u74 74),Z2674,Z2674⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1310 26),(R (R Z5035 u12 12) u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u104 Z2092 104),(R Z6182 u74 74),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R u104 Z2869 104),(R Z7511 u64 64),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4116 u12 12) u76 76) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1444,Z5291,Z1444,Z1444⟩,⟨(R u45 Z2308 45),(R Z6700 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3075 u64 64),Z7663,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1001,Z4604,Z1001,Z1001⟩,⟨Z1610,(R (R Z5549 u87 87) u126 126),Z1610,Z1610⟩,⟨(R u113 Z2554 113),Z7095,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3313 u126 126),(R (R Z7793 u64 64) u94 94),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R u70 Z1131 70),(R (R Z4958 u12 12) u76 76),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1858 u40 40),Z5760,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2718 113),(R Z7255 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3619⟩⟩,⟨⟨⟨Z194,Z3877,Z194,Z194⟩,⟨(R u26 Z1326 26),(R (R Z5051 u12 12) u76 76),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2178,Z6336,Z2178,Z2178⟩,⟨(R u104 Z2886 104),Z7571,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R Z776 u77 77),Z4356,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1492,(R Z5313 u87 87),Z1492,Z1492⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6783,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3104,Z7693,Z3104,Z3104⟩⟩,⟨⟨Z1023,Z4692,Z1023,Z1023⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5578 u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),(R Z7142 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3393,(R Z7845 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z1159,(R (R (R Z4975 u12 12) u76 76) u87 87),Z1159,Z1159⟩,⟨Z1890,Z5783,Z1890,Z1890⟩,⟨Z2760,Z7399,Z2760,Z2760⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z1211 8),(R (R Z5007 u12 12) u76 76),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u104 Z1981 104),(R Z5860 u126 126),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2807,Z7442,Z2807,Z2807⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4074 u12 12) u76 76),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1390,(R Z5234 u87 87),Z1390,Z1390⟩,⟨(R u107 Z2230 107),Z6488,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2994 u90 90) u126 126),(R (R Z7604 u64 64) u94 94),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R Z933 u90 90),Z4492,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1572,Z5409,Z1572,Z1572⟩,⟨(R u113 Z2508 113),(R Z6839 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3184 u64 64),(R Z7739 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1044,(R (R Z4927 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1744,Z5701,Z1744,Z1744⟩,⟨Z2659,(R (R Z7193 u74 74) u94 94),Z2659,Z2659⟩,Z3517⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5023 u12 12) u76 76),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2038,Z6012,Z2038,Z2038⟩,⟨(R Z2839 u87 87),(R Z7482 u64 64),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40),(R (R Z4102 u12 12) u76 76),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40)⟩,⟨Z1410,Z5269,Z1410,Z1410⟩,⟨(R u107 Z2269 107),(R (R Z6599 u64 64) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3035 107),Z7648,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z989,Z4556,Z989,Z989⟩,⟨Z1588,(R Z5537 u87 87),Z1588,Z1588⟩,⟨(R u49 Z2525 49),(R Z6883 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3261,(R (R Z7775 u64 64) u94 94),Z3261,Z3261⟩⟩,⟨⟨Z1100,(R (R Z4944 u12 12) u76 76),Z1100,Z1100⟩,⟨(R u107 Z1815 107),Z5731,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2678,(R (R Z7229 u74 74) u94 94),Z2678,Z2678⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R u26 Z1314 26),(R (R Z5039 u12 12) u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u104 (R Z2100 u72 72) 104),(R Z6218 u74 74),(R u104 (R Z2100 u72 72) 104),(R u104 (R Z2100 u72 72) 104)⟩,⟨Z2873,(R Z7531 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u45 Z634 45),(R Z4200 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5297,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u45 Z2312 45),Z6735,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3085,Z7669,Z3085,Z3085⟩⟩,⟨⟨Z1005,Z4620,Z1005,Z1005⟩,⟨(R Z1619 u87 87),(R Z5556 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2558 113),(R Z7106 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3317,(R Z7802 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u70 Z1140 70),(R (R Z4962 u12 12) u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u104 Z1869 104),(R Z5766 u126 126),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u113 Z2726 113),(R (R Z7261 u74 74) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3881,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1360,(R (R Z5055 u12 12) u76 76),Z1360,Z1360⟩,⟨(R (R Z2206 u74 74) u110 110),Z6386,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R u113 Z2924 113),Z7576,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4376 u87 87),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1510,(R Z5335 u87 87),Z1510,Z1510⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6792 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3115 45),(R Z7700 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1027,(R Z4704 u126 126),Z1027,Z1027⟩,⟨Z1658,(R (R Z5582 u87 87) u126 126),Z1658,Z1658⟩,⟨(R u113 Z2616 113),Z7150,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3460,(R Z7851 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z1163,(R (R Z4991 u12 12) u76 76),Z1163,Z1163⟩,⟨(R u45 Z1904 45),Z5787,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2773,Z7406,Z2773,Z2773⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1168,(R (R Z4996 u12 12) u76 76),Z1168,Z1168⟩,⟨Z1939,(R Z5814 u126 126),Z1939,Z1939⟩,⟨Z2783,Z7419,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,Z5201,Z1369,Z1369⟩,⟨(R u43 Z2216 43),(R Z6414 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2946,Z7586,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4388 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1518 u77 77),Z5376,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6806,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u109 Z3147 109),Z7708,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1032,Z4720,Z1032,Z1032⟩,⟨Z1669,Z5658,Z1669,Z1669⟩,⟨Z2636,Z7165,Z2636,Z2636⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1219,(R (R Z5012 u12 12) u76 76),Z1219,Z1219⟩,⟨(R Z2017 u40 40),Z5867,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2816,Z7451,Z2816,Z2816⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4082 u12 12) u76 76),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1395,Z5255,Z1395,Z1395⟩,⟨(R u107 Z2236 107),Z6556,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2999,(R Z7617 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z958,Z4512,Z958,Z958⟩,⟨Z1577,Z5459,Z1577,Z1577⟩,⟨(R u113 Z2513 113),Z6845,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3236 u64 64),Z7760,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1076,(R (R Z4932 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1771,Z5712,Z1771,Z1771⟩,⟨Z2667,(R Z7204 u74 74),Z2667,Z2667⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1301 u90 90),(R (R Z5028 u12 12) u76 76),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u104 Z2078 104),Z6126,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2853,(R Z7492 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u26 Z479 26),(R (R Z4107 u12 12) u76 76),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1415 26),Z5276,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2276 107),Z6676,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3045 107),(R Z7653 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z994,Z4580,Z994,Z994⟩,⟨Z1593,(R Z5542 u87 87),Z1593,Z1593⟩,⟨(R u49 Z2531 49),(R Z7073 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3297,(R (R Z7781 u64 64) u94 94),Z3297,Z3297⟩⟩,⟨⟨Z1110,(R (R (R Z4950 u12 12) u76 76) u126 126),Z1110,Z1110⟩,⟨Z1833,(R Z5745 u126 126),Z1833,Z1833⟩,⟨(R u49 Z2688 49),(R (R Z7239 u74 74) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3609⟩⟩,⟨⟨⟨Z177,Z3864,Z177,Z177⟩,⟨(R u26 Z1319 26),(R (R Z5044 u12 12) u76 76),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6304,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u104 Z2878 104),(R (R Z7538 u64 64) u94 94),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4246 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1466,Z5304,Z1466,Z1466⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z6749 u74 74),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3096,Z7682,Z3096,Z3096⟩⟩,⟨⟨Z1016,(R Z4644 u126 126),Z1016,Z1016⟩,⟨Z1625,(R Z5567 u87 87),Z1625,Z1625⟩,⟨(R u49 Z2579 49),(R Z7117 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3337,(R Z7817 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z1152,(R (R (R Z4968 u12 12) u76 76) u87 87),Z1152,Z1152⟩,⟨(R u104 Z1876 104),Z5773,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2749,(R (R Z7271 u64 64) u74 74),Z2749,Z2749⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1203,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1203,Z1203⟩,⟨(R (R Z1965 u6 6) u40 40),(R Z5830 u126 126),(R (R Z1965 u6 6) u40 40),(R (R Z1965 u6 6) u40 40)⟩,⟨Z2787,Z7429,Z2787,Z2787⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4056 u12 12) u76 76),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1381,(R Z5223 u87 87),Z1381,Z1381⟩,⟨(R u43 Z2223 43),(R Z6460 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2958,Z7595,Z2958,Z2958⟩⟩,⟨⟨(R u26 Z901 26),(R Z4412 u87 87),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R u26 Z1524 26),Z5381,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z6819,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨Z3163,(R Z7729 u64 64),Z3163,Z3163⟩⟩,⟨⟨Z1036,(R Z4730 u126 126),Z1036,Z1036⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5670 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2648,(R Z7171 u64 64),Z2648,Z2648⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1238,(R (R Z5016 u12 12) u76 76),Z1238,Z1238⟩,⟨Z2022,Z5982,Z2022,Z2022⟩,⟨Z2827,(R Z7457 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4091 u12 12) u76 76),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1400,Z5262,Z1400,Z1400⟩,⟨Z2242,(R Z6586 u94 94),Z2242,Z2242⟩,⟨(R u43 Z3009 43),(R Z7629 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z971,Z4534,Z971,Z971⟩,⟨Z1581,(R Z5521 u87 87),Z1581,Z1581⟩,⟨(R u113 Z2517 113),(R Z6852 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3241,(R Z7765 u64 64),Z3241,Z3241⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z4936 u12 12) u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1778,Z5716,Z1778,Z1778⟩,⟨Z2671,(R Z7217 u74 74),Z2671,Z2671⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1306,(R (R Z5032 u12 12) u76 76),Z1306,Z1306⟩,⟨(R u104 Z2086 104),(R Z6166 u64 64),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7507,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4111 u12 12) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1426 26),Z5284,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2301 45),Z6694,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3067,(R Z7658 u94 94),Z3067,Z3067⟩⟩,⟨⟨Z998,Z4588,Z998,Z998⟩,⟨Z1602,(R Z5546 u87 87),Z1602,Z1602⟩,⟨(R u113 Z2551 113),(R Z7086 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3308,(R (R Z7790 u64 64) u94 94),Z3308,Z3308⟩⟩,⟨⟨Z1125,(R (R Z4955 u12 12) u76 76),Z1125,Z1125⟩,⟨Z1851,(R Z5750 u126 126),Z1851,Z1851⟩,⟨(R u113 Z2712 113),(R (R Z7247 u64 64) u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3616⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3874,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1323 26),(R (R Z5048 u12 12) u76 76),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2175,Z6330,Z2175,Z2175⟩,⟨(R u104 Z2883 104),Z7568,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4316 u87 87),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1477,(R Z5310 u126 126),Z1477,Z1477⟩,⟨(R u45 Z2334 45),Z6779,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3101,(R Z7686 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z1020,Z4684,Z1020,Z1020⟩,⟨(R Z1647 u64 64),(R Z5574 u87 87),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2602 113),(R Z7138 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3359,(R Z7829 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z1156,(R (R (R Z4972 u12 12) u76 76) u87 87),Z1156,Z1156⟩,⟨(R u104 Z1882 104),Z5779,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2756,(R (R Z7289 u64 64) u74 74),Z2756,Z2756⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1208,(R (R Z5004 u12 12) u76 76),Z1208,Z1208⟩,⟨(R u104 Z1970 104),Z5854,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2795,(R Z7435 u94 94),Z2795,Z2795⟩⟩,⟨⟨Z300,(R (R (R Z4066 u12 12) u76 76) u87 87),Z300,Z300⟩,⟨Z1387,(R Z5230 u87 87),Z1387,Z1387⟩,⟨(R u107 Z2227 107),Z6478,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2975,(R Z7601 u94 94),Z2975,Z2975⟩⟩,⟨⟨(R Z930 u90 90),Z4470,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u26 Z1532 26),Z5403,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u49 Z2505 49),(R Z6828 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3181 u64 64),(R Z7736 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1040,(R (R (R Z4923 u12 12) u76 76) u87 87),Z1040,Z1040⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5697,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2652,(R Z7190 u74 74),Z2652,Z2652⟩,Z3501⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3810,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5020 u12 12) u76 76),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u104 Z2028 104),(R Z5994 u94 94),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R Z2836 u87 87),(R Z7467 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R u8 (R Z376 u6 6) 8) u40 40),(R (R Z4099 u12 12) u76 76),(R (R u8 (R Z376 u6 6) 8) u40 40),(R (R u8 (R Z376 u6 6) 8) u40 40)⟩,⟨Z1407,(R Z5266 u126 126),Z1407,Z1407⟩,⟨(R u43 Z2247 43),(R Z6596 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3028 107),Z7641,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4546 u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1585,(R Z5531 u87 87),Z1585,Z1585⟩,⟨Z2522,(R Z6877 u64 64),Z2522,Z2522⟩,⟨Z3252,(R Z7772 u94 94),Z3252,Z3252⟩⟩,⟨⟨Z1096,(R (R Z4941 u12 12) u76 76),Z1096,Z1096⟩,⟨Z1782,Z5727,Z1782,Z1782⟩,⟨Z2675,(R (R Z7226 u64 64) u74 74),Z2675,Z2675⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3833,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1311 26),(R (R Z5036 u12 12) u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u104 (R Z2097 u72 72) 104),(R Z6186 u74 74),(R u104 (R Z2097 u72 72) 104),(R u104 (R Z2097 u72 72) 104)⟩,⟨Z2870,(R Z7513 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4118 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1446,Z5293,Z1446,Z1446⟩,⟨(R u45 Z2309 45),(R Z6706 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3078 u64 64),Z7664,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1002,Z4608,Z1002,Z1002⟩,⟨Z1611,(R Z5550 u87 87),Z1611,Z1611⟩,⟨(R u113 Z2555 113),(R Z7098 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3314 u126 126),(R Z7794 u94 94),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u70 Z1133 70),(R (R Z4959 u12 12) u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1859 u40 40),Z5763,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2719 113),(R (R Z7256 u64 64) u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3878,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1327 26),(R (R (R Z5052 u12 12) u76 76) u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2202 u110 110),(R Z6346 u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2888,Z7573,Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4360,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1503,(R Z5330 u87 87),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6784 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3105,Z7695,Z3105,Z3105⟩⟩,⟨⟨Z1024,Z4696,Z1024,Z1024⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5579 u87 87) u126 126),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),(R Z7143 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3395,(R Z7847 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z1160,(R (R (R Z4976 u12 12) u76 76) u87 87),Z1160,Z1160⟩,⟨(R u45 Z1892 45),(R Z5784 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2764,Z7400,Z2764,Z2764⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u8 Z1213 8),(R (R Z5008 u12 12) u76 76),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u104 (R u70 Z1982 70) 104),Z5863,(R u104 (R u70 Z1982 70) 104),(R u104 (R u70 Z1982 70) 104)⟩,⟨Z2808,(R Z7443 u64 64),Z2808,Z2808⟩⟩,⟨⟨Z320,(R (R Z4075 u12 12) u76 76),Z320,Z320⟩,⟨Z1391,Z5247,Z1391,Z1391⟩,⟨(R u107 Z2232 107),(R Z6490 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2995 u90 90) u126 126),Z7608,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R Z934 u90 90),Z4494,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1573,(R Z5410 u126 126),Z1573,Z1573⟩,⟨(R u113 Z2509 113),Z6840,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3211,(R (R Z7740 u64 64) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z1063,(R (R Z4928 u12 12) u76 76),Z1063,Z1063⟩,⟨Z1754,Z5706,Z1754,Z1754⟩,⟨Z2662,(R Z7197 u74 74),Z2662,Z2662⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,(R (R Z5024 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2041,(R Z6026 u64 64),Z2041,Z2041⟩,⟨Z2840,(R Z7485 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z406,(R (R Z4103 u12 12) u76 76),Z406,Z406⟩,⟨Z1411,Z5270,Z1411,Z1411⟩,⟨(R u107 Z2270 107),(R (R Z6600 u64 64) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3037 107),Z7649,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z990,Z4560,Z990,Z990⟩,⟨Z1589,(R Z5538 u87 87),Z1589,Z1589⟩,⟨(R u49 Z2526 49),(R (R Z7044 u74 74) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3262,(R Z7777 u94 94),Z3262,Z3262⟩⟩,⟨⟨Z1102,(R (R Z4945 u12 12) u76 76),Z1102,Z1102⟩,⟨(R u107 Z1818 107),Z5738,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2679,(R Z7234 u74 74),Z2679,Z2679⟩,Z3591⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3859,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u26 Z1315 26),(R (R (R Z5040 u12 12) u76 76) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u104 (R Z2101 u72 72) 104),(R (R Z6230 u64 64) u74 74),(R u104 (R Z2101 u72 72) 104),(R u104 (R Z2101 u72 72) 104)⟩,⟨(R u104 Z2874 104),(R Z7532 u94 94),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z724,Z4212,Z724,Z724⟩,⟨(R (R Z1462 u76 76) u90 90),Z5298,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u109 Z2320 109),Z6736,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3089,Z7671,Z3089,Z3089⟩⟩,⟨⟨Z1006,Z4632,Z1006,Z1006⟩,⟨(R Z1620 u87 87),(R Z5558 u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨Z2574,(R Z7109 u94 94),Z2574,Z2574⟩,⟨Z3321,(R Z7811 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z1143 u94 94),(R (R Z4963 u12 12) u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u104 Z1870 104),Z5767,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2731,(R (R Z7262 u74 74) u94 94),Z2731,Z2731⟩,Z3639⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3882,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1361,(R (R (R Z5056 u12 12) u76 76) u126 126),Z1361,Z1361⟩,⟨(R u43 Z2210 43),Z6394,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2928 113),(R Z7577 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4378 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1513 u77 77) u94 94),(R Z5336 u87 87),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6794,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3117 45),(R Z7701 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1028,Z4708,Z1028,Z1028⟩,⟨(R u80 Z1659 80),(R Z5585 u87 87),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2617 113),(R Z7151 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3462,(R Z7852 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z1164,(R (R Z4992 u12 12) u76 76),Z1164,Z1164⟩,⟨(R u109 Z1918 109),(R Z5788 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2776,(R Z7410 u64 64),Z2776,Z2776⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30044 ok30044)
