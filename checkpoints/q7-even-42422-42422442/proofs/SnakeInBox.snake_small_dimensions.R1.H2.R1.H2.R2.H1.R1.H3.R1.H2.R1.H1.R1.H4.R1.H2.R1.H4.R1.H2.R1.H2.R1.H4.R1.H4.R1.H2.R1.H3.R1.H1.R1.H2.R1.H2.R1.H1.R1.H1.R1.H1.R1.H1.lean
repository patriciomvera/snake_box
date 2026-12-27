import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 12349390886) (lf 57349)) (node (lf 127005875314855) (lf 684626315713904656) (lf 1098986073566904388) (lf 127005875314855)) (node (lf 69823216672815) (lf 837769590141796398) (lf 69823216672815) (lf 69823216672815)) (node (lf 761883) (lf 1071972721737187378) (lf 761883) (lf 761883))) (node (node (lf 110510650499207) (lf 3408207) (lf 17181573200) (lf 110510650499207)) (node (lf 59926403964965) (lf 711652312061558808) (lf 1153055660998295662) (lf 59926403964965)) (node (lf 5302198343) (lf 116560447045686) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 6936741458422261956616) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898509) (lf 878307490117713936) (lf 6936768496512700645414) (lf 44531361898509)) (node (lf 35737416605713) (lf 837756396002197534) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827939109294114947084) (lf 1144019866925006912) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 140748628738060) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101715094446217) (lf 13087719478) (lf 1044936280431722544) (lf 101715094446217)) (node (lf 106115288604825) (lf 92367030173736) (lf 106115288604825) (lf 106115288604825)) (node (lf 696403) (lf 116009482878988) (lf 696403) (lf 696403)) (node (lf 1144050111280365750) (lf 1153019370671587342) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1335443) (lf 3227941) (lf 17181261866) (lf 1335443)) (node (lf 57727112224777) (lf 774698308798349328) (lf 8707718990081450033212) (lf 57727112224777)) (node (lf 1144019871287689374) (lf 927847081589604398) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 2056347) (lf 1044951124644003900) (lf 2056347) (lf 2056347))) (node (node (lf 7379454313395251101828) (lf 3490139) (lf 828755800930730020) (lf 7379454313395251101828)) (node (lf 103915728511147) (lf 7527091320773662916632) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729259970569) (lf 105565599039546) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 140749837500424) (lf 7449927719) (lf 7449927719))) (node (node (lf 114358941237384) (lf 107212987285534) (lf 1153025969352065062) (lf 114358941237384)) (node (lf 63225610002451) (lf 7084387480700872769566) (lf 63225610002451) (lf 63225610002451)) (node (lf 100949364644899552838074382) (lf 1144024264971518024) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144045712696983758) (lf 140749299908620) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1532059) (lf 13087801408) (lf 7674728336952530599984) (lf 1532059)) (node (lf 94905178124558541550665770) (lf 8265042157312772997160) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1098997070630109380) (lf 17181597708) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 14093884496544902398014) (lf 12349243412) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 134152364916786) (lf 13221666949)) (node (lf 128105521160357) (lf 9371765723749927010320) (lf 1153029269497610302) (lf 128105521160357)) (node (lf 141300197728441) (lf 1008922871206674478) (lf 141300197728441) (lf 141300197728441)) (node (lf 1585320401457348696) (lf 846751500762972168) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217707533) (lf 3178861) (lf 828760198977306660) (lf 42334217707533)) (node (lf 34637904994347) (lf 900803495874592792) (lf 34637904994347) (lf 34637904994347)) (node (lf 128106595131529) (lf 9371954898024021098554) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 738671705165299724) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10268876947) (lf 878301994170105896) (lf 855785095679164458) (lf 10268876947)) (node (lf 1387141673934684180) (lf 105563719991326) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 44535523155985) (lf 123159127523406) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510992464) (lf 140750239547404) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10551960982613777367054) (lf 13825761358) (lf 1153055656837546032) (lf 10551960982613777367054)) (node (lf 9224227824150620029082) (lf 11275272232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023641) (lf 14966816828) (lf 2023641) (lf 2023641)) (node (lf 141304358772929) (lf 9002803822876323872788) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 17181409340) (lf 13356032135)) (node (lf 90067113590792198824411146) (lf 8265060158517142978576) (lf 1153051260133146692) (lf 90067113590792198824411146)) (node (lf 97926681115941660810297348) (lf 7527109351664846848054) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 107761266884616) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365067) (lf 3473785) (lf 1153025969217847332) (lf 87420906365067)) (node (lf 61026049777679) (lf 10201464856) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 918839884616663104) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 15838576652) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546515) (lf 123158389325870) (lf 8707908131370195288106) (lf 10671546515)) (node (lf 105015777091735) (lf 116558836432926) (lf 105015777091735) (lf 105015777091735)) (node (lf 62128917192721) (lf 139653010145376) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443654356) (lf 91268994875406) (lf 16443654356) (lf 16443654356))) (node (node (lf 1351717) (lf 13087211632) (lf 8560226096787239862322) (lf 1351717)) (node (lf 35738356244527) (lf 918828889500385324) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510288969) (lf 1062965521677123622) (lf 6510288969) (lf 6510288969)) (node (lf 3178761) (lf 9003074038853966594068) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 17181229094) (lf 1106053)) (node (lf 1035920284480454790) (lf 711647909048991760) (lf 1098992670636671056) (lf 1035920284480454790)) (node (lf 106115691405471) (lf 927841584031383598) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007691) (lf 116011094704188) (lf 1007691) (lf 1007691))) (node (node (lf 84122371432581) (lf 3539279) (lf 17181769832) (lf 84122371432581)) (node (lf 33538393350181) (lf 92369177608216) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503794375) (lf 123157516910646) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 6936768480020026228744) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175837705) (lf 107212048367632) (lf 828760199111524390) (lf 26939175837705)) (node (lf 62126769446953) (lf 86869472034846) (lf 62126769446953) (lf 62126769446953)) (node (lf 130305886871749) (lf 8265060189303468556360) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307833036972) (lf 936842186350477324) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 828746454143238280) (lf 13087752250) (lf 140749837828144) (lf 828746454143238280)) (node (lf 101717040758936) (lf 100066832859176) (lf 101717040758936) (lf 101717040758936)) (node (lf 1728707) (lf 116010288283660) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466164312) (lf 8781496933888400261134) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 872488965) (lf 3211559) (lf 104465416306736) (lf 872488965)) (node (lf 101716168335525) (lf 864770297587679248) (lf 8560172059089269456956) (lf 101716168335525)) (node (lf 1441187619047702576) (lf 12885426222) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 1098994320709419076) (lf 6241820749) (lf 6241820749))) (node (node (lf 1138699) (lf 3440993) (lf 8707628904894762926116) (lf 1138699)) (node (lf 130304812884139) (lf 9371765728147973521432) (lf 130304812884139) (lf 130304812884139)) (node (lf 99135754527523827993837576) (lf 900822187572265018) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 8560136001704948105224) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422724115) (lf 918841536971112478) (lf 1153055656166457382) (lf 3422724115)) (node (lf 1089973376418857106) (lf 8264979101420431556638) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912858267791) (lf 927853680941187148) (lf 114912858267791) (lf 114912858267791)) (node (lf 139654017630414) (lf 127555697704972) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 12550627475) (lf 109964249989192) (lf 1153029268558086192) (lf 12550627475)) (node (lf 105016045559979) (lf 112161460944936) (lf 105016045559979) (lf 105016045559979)) (node (lf 778329) (lf 950367283447365652) (lf 778329) (lf 778329)) (node (lf 141304358985975) (lf 134150351650836) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 13154844740) (lf 1006706695)) (node (lf 128104984289417) (lf 7600923328666862616592) (lf 9003056047545201262654) (lf 128104984289417)) (node (lf 1153027620231151800) (lf 123152819290158) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564909264) (lf 6493893499862860808200) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9887797121270329483274) (lf 3375473) (lf 846777896021753892) (lf 9887797121270329483274)) (node (lf 26941189316623) (lf 8265060162915189489688) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906121) (lf 12483231802) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751456828358694338600) (lf 140747420631052) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 117108257235077) (lf 11275624488) (lf 140749837778986) (lf 117108257235077)) (node (lf 1499191) (lf 8265042151815214858270) (lf 1499191) (lf 1499191)) (node (lf 62128917192783) (lf 13825409102) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 1062963868517138444) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 999903581552459926) (lf 116561319755860) (lf 1071957878330212402) (lf 999903581552459926)) (node (lf 1548349) (lf 11543101484) (lf 1548349) (lf 1548349)) (node (lf 1728663) (lf 16376291444) (lf 1728663) (lf 1728663)) (node (lf 141304291655872) (lf 9002812830075578630164) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 22541666164743) (lf 3227973) (lf 130854635290686) (lf 22541666164743)) (node (lf 837764100167843978) (lf 113259361976336) (lf 8781695128555888640080) (lf 837764100167843978)) (node (lf 112713432342661) (lf 837769594302578742) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 130851011411976) (lf 1990891) (lf 1990891))) (node (node (lf 113810124972175) (lf 3219847) (lf 1153035864822644772) (lf 113810124972175)) (node (lf 1450033) (lf 756691601904173086) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 927847083871420480) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 765702099425329164) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282159239) (lf 13087211566) (lf 1153051258388316202) (lf 12282159239)) (node (lf 105015642841239) (lf 10604118046) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085573321) (lf 17046683768) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023543) (lf 104463134605326) (lf 2023543) (lf 2023543))) (node (node (lf 125905692598437) (lf 1335416) (lf 9003083062545895768114) (lf 125905692598437)) (node (lf 35738356211743) (lf 927836089292013612) (lf 35738356211743) (lf 35738356211743)) (node (lf 5973286937) (lf 1098994318964588586) (lf 5973286937) (lf 5973286937)) (node (lf 3326217) (lf 93469494558756) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 103365502009386) (lf 1597573)) (node (lf 26940786663461) (lf 7379409277394614468624) (lf 140753059119208) (lf 26940786663461)) (node (lf 140200686117023) (lf 100063611633710) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827019) (lf 127557510299752) (lf 1827019) (lf 1827019))) (node (node (lf 110511187370117) (lf 3490133) (lf 17181818990) (lf 110511187370117)) (node (lf 59927477755949) (lf 9371720692151699734552) (lf 59927477755949) (lf 59927477755949)) (node (lf 15503777927) (lf 1144014369366868022) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 9002803816279254106120) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389090457605750796) (lf 878288798956634136) (lf 855785095410728998) (lf 10035389090457605750796)) (node (lf 97318390276241) (lf 7084369466302363254814) (lf 97318390276241) (lf 97318390276241)) (node (lf 129756332400842) (lf 113263120072776) (lf 129756332400842) (lf 129756332400842)) (node (lf 62129856929871) (lf 140748897206284) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 972878684850667656) (lf 918839888039215168) (lf 8560136023695180660784) (lf 972878684850667656)) (node (lf 34638710399027) (lf 837761897184313384) (lf 34638710399027) (lf 34638710399027)) (node (lf 64327135043605) (lf 14966784012) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523833403) (lf 8560226076996030562318) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 129754184122416) (lf 1409392645)) (node (lf 128104984289447) (lf 79172890640400) (lf 9003056046445689634876) (lf 128104984289447)) (node (lf 175926223011888) (lf 109959216431150) (lf 175926223011888) (lf 175926223011888)) (node (lf 778271) (lf 140753059340392) (lf 778271) (lf 778271))) (node (node (lf 10403045515) (lf 3539297) (lf 828759099465662500) (lf 10403045515)) (node (lf 130304812884133) (lf 102264782405656) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 927843785873408058) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1153029265873731592) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 10603487262) (lf 8707655929791062081578) (lf 12013707411)) (node (lf 7852236851) (lf 9371783745845017919518) (lf 7852236851) (lf 7852236851)) (node (lf 131405532684431) (lf 123158993305676) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946225) (lf 855787287454646284) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12617728148) (lf 927853686511222860) (lf 9002947953457562779696) (lf 12617728148)) (node (lf 103916399583387) (lf 116559507521576) (lf 103916399583387) (lf 103916399583387)) (node (lf 778263) (lf 14966620196) (lf 778263) (lf 778263)) (node (lf 141304358953151) (lf 6936714443421567451156) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 16376070260) (lf 9597689991)) (node (lf 8560081976655523119240) (lf 9371810759746200797200) (lf 1153051259730493502) (lf 8560081976655523119240)) (node (lf 581699) (lf 8053981230) (lf 581699) (lf 581699)) (node (lf 876645) (lf 90169080578056) (lf 876645) (lf 876645))) (node (node (lf 43431850270731) (lf 3482023) (lf 1098979475154960420) (lf 43431850270731)) (node (lf 34637770743847) (lf 113259898847256) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262138234951729288) (lf 7600959383852160712768) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542568) (lf 11811553292) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 2080579607) (lf 11543273516) (lf 8707709972986590625834) (lf 2080579607)) (node (lf 11437512784544503578646) (lf 7822338308443889827870) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 62127843418185) (lf 123159530176596) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443662515) (lf 1099005860212703244) (lf 16443662515) (lf 16443662515))) (node (node (lf 303139) (lf 1144030866671910996) (lf 7231970451485188653106) (lf 303139)) (node (lf 4362575917) (lf 8264979109117012951084) (lf 4362575917) (lf 4362575917)) (node (lf 1630359) (lf 950356289404665892) (lf 1630359) (lf 1630359)) (node (lf 3195139) (lf 1098979474081218580) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926082057) (lf 3375433) (lf 127556503011396) (lf 40134926082057)) (node (lf 1053944578863022218) (lf 123154966773776) (lf 1153055658985029712) (lf 1053944578863022218)) (node (lf 117111747289221) (lf 864791192066850870) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 6493992579054663139336) (lf 1990819) (lf 1990819))) (node (node (lf 7600770206283894702214) (lf 3408255) (lf 8781713118765142343716) (lf 7600770206283894702214)) (node (lf 35737416622121) (lf 756691606333358110) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535388872717) (lf 954868682172563520) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 882795691481792524) (lf 15772246187) (lf 15772246187))) (node (node (lf 10330573011789929414664) (lf 139651063988270) (lf 7010564485504485965872) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 139648580960286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 114912724066449) (lf 950362884595482632) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147447) (lf 130851414065166) (lf 8121147447) (lf 8121147447))) (node (node (lf 1026913085091496068) (lf 17047249022) (lf 1062952878501363772) (lf 1026913085091496068)) (node (lf 69823350956063) (lf 1008900882047959084) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368537) (lf 950362887279837232) (lf 14564368537) (lf 14564368537)) (node (lf 3293453) (lf 103365099356196) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 127554758180906) (lf 1597575)) (node (lf 57727649128487) (lf 756683905322778640) (lf 1099009163311087726) (lf 57727649128487)) (node (lf 140200551833759) (lf 1008908577555300398) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056403) (lf 17181597880) (lf 2056403) (lf 2056403))) (node (node (lf 110512261177481) (lf 3473751) (lf 7010510435711887654948) (lf 110512261177481)) (node (lf 59926403915789) (lf 10200924184) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 7527136375461634375738) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 1153019370268934152) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697059465) (lf 107212585173016) (lf 140749837746214) (lf 114908697059465)) (node (lf 105564995944592) (lf 819742001116659742) (lf 105564995944592) (lf 105564995944592)) (node (lf 100949364644900102929465414) (lf 1008916275210747976) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856700463) (lf 1044931877552914444) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3959676955) (lf 105564055994432) (lf 8707718983484380266544) (lf 3959676955)) (node (lf 67624059232307) (lf 864783494948585512) (lf 67624059232307) (lf 67624059232307)) (node (lf 102762974708232082422267924) (lf 122608297689100) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16846250171) (lf 90169885884436) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000343173) (lf 3326251) (lf 12349489202) (lf 10000343173)) (node (lf 101716705222821) (lf 8264961079325340647440) (lf 1153051259596275772) (lf 101716705222821)) (node (lf 106115691389105) (lf 1008919572671741998) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826975) (lf 140753462091886) (lf 1826975) (lf 1826975))) (node (node (lf 13624500363) (lf 3178857) (lf 8560081973902582349860) (lf 13624500363)) (node (lf 1062952877965025450) (lf 105563317338136) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 119311039013061) (lf 954865383637680186) (lf 119311039013061) (lf 119311039013061)) (node (lf 66528037642341) (lf 1153055654153191432) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1677893651) (lf 1144003926154002462) (lf 7010564482205951082538) (lf 1677893651)) (node (lf 4093943829) (lf 7822284265248361283614) (lf 4093943829) (lf 4093943829)) (node (lf 1712209) (lf 139651667968076) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 1062952873400696844) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302559) (lf 112163273244748) (lf 8781713125362212110384) (lf 1302559)) (node (lf 102816351084699) (lf 9371954888128416448552) (lf 102816351084699) (lf 102816351084699)) (node (lf 103367511432038938879508502) (lf 14966718512) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445881521099733975230) (lf 828755799856988180) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 114361826410556) (lf 10134610055)) (node (lf 1400875) (lf 900799097828081680) (lf 1153035866970128452) (lf 1400875)) (node (lf 1613893) (lf 139646433427502) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 97865662087176) (lf 1925349) (lf 1925349))) (node (node (lf 25840603750411) (lf 3375481) (lf 8707709969688055742500) (lf 25840603750411)) (node (lf 61027123585067) (lf 9371900836136794882072) (lf 61027123585067) (lf 61027123585067)) (node (lf 5302231115) (lf 900825486644019264) (lf 5302231115) (lf 5302231115)) (node (lf 128108407095464) (lf 12751192076) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10268893331) (lf 102265520603182) (lf 9002866885365735079978) (lf 10268893331)) (node (lf 101717107957927) (lf 927828392173748254) (lf 101717107957927) (lf 101717107957927)) (node (lf 62127843418129) (lf 139652204838996) (lf 62127843418129) (lf 62127843418129)) (node (lf 66528306159701) (lf 140753326931980) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1351843) (lf 15033720928) (lf 1153024870645727282) (lf 1351843)) (node (lf 12953559213) (lf 900814490990870572) (lf 12953559213) (lf 12953559213)) (node (lf 6510288981) (lf 1071972720797663268) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 1153025968144105492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869320014209030) (lf 3391821) (lf 127557308317776) (lf 79791760605869320014209030)) (node (lf 26941055131661) (lf 9664659472) (lf 1153055660595642472) (lf 26941055131661)) (node (lf 8412634141899923931268) (lf 109963377180726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 1153011673687425032) (lf 7852597349) (lf 7852597349))) (node (node (lf 927828394254614662) (lf 3539327) (lf 1153055656032239652) (lf 927828394254614662)) (node (lf 62125695688721) (lf 774706004842872862) (lf 62125695688721) (lf 62125695688721)) (node (lf 59928551661581) (lf 1008911877701107776) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749317144620) (lf 1071946878649925644) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1261056275853246472) (lf 954870335600754742) (lf 1153019372953288752) (lf 1261056275853246472)) (node (lf 9076653868811560468630) (lf 837761893560336424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 941365585509941392) (lf 140752454746120) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577880247) (lf 6936741461720796839950) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811120685952419553314) (lf 7379382255796850196496) (lf 1044939579503476798) (lf 88859811120685952419553314)) (node (lf 34638576082975) (lf 1144008871808729132) (lf 34638576082975) (lf 34638576082975)) (node (lf 1008925627771322520) (lf 116010826219570) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3293455) (lf 134151425392676) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 90117) (lf 3358995) (lf 103365233573926) (lf 90117)) (node (lf 127005875298439) (lf 684626316250775568) (lf 140750643200068) (lf 127005875298439)) (node (lf 69823216672799) (lf 864791188308672558) (lf 69823216672799) (lf 69823216672799)) (node (lf 778267) (lf 1098994319501459506) (lf 778267) (lf 778267))) (node (node (lf 92919001325703) (lf 3440975) (lf 129757942218856) (lf 92919001325703)) (node (lf 33538124898317) (lf 86871619387416) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302181895) (lf 9371900852629469298742) (lf 5302181895) (lf 5302181895)) (node (lf 7315693605) (lf 1153014972222357512) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175854089) (lf 900827137522073616) (lf 8560081975002093977638) (lf 26939175854089)) (node (lf 62126769446957) (lf 864777994169073694) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939109294114897932) (lf 12885884992) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307833233612) (lf 792726996127137804) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 119307280490633) (lf 1008913531397734458) (lf 1062950678941237296) (lf 119307280490633)) (node (lf 864792845495894168) (lf 11274666024) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 942163) (lf 122606552645644) (lf 942163) (lf 942163)) (node (lf 13872496543863466164312) (lf 140749837549582) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597587) (lf 3309861) (lf 97868346441776) (lf 1597587)) (node (lf 57727649128457) (lf 94567664025616) (lf 9002866895261339729980) (lf 57727649128457)) (node (lf 1144019321196298398) (lf 1008911876090232878) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1126021966727823514) (lf 1044957721713770556) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 7379454317793297612932) (lf 3318163) (lf 6936741473815424745508) (lf 7379454317793297612932)) (node (lf 130304007577771) (lf 819738702581776408) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874249) (lf 9371810782835944980538) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 7010609499510527197192) (lf 16040927463) (lf 16040927463))) (node (node (lf 936845489248256136) (lf 819744752982736926) (lf 1153029267886997542) (lf 936845489248256136)) (node (lf 837769598262853778) (lf 7379535385880762466334) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858300615) (lf 13422755912) (lf 114912858300615) (lf 114912858300615)) (node (lf 139654017663206) (lf 101167015542796) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10671579283) (lf 918844288233209928) (lf 8560172052492199690288) (lf 10671579283)) (node (lf 94905178124558541550665754) (lf 109962437656616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 972894631594852500) (lf 17181696012) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 14093884496544365527102) (lf 103364025614356) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 17181327410) (lf 13221798021)) (node (lf 128104447385737) (lf 7822257235954015617040) (lf 8560226103384309628990) (lf 128104447385737)) (node (lf 141300197728433) (lf 116555749425198) (lf 141300197728433) (lf 141300197728433)) (node (lf 1585320401457348688) (lf 882780298318807048) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9887652990688889487364) (lf 3244397) (lf 6936777502612443775012) (lf 9887652990688889487364)) (node (lf 26941189349391) (lf 900803496411463704) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668971721) (lf 102262635364410) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500509225) (lf 792714901499052044) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14295408787) (lf 900827139132686376) (lf 1044936280029069354) (lf 14295408787)) (node (lf 1387172460931465236) (lf 9371810767442782191646) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 53331750412361) (lf 9371954909019137376334) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510992432) (lf 1062957271447273484) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 86441664369572064459407374) (lf 13826023502) (lf 846777896961278002) (lf 86441664369572064459407374)) (node (lf 9224227824150619963546) (lf 1144006672785539112) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777815) (lf 12751364158) (lf 1777815) (lf 1777815)) (node (lf 17249059040) (lf 1153018271562596372) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 114361960628286) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 918813496337596432) (lf 1153052359644790852) (lf 90068884478223274941366282)) (node (lf 97926681115943859833552900) (lf 7822257256844736544822) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 114358336749576) (lf 1990887) (lf 1990887))) (node (node (lf 113809185431691) (lf 3506553) (lf 8707745998485074772004) (lf 113809185431691)) (node (lf 91276186993368266130636814) (lf 10201530392) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772278987) (lf 918839885153534016) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 15972810764) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282159251) (lf 10939662382) (lf 9003056036550084984874) (lf 12282159251)) (node (lf 135802505339063) (lf 9371900839435329765406) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912858317001) (lf 983152) (lf 114912858317001) (lf 114912858317001)) (node (lf 134706416615636) (lf 96766553096206) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3020234789) (lf 1335408) (lf 1153035865762168882) (lf 3020234789)) (node (lf 35738356244511) (lf 918828890037256236) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120967257) (lf 140752454991910) (lf 8120967257) (lf 8120967257)) (node (lf 3211529) (lf 1153051256911921172) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 96768432144426) (lf 1138821)) (node (lf 8486322021408760414342) (lf 6715326490739862650896) (lf 1062977067757174888) (lf 8486322021408760414342)) (node (lf 140200686117051) (lf 954863182198259758) (lf 140200686117051) (lf 140200686117051)) (node (lf 614427) (lf 104465953349694) (lf 614427) (lf 614427))) (node (node (lf 92918464454789) (lf 3375445) (lf 130857722298476) (lf 92918464454789)) (node (lf 26941055082509) (lf 9371702677753190219800) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512007) (lf 9371954895824997842998) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 7231916385199915925512) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361882121) (lf 10939924496) (lf 6936777503711955402790) (lf 44531361882121)) (node (lf 62125695639569) (lf 10603577374) (lf 62125695639569) (lf 62125695639569)) (node (lf 130306155323589) (lf 918844282663174216) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 1044928579017981964) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 972861642219094152) (lf 1144016570873266234) (lf 7010609521500759752752) (lf 972861642219094152)) (node (lf 864792845495894168) (lf 9371765736944066543656) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990867) (lf 122607358050316) (lf 1990867) (lf 1990867)) (node (lf 1693419988264484952) (lf 8781505941087655018510) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 107763951239216) (lf 1409359877)) (node (lf 92919941079177) (lf 900799095143514128) (lf 8781532987974186729532) (lf 92919941079177)) (node (lf 175926223028284) (lf 1144019866924613678) (lf 175926223028284) (lf 175926223028284)) (node (lf 794719) (lf 140751649931332) (lf 794719) (lf 794719))) (node (node (lf 1006739467) (lf 3473761) (lf 8781415881189735350308) (lf 1006739467)) (node (lf 103915728511141) (lf 7822257240352062128152) (lf 103915728511141) (lf 103915728511141)) (node (lf 99135754527527676485877768) (lf 900822188109135930) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 1153024867827154952) (lf 16040911047) (lf 16040911047))) (node (node (lf 82814444134824463330082835) (lf 1008913529518686238) (lf 828759099868315690) (lf 82814444134824463330082835)) (node (lf 8929061901273685835922) (lf 837756399626174494) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405666967695) (lf 113263388508236) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712696983758) (lf 129754720993292) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12550627467) (lf 13423108168) (lf 8560226095687728234544) (lf 12550627467)) (node (lf 138001528627387) (lf 113260972589096) (lf 138001528627387) (lf 138001528627387)) (node (lf 729159) (lf 1062965520469164052) (lf 729159) (lf 729159)) (node (lf 141304358985967) (lf 17181081620) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 13960151120) (lf 2617319431)) (node (lf 128105521160329) (lf 864770300809052176) (lf 1153049060707205182) (lf 128105521160329)) (node (lf 1153027620096901296) (lf 123153356161070) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 123709958062288) (lf 6936615357632695353352) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9887797121270128132100) (lf 3408241) (lf 1044936279626416164) (lf 9887797121270128132100)) (node (lf 61026184060967) (lf 918817894384107544) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443769540) (lf 1144016568390189114) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 11006148620) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14295408773) (lf 13087604776) (lf 7231970447087142141994) (lf 14295408773)) (node (lf 34638307680295) (lf 900806794409476126) (lf 34638307680295) (lf 34638307680295)) (node (lf 53331750412305) (lf 139651802185806) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679219) (lf 1071971067906097164) (lf 7852679219) (lf 7852679219))) (node (node (lf 999903581552459918) (lf 14228414548) (lf 1098979476094484530) (lf 999903581552459918)) (node (lf 4362575931) (lf 7527091331768779194412) (lf 4362575931) (lf 4362575931)) (node (lf 2023647) (lf 2097235) (lf 2023647) (lf 2023647)) (node (lf 141304291655872) (lf 1153019371074240532) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 22541666230281) (lf 3293509) (lf 134153170223166) (lf 22541666230281)) (node (lf 1053944578930204834) (lf 954842293356625936) (lf 1153049061915164752) (lf 1053944578930204834)) (node (lf 125908377215173) (lf 102266795671606) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 134149546344456) (lf 1925315) (lf 1925315))) (node (node (lf 113810124955787) (lf 3416479) (lf 8707908128071660404772) (lf 113810124955787)) (node (lf 35737416622125) (lf 6715371534432717832222) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551710789) (lf 113262583201856) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 792723697592205324) (lf 16040943819) (lf 16040943819))) (node (node (lf 6715326495144419672198) (lf 1335342) (lf 1153055656434892842) (lf 6715326495144419672198)) (node (lf 135802505322675) (lf 1144001175227334686) (lf 135802505322675) (lf 135802505322675)) (node (lf 114912858284177) (lf 116007603634184) (lf 114912858284177) (lf 114912858284177)) (node (lf 8121147507) (lf 114358739402766) (lf 8121147507) (lf 8121147507))) (node (node (lf 774711505958748292) (lf 1597560) (lf 1153052358436831282) (lf 774711505958748292)) (node (lf 69823350956087) (lf 113261241024556) (lf 69823350956087) (lf 69823350956087)) (node (lf 8120901657) (lf 140752455024682) (lf 8120901657) (lf 8120901657)) (node (lf 3178765) (lf 96768029491236) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 104465013653546) (lf 1138823)) (node (lf 22542605918217) (lf 711647913478176784) (lf 1071986466035187820) (lf 22542605918217)) (node (lf 105015911309471) (lf 12214255662) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056415) (lf 129756533555308) (lf 2056415) (lf 2056415))) (node (node (lf 110512261111941) (lf 3539285) (lf 17181868148) (lf 110512261111941)) (node (lf 59926672416781) (lf 864774695634190360) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486430125394151096454) (lf 12214796342) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 1153018270757289992) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389090457605750792) (lf 900827138058944536) (lf 1044936279760633894) (lf 10035389090457605750792)) (node (lf 106114751766673) (lf 7527091324072197799966) (lf 106114751766673) (lf 106114751766673)) (node (lf 129756131049668) (lf 8265096218100487585864) (lf 129756131049668) (lf 129756131049668)) (node (lf 62129856929839) (lf 101166881308684) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 972878684850651272) (lf 954868685058244672) (lf 8707709976285125509168) (lf 972878684850651272)) (node (lf 34638710399019) (lf 102265856147496) (lf 34638710399019) (lf 34638710399019)) (node (lf 102762974726248130400632900) (lf 116011093688332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114816755) (lf 8707800029585975410702) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 130853695766576) (lf 2483134469)) (node (lf 101716168335497) (lf 9664053264) (lf 1153049060572987452) (lf 101716168335497)) (node (lf 106115691421881) (lf 13422362670) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843423) (lf 1099008065611399276) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 3162467) (lf 6936768495413189017636) (lf 11476787339)) (node (lf 846773498580123812) (lf 7379562404179991855128) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 110514274869385) (lf 113262180548666) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 1153035862943596552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 10940039198) (lf 9002803834970951778346) (lf 12013723795)) (node (lf 3422855189) (lf 7379562407478526738462) (lf 3422855189) (lf 3422855189)) (node (lf 8781650092566125297862) (lf 112158240014412) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856913489) (lf 882808885621522444) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1540250) (lf 954875284275494988) (lf 1153035865627951152) (lf 1540250)) (node (lf 138001394393259) (lf 9371900844932887904296) (lf 138001394393259) (lf 138001394393259)) (node (lf 974919) (lf 14161362986) (lf 974919) (lf 974919)) (node (lf 141304358887615) (lf 8560027921910960783380) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 2097336) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 7527172381168909221904) (lf 1153052359242137662) (lf 8560118005452542083208)) (node (lf 1614019) (lf 917550) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 91268592222216) (lf 876647) (lf 876647))) (node (node (lf 25840603766799) (lf 3506545) (lf 140749837729828) (lf 25840603766799)) (node (lf 25841409253391) (lf 8265096191712208519192) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769480) (lf 7822320312737077985344) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1049465172316979368) (lf 11945787404) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3691192343) (lf 13087637548) (lf 8781496949281563050026) (lf 3691192343)) (node (lf 11437512780695877238806) (lf 918821192918990878) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 44535388905489) (lf 14227996756) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 140753058463756) (lf 16577880243) (lf 16577880243))) (node (node (lf 319523) (lf 123158389456992) (lf 8560136024794692288562) (lf 319523)) (node (lf 106115557187757) (lf 837764096744439852) (lf 106115557187757) (lf 106115557187757)) (node (lf 2023575) (lf 950362886474530852) (lf 2023575) (lf 2023575)) (node (lf 3227907) (lf 140749837598740) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79790579942186610048679940) (lf 3408201) (lf 129755526299716) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 79172891181072) (lf 9003074085033454960744) (lf 1417261)) (node (lf 125907840311429) (lf 105565330604086) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 6936714436824497684488) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 927820697673220230) (lf 3441023) (lf 9003074047650059616292) (lf 927820697673220230)) (node (lf 62125695688745) (lf 92369580261406) (lf 62125695688745) (lf 62125695688745)) (node (lf 59928820162573) (lf 116561118134336) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 936838887815544844) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1261056275853262868) (lf 837769597188259894) (lf 7231925414389403238448) (lf 1261056275853262868)) (node (lf 9076653869361651925142) (lf 774711502937882664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085556881) (lf 1004406080123928584) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986896951) (lf 134149948997646) (lf 7986896951) (lf 7986896951))) (node (node (lf 1026915284114751620) (lf 5829855753602429288464) (lf 1071960077756121148) (lf 1026915284114751620)) (node (lf 34638576148527) (lf 123156845821996) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272265) (lf 1004406082808283184) (lf 15101272265) (lf 15101272265)) (node (lf 3326221) (lf 104464611000356) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 129753781469226) (lf 1204363)) (node (lf 57727112241161) (lf 92368640737296) (lf 140753864425588) (lf 57727112241161)) (node (lf 864796144299327646) (lf 102262634922030) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1728667) (lf 17181696184) (lf 1728667) (lf 1728667))) (node (node (lf 110512261243017) (lf 3490135) (lf 8560036937906308562980) (lf 110512261243017)) (node (lf 59927477723149) (lf 1143997876691910680) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729259986953) (lf 8265006138411358617658) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 1044936277747367944) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114910844559503) (lf 107212585238552) (lf 7231970444888118886438) (lf 114910844559503)) (node (lf 105564995911824) (lf 819742001653530654) (lf 105564995911824) (lf 105564995911824)) (node (lf 100948774286038799349235726) (lf 123158724870216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438094895) (lf 1062946276330831884) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1302683) (lf 12885426211) (lf 8781505959779352690736) (lf 1302683)) (node (lf 67624059232299) (lf 105564391079976) (lf 67624059232299) (lf 67624059232299)) (node (lf 119311307415701) (lf 116011630624780) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144052310303654074) (lf 93468420816916) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 11074084997) (lf 3391789) (lf 103366038880306) (lf 11074084997)) (node (lf 97318121808009) (lf 819734304535265296) (lf 1153055657642852412) (lf 97318121808009)) (node (lf 141300197744825) (lf 113257214492718) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 140753864646772) (lf 1843297) (lf 1843297))) (node (node (lf 909820593553129611) (lf 3211625) (lf 8707655926492527198244) (lf 909820593553129611)) (node (lf 1062952877763674276) (lf 7527172385566955733016) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035269) (lf 116560715481146) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129454227529) (lf 9529573388) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46730922074131) (lf 1144021518340046878) (lf 8707664936990316838954) (lf 46730922074131)) (node (lf 7852236837) (lf 8265006123018195828766) (lf 7852236837) (lf 7852236837)) (node (lf 44535523156041) (lf 954876378217087054) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695729) (lf 1071960072789655564) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551960965571011592206) (lf 13691543628) (lf 9003074054247129382960) (lf 10551960965571011592206)) (node (lf 138001260109995) (lf 92367030714408) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777875) (lf 1507411) (lf 1777875) (lf 1777875)) (node (lf 9445881521099197104318) (lf 1153014973027663892) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 127555966140476) (lf 11208351879)) (node (lf 32438747504683) (lf 900799098364952592) (lf 8781695121958818873412) (lf 32438747504683)) (node (lf 46734412161093) (lf 17046683694) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 12349145096) (lf 1990885) (lf 1990885))) (node (node (lf 43433863667727) (lf 3408249) (lf 8781496945983028166692) (lf 43433863667727)) (node (lf 61026049810447) (lf 1008889886931681304) (lf 61026049810447) (lf 61026049810447)) (node (lf 5302214667) (lf 109964048269376) (lf 5302214667) (lf 5302214667)) (node (lf 7449976939) (lf 13153894412) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671562903) (lf 107214866432046) (lf 1153025969620500522) (lf 10671562903)) (node (lf 101717107957911) (lf 927828392710619166) (lf 101717107957911) (lf 101717107957911)) (node (lf 62128917192777) (lf 15033303136) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121131093) (lf 140753461166092) (lf 8121131093) (lf 8121131093))) (node (node (lf 1368227) (lf 15033172035) (lf 8560145031993947045938) (lf 1368227)) (node (lf 105565801365676) (lf 900814491527741484) (lf 105565801365676) (lf 105565801365676)) (node (lf 5973385289) (lf 1098994318561935396) (lf 5973385289) (lf 5973385289)) (node (lf 3482023) (lf 9003056024455457079316) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79791760605869320014209028) (lf 3457357) (lf 129756331606096) (lf 79791760605869320014209028)) (node (lf 59926672416811) (lf 139647641436176) (lf 9003083094431732973676) (lf 59926672416811)) (node (lf 8412670170696942895236) (lf 112162400469046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 6494001586253917896712) (lf 7047258181) (lf 7047258181))) (node (node (lf 1187857) (lf 878288798419763216) (lf 6567806593440074252326) (lf 1187857)) (node (lf 35737416605737) (lf 94568603549726) (lf 35737416605737) (lf 35737416605737)) (node (lf 100344827939109294114947140) (lf 123158187999296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 1098968476816801804) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84122774184073) (lf 100066497790006) (lf 846777896827060272) (lf 84122774184073)) (node (lf 106115288719529) (lf 900812289283047464) (lf 106115288719529) (lf 106115288719529)) (node (lf 1008921229322190992) (lf 116008409006092) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114783975) (lf 6936768483318561112078) (lf 17114783975) (lf 17114783975))) (node (node (lf 88859811084653856798556166) (lf 7526956208386795044880) (lf 1062953978012991550) (lf 88859811084653856798556166)) (node (lf 69823216705583) (lf 11543707692) (lf 69823216705583) (lf 69823216705583)) (node (lf 778333) (lf 950367285460631602) (lf 778333) (lf 778333)) (node (lf 3375377) (lf 17181212708) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 90119) (lf 3391763) (lf 114360350015526) (lf 90119)) (node (lf 819747502366670982) (lf 83572547584016) (lf 1044949475108126800) (lf 819747502366670982)) (node (lf 69823216607263) (lf 900819985864507438) (lf 69823216607263) (lf 69823216607263)) (node (lf 680011) (lf 140751649783858) (lf 680011) (lf 680011))) (node (node (lf 110511187370119) (lf 3457359) (lf 130857453863016) (lf 110511187370119)) (node (lf 59927477723179) (lf 9371657641756916432920) (lf 59927477723179) (lf 59927477723179)) (node (lf 98531217785703672605851654) (lf 1008906379606097974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 6567833598545164107784) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361898505) (lf 1008913528579162128) (lf 9002803832771928522790) (lf 44531361898505)) (node (lf 62125695672337) (lf 918821190502826014) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724082885) (lf 139650862661696) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307833233580) (lf 101166478606348) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 119309428007061) (lf 107214866874426) (lf 1071957878195994672) (lf 119309428007061)) (node (lf 105565532897448) (lf 1144006672784932904) (lf 105565532897448) (lf 105565532897448)) (node (lf 679955) (lf 116009617113100) (lf 679955) (lf 679955)) (node (lf 1693419988264583272) (lf 7231970431693979353102) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 12349472816) (lf 7158066364012550996100)) (node (lf 10920940892388331913224) (lf 819734300642885648) (lf 1153025970828460092) (lf 10920940892388331913224)) (node (lf 1581121) (lf 105560632983598) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 140752455188542) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379454317793767399558) (lf 3375457) (lf 7674611236765148987428) (lf 7379454317793767399558)) (node (lf 103915460059301) (lf 819738703118647320) (lf 103915460059301) (lf 103915460059301)) (node (lf 99135754527527676485877828) (lf 7822320309438543102010) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 7231970428395444469768) (lf 16577798375) (lf 16577798375))) (node (node (lf 114361021636750) (lf 878301993499017246) (lf 1153049059096592422) (lf 114361021636750)) (node (lf 1089973376620322978) (lf 7527109338470707314718) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858300559) (lf 139651399532616) (lf 114912858300559) (lf 114912858300559)) (node (lf 131407344877774) (lf 140749434142732) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10671579275) (lf 927851487487967304) (lf 8707746005082144538672) (lf 10671579275)) (node (lf 94905178124558541550600218) (lf 9371846801737359360040) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1098997070630109332) (lf 140751649488910) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 14093884494345342271550) (lf 104463537258516) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 882795696851320965) (lf 3506485) (lf 12617973820) (lf 882795696851320965)) (node (lf 101716705222793) (lf 837748703581650960) (lf 8707908142365311565886) (lf 101716705222793)) (node (lf 141300197695665) (lf 14227767342) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457315920) (lf 140746615259144) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9887797105876965343236) (lf 3309933) (lf 9002812838871671652388) (lf 9887797105876965343236)) (node (lf 61026184060971) (lf 109961363914776) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311039013001) (lf 12483166266) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205487820840) (lf 101165002031116) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10268876933) (lf 107213658914856) (lf 1062950678538584106) (lf 10268876933)) (node (lf 1387172460260261908) (lf 7527172388865490616350) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 62127843434569) (lf 113257751642190) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510795824) (lf 140750642249740) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 105014032031887) (lf 1008922877850550356) (lf 855785096216035378) (lf 105014032031887)) (node (lf 9224218816401005428890) (lf 139649252048936) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728711) (lf 14161576004) (lf 1728711) (lf 1728711)) (node (lf 17249059008) (lf 828760197903564820) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 1122313) (lf 3178821) (lf 127556100358206) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 112159850332176) (lf 1153055658179723332) (lf 90068884532266470469812234)) (node (lf 117111747322053) (lf 8264979114614571089974) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 127552476479496) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365063) (lf 3539321) (lf 8707800041680603316260) (lf 87420906365063)) (node (lf 91277957943850287122169870) (lf 1143997876692516888) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893197963) (lf 112163071557696) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 16375513100) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546503) (lf 13087146030) (lf 1153049059365027882) (lf 10671546503)) (node (lf 101717107859607) (lf 123155906297886) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085573325) (lf 139646433427568) (lf 123709085573325) (lf 123709085573325)) (node (lf 134706416615636) (lf 12349194254) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88255274378863047984037892) (lf 1597552) (lf 1153049059901898802) (lf 88255274378863047984037892)) (node (lf 69823350956091) (lf 112161729380396) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288921) (lf 1004399485335765034) (lf 6510288921) (lf 6510288921)) (node (lf 3227913) (lf 1153052356423565332) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 97867943788586) (lf 1204357)) (node (lf 1035927981061849222) (lf 6862900443329807499280) (lf 1071984267011932264) (lf 1035927981061849222)) (node (lf 106115691372703) (lf 1008906378532012078) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007643) (lf 116011228921918) (lf 1007643) (lf 1007643))) (node (node (lf 110510650499205) (lf 3391829) (lf 134156257230956) (lf 110510650499205)) (node (lf 59926672416805) (lf 7527046284777389129752) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503843527) (lf 100063612108854) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 7674638242969750470664) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398541) (lf 13087408144) (lf 7010564480006927826982) (lf 44533509398541)) (node (lf 62126769446929) (lf 1144001175226794014) (lf 62126769446929) (lf 62126769446929)) (node (lf 1062963875027697860) (lf 112163608428616) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307430383788) (lf 1062942977795899404) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 972878684850667668) (lf 900825489529700416) (lf 7231970450385677025328) (lf 972878684850667668)) (node (lf 105565532782744) (lf 7379535391378320605224) (lf 105565532782744) (lf 105565532782744)) (node (lf 1728659) (lf 116010422517772) (lf 1728659) (lf 1728659)) (node (lf 1693419988130267224) (lf 9002866869972572291086) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 114361021104176) (lf 2483101701)) (node (lf 101716705222823) (lf 954842291477266448) (lf 1153029269363392572) (lf 101716705222823)) (node (lf 1441187619047702576) (lf 927851479636181038) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 778319) (lf 140752455237700) (lf 778319) (lf 778319))) (node (node (lf 2885787659) (lf 3490145) (lf 9002776810074652622884) (lf 2885787659)) (node (lf 130304007577765) (lf 8264979098121896673304) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754527527676485861384) (lf 109963645616186) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 1153025967338799112) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 107212987826206) (lf 6936768498711723900970) (lf 10134659219)) (node (lf 4094058533) (lf 837756400163045406) (lf 4094058533) (lf 4094058533)) (node (lf 131405532717255) (lf 116561923440716) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 134152767569932) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12684845205) (lf 13423370312) (lf 8707800048277673082928) (lf 12684845205)) (node (lf 103916399648939) (lf 8265096200508301541416) (lf 103916399648939) (lf 103916399648939)) (node (lf 974937) (lf 1098959680724262932) (lf 974937) (lf 974937)) (node (lf 141304358985919) (lf 6567779561946705330196) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 15570763880) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 864770301345923088) (lf 8781713133058793504830) (lf 6789194545579406164104)) (node (lf 1597507) (lf 15033172014) (lf 1597507) (lf 1597507)) (node (lf 140752589668568) (lf 6493920521460625080328) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 9887797121270329483268) (lf 3441009) (lf 1062950678135930916) (lf 9887797121270329483268)) (node (lf 34637904994319) (lf 112160387203096) (lf 34637904994319) (lf 34637904994319)) (node (lf 7969930299079227113608) (lf 139650460008506) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108474212521) (lf 11140382732) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 954846693886673028) (lf 11543085091) (lf 7674692304856976687146) (lf 954846693886673028)) (node (lf 11437260579116744491030) (lf 109961766567966) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 62127843434513) (lf 1008922872280514644) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 140751447654412) (lf 16577896691) (lf 16577896691))) (node (node (lf 999903581552427150) (lf 14228676692) (lf 140749837844530) (lf 999903581552427150)) (node (lf 35738222026797) (lf 100067101294636) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826967) (lf 2097363) (lf 1826967) (lf 1826967)) (node (lf 17248813248) (lf 846777894948012052) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 40133852274697) (lf 3342661) (lf 17181425726) (lf 40133852274697)) (node (lf 1053936882281627786) (lf 116557896908816) (lf 1153051260938453072) (lf 1053936882281627786)) (node (lf 117111478853765) (lf 9371783759039157452854) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 17180983304) (lf 1925283) (lf 1925283))) (node (node (lf 113810124955783) (lf 3359103) (lf 9003056033251550101540) (lf 113810124955783)) (node (lf 26941189365777) (lf 6862945487022662680606) (lf 26941189365777) (lf 26941189365777)) (node (lf 42336231399437) (lf 9371873836529263165504) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 101166075904012) (lf 16040943787) (lf 16040943787))) (node (node (lf 1253401) (lf 1597486) (lf 828760199782613040) (lf 1253401)) (node (lf 105015642742935) (lf 10604183582) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085573265) (lf 122604673400840) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523817079) (lf 127552879132686) (lf 8523817079) (lf 8523817079))) (node (node (lf 1026915284316102818) (lf 139651063988344) (lf 1153055656971763762) (lf 1026915284316102818)) (node (lf 35738356146207) (lf 8265096202707324796972) (lf 35738356146207) (lf 35738356146207)) (node (lf 15101272277) (lf 116010826203184) (lf 15101272277) (lf 15101272277)) (node (lf 3195149) (lf 97867541135396) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 107763548586026) (lf 1204359)) (node (lf 57727112241189) (lf 86871082516496) (lf 1099008063799459948) (lf 57727112241189)) (node (lf 140200551866551) (lf 1144014369366392878) (lf 140200551866551) (lf 140200551866551)) (node (lf 1826971) (lf 129757338861676) (lf 1826971) (lf 1826971))) (node (node (lf 92919001391241) (lf 3359063) (lf 6494001601647080685604) (lf 92919001391241)) (node (lf 33538124849165) (lf 900803493190025240) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 1144014369366933558) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 6936777487219280986120) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389090457605734408) (lf 918841536568459288) (lf 1062950678270148646) (lf 10035389090457605734408)) (node (lf 106114751733905) (lf 7822239229252087496734) (lf 106114751733905) (lf 106114751733905)) (node (lf 1695823) (lf 954873079682203720) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 846773490995822604) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269787) (lf 105564055928896) (lf 1153024870511509552) (lf 1269787)) (node (lf 33539064487979) (lf 9371783751342576058408) (lf 33539064487979) (lf 33539064487979)) (node (lf 102762089264516544363790356) (lf 122608163454988) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114816747) (lf 8781587005880947834894) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 134152230699056) (lf 4630618117)) (node (lf 128105521160359) (lf 1143993478645399568) (lf 8781713131959281877052) (lf 128105521160359)) (node (lf 106115691421873) (lf 13690830894) (lf 106115691421873) (lf 106115691421873)) (node (lf 1827023) (lf 140753327775852) (lf 1827023) (lf 1827023))) (node (node (lf 13624270987) (lf 3195235) (lf 7010555471708161441828) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 7600923333064909127704) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 8265096210403906191418) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1153049057083326472) (lf 1908841) (lf 1908841))) (node (node (lf 12013756563) (lf 10603749406) (lf 1153018273038991402) (lf 12013756563)) (node (lf 7852154917) (lf 7527136360068471586846) (lf 7852154917) (lf 7852154917)) (node (lf 8191291231262545068174) (lf 13691125836) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913457) (lf 936852081955274764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12617728148) (lf 1008918479804039244) (lf 9003056039848619868208) (lf 12617728148)) (node (lf 105015911211163) (lf 1008898683024703528) (lf 105015911211163) (lf 105015911211163)) (node (lf 581655) (lf 14966669354) (lf 581655) (lf 581655)) (node (lf 140204578824383) (lf 9002749779680795328532) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 104466221613116) (lf 11208302727)) (node (lf 8560118009301034123400) (lf 7600959357463881646096) (lf 1153055657777070142) (lf 8560118009301034123400)) (node (lf 1630403) (lf 139646433361966) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 93467615510536) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43432789811215) (lf 3539313) (lf 7674692301558441803812) (lf 43432789811215)) (node (lf 61026049810471) (lf 954846691940007960) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443753096) (lf 8265042170506912530496) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1049465172316979368) (lf 1507340) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2080563207) (lf 100066497314862) (lf 1153024870108856362) (lf 2080563207)) (node (lf 11437512784544503480342) (lf 112160789856286) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 62128917192781) (lf 1144030862041284692) (lf 62128917192781) (lf 62128917192781)) (node (lf 16846315699) (lf 1071986461069115404) (lf 16846315699) (lf 16846315699))) (node (node (lf 352291) (lf 123158389522528) (lf 8707709977384637136946) (lf 352291)) (node (lf 12953559227) (lf 102266124582956) (lf 12953559227) (lf 12953559227)) (node (lf 9076798002143725928598) (lf 1044951123033391140) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3252619) (lf 8560136008302017871892) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605864921497911300) (lf 3424585) (lf 134153572876356) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 9664593936) (lf 1153051262549065832) (lf 26941055131685)) (node (lf 8412670172896167502018) (lf 9371810780636921724982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 7231862342004387381256) (lf 1876069) (lf 1876069))) (node (node (lf 927828394321764490) (lf 3473791) (lf 1153051257985663012) (lf 927828394321764490)) (node (lf 35737416622097) (lf 9371702681051725103134) (lf 35737416622097) (lf 35737416622097)) (node (lf 59929625468997) (lf 9371900858127027437632) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 1044925280483049484) (lf 1941613) (lf 1941613))) (node (node (lf 10330573011789929414664) (lf 878304194132918326) (lf 8560090987698906873904) (lf 10330573011789929414664)) (node (lf 9076626847213796245654) (lf 94569274638376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085524113) (lf 1062965519663857672) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800631) (lf 17181032462) (lf 8523800631) (lf 8523800631))) (node (node (lf 30239724216359) (lf 684626311284719632) (lf 1098981675520393276) (lf 30239724216359)) (node (lf 34638576148511) (lf 94566053969964) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272217) (lf 140751649767472) (lf 15101272217) (lf 15101272217)) (node (lf 3162383) (lf 114360215797796) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 130853293113386) (lf 1335435)) (node (lf 26940786647049) (lf 9371702673355143708688) (lf 7231979464182001549372) (lf 26940786647049)) (node (lf 1144019871287689398) (lf 12482723886) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2056395) (lf 950367286131720252) (lf 2056395) (lf 2056395))) (node (node (lf 6198790635083801870468) (lf 3359067) (lf 1153012775078117412) (lf 6198790635083801870468)) (node (lf 90673421238059478307602444) (lf 6863008534118911098904) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 864793390553235514) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1062950676256882696) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844559497) (lf 10939990040) (lf 1153024869840420902) (lf 114910844559497)) (node (lf 864788446778294416) (lf 100066161770526) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 100949364644900102929465358) (lf 109959216758856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773485263) (lf 1071953475719790604) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1269907) (lf 12886237248) (lf 9002866888664269963312) (lf 1269907)) (node (lf 34638576115755) (lf 7527172394363048755240) (lf 34638576115755) (lf 34638576115755)) (node (lf 134704738771093) (lf 127557509644300) (lf 134704738771093) (lf 134704738771093)) (node (lf 2089087) (lf 96766955749396) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 104465550524466) (lf 13221568645)) (node (lf 128104984289445) (lf 819734305072136208) (lf 8560172060188781084734) (lf 128104984289445)) (node (lf 141300197744817) (lf 113257751363630) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600517712) (lf 140753864745076) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42332338626571) (lf 3309929) (lf 9002803831672416895012) (lf 42332338626571)) (node (lf 1062952877965025444) (lf 7600959361861928157208) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 114912455598217) (lf 9371900854828492554298) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 846754799297871884) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1677893637) (lf 92369915854888) (lf 1153019372550635562) (lf 1677893637)) (node (lf 7852236821) (lf 864777997390446622) (lf 7852236821) (lf 7852236821)) (node (lf 53331750412365) (lf 116562057658446) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722499121) (lf 140750105313292) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10551960982613777399830) (lf 13691805772) (lf 1153051258790969392) (lf 10551960982613777399830)) (node (lf 7010609527555859234970) (lf 11275206696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827033) (lf 1728696) (lf 1827033) (lf 1827033)) (node (lf 9445881518900173848766) (lf 828759098391920660) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 129754989428796) (lf 13355835527)) (node (lf 25841543503883) (lf 109960827043856) (lf 1153049061109858372) (lf 25841543503883)) (node (lf 46734143692805) (lf 7084387493895012302902) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876163) (lf 103363220307976) (lf 1876163) (lf 1876163))) (node (node (lf 81605370651179753903570950) (lf 3424633) (lf 9002857874867945439268) (lf 81605370651179753903570950)) (node (lf 34637770711055) (lf 1008889887468552216) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893214411) (lf 7822338327135587500096) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 13959299084) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268893319) (lf 107215269134382) (lf 1153029268155433002) (lf 10268893319)) (node (lf 135802102669491) (lf 113260301500446) (lf 135802102669491) (lf 135802102669491)) (node (lf 53331750363153) (lf 15033368672) (lf 53331750363153) (lf 53331750363153)) (node (lf 134706416615636) (lf 140753863868428) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1400995) (lf 15033983072) (lf 8707718984583891894322) (lf 1400995)) (node (lf 1564735) (lf 109962706092076) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 140751649669156) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 1153049057888632852) (lf 3514795) (lf 3514795)))) (node (node (node (lf 84122371432583) (lf 3490125) (lf 130855843250256) (lf 84122371432583)) (node (lf 33538124898341) (lf 6715326495137909162008) (lf 1153052362329145452) (lf 33538124898341)) (node (lf 8412670172895966150788) (lf 113261912113206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 8560036922513145774088) (lf 7047258149) (lf 7047258149))) (node (node (lf 9346855575561) (lf 107212047761424) (lf 1153014974235623462) (lf 9346855575561)) (node (lf 26941055115281) (lf 9371720695450234617886) (lf 26941055115281) (lf 26941055115281)) (node (lf 100344237589254090412032012) (lf 105561170247744) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 140748494503948) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 101715094462613) (lf 107214598438966) (lf 855785096081817648) (lf 101715094462613)) (node (lf 106115288719513) (lf 927833887449923624) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008921229322158224) (lf 1728524) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114783927) (lf 8707655914397899292686) (lf 17114783927) (lf 17114783927))) (node (node (lf 88859811120682653817520134) (lf 7600743184681767469072) (lf 1098982775032021054) (lf 88859811120682653817520134)) (node (lf 69823216705567) (lf 1144008871808794668) (lf 69823216705567) (lf 69823216705567)) (node (lf 761931) (lf 1044951123972915250) (lf 761931) (lf 761931)) (node (lf 3440913) (lf 93469628776486) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 130853024677926) (lf 77978150488493595035746308)) (node (lf 1035927981128999074) (lf 6346391609265000529936) (lf 1062963873617641552) (lf 1035927981128999074)) (node (lf 106115691405495) (lf 918834384642424878) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007699) (lf 140752455090226) (lf 1007699) (lf 1007699))) (node (node (lf 110512261111943) (lf 3490127) (lf 134155988795496) (lf 110512261111943)) (node (lf 59926403964941) (lf 756688303369289752) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893181639) (lf 1008906380142968886) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 828759097586614280) (lf 15906709733) (lf 15906709733))) (node (node (lf 44533509398543) (lf 107212048302096) (lf 1153018272770555942) (lf 44533509398543)) (node (lf 35737416572945) (lf 86868935163934) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306155323595) (lf 7600977402648716738632) (lf 130306155323595) (lf 130306155323595)) (node (lf 1067481769849749676) (lf 846770192460890124) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 119309428007049) (lf 12483584058) (lf 1098979475960266800) (lf 119309428007049)) (node (lf 105565532897432) (lf 6863008542915004121128) (lf 105565532897432) (lf 105565532897432)) (node (lf 1745107) (lf 122606955347980) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583256) (lf 8560136005003482988558) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1089541) (lf 3162407) (lf 103365904662576) (lf 1089541)) (node (lf 97318121824421) (lf 837748699420803088) (lf 7674728343549600366652) (lf 97318121824421)) (node (lf 35738356260913) (lf 105561169854510) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321741) (lf 1062965523690389572) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454317793767399556) (lf 3408225) (lf 8560054952304818077732) (lf 7379454317793767399556)) (node (lf 130303739125925) (lf 100065759117336) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135164195684672269221896) (lf 8265042167208377647162) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 7674692286165279014920) (lf 15638257863) (lf 15638257863))) (node (node (lf 114361021636744) (lf 900827138461597726) (lf 1153051258119880742) (lf 114361021636744)) (node (lf 1089971177395601554) (lf 7822257243650597011486) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405666967751) (lf 8265069198701746569292) (lf 131405666967751) (lf 131405666967751)) (node (lf 139654017663182) (lf 104465953177612) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 12550660251) (lf 109964249923656) (lf 9002893910262034235440) (lf 12550660251)) (node (lf 105016045559987) (lf 918826690477129768) (lf 105016045559987) (lf 105016045559987)) (node (lf 1098995421161226388) (lf 116010825973780) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 115457101795695841518534718) (lf 114359142055956) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1105927) (lf 3522869) (lf 12752191550) (lf 1105927)) (node (lf 128105521225897) (lf 102264245534736) (lf 8781695118660283990078) (lf 128105521225897)) (node (lf 869299194305118384) (lf 1144030862041055278) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 141302345441489) (lf 78074452492296) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 81000834017446539126980612) (lf 3342701) (lf 1153019372147982372) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 9371846792941266337816) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107132035209) (lf 1144016568390123578) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 1062930883167813644) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14295441557) (lf 107213658980392) (lf 1098979475557613610) (lf 14295441557)) (node (lf 1387172460931350548) (lf 7600959365160463040542) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 44535523123217) (lf 13825343566) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577312605488242360368) (lf 1044949469739221004) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 999886538786652302) (lf 116561319690324) (lf 1062950679075455026) (lf 999886538786652302)) (node (lf 9224227823600260169882) (lf 1008900880973807660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023635) (lf 15839420524) (lf 2023635) (lf 2023635)) (node (lf 141304291655872) (lf 6936777493816350752788) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 13745036271623) (lf 3195205) (lf 129755123646526) (lf 13745036271623)) (node (lf 102815948431499) (lf 927820695592353808) (lf 8707908152260916215888) (lf 102815948431499)) (node (lf 125907840344261) (lf 837769593765707830) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 129751499767816) (lf 1892515) (lf 1892515))) (node (node (lf 113809185431687) (lf 3187075) (lf 8781587017975575740452) (lf 113809185431687)) (node (lf 91277957943850287122137102) (lf 139648178307096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8634004080183119200394) (lf 8265069192104676802624) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 2097164) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282224791) (lf 10939727918) (lf 9003074050948594499626) (lf 12282224791)) (node (lf 135802102669479) (lf 9371954882630858309662) (lf 135802102669479) (lf 135802102669479)) (node (lf 114912858316945) (lf 17046683760) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443539668) (lf 103363622961166) (lf 16443539668) (lf 16443539668))) (node (node (lf 95119098552453) (lf 139651063988336) (lf 1153051258925187122) (lf 95119098552453)) (node (lf 35738356211759) (lf 9371864818334892130348) (lf 35738356211759) (lf 35738356211759)) (node (lf 8120901705) (lf 1004406082405629994) (lf 8120901705) (lf 8120901705)) (node (lf 3293449) (lf 1153055654958497812) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 12349423658) (lf 1335429)) (node (lf 1384489) (lf 7084261372214724771856) (lf 1099005864776204392) (lf 1384489)) (node (lf 140200686117047) (lf 100063074762798) (lf 140200686117047) (lf 140200686117047)) (node (lf 104576584825608356753915930) (lf 116011631575108) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92919001325701) (lf 3473749) (lf 17181802604) (lf 92919001325701)) (node (lf 33538393350157) (lf 94568200896536) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893165191) (lf 12214730806) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 8560081958509419560968) (lf 16443613413) (lf 16443613413))) (node (node (lf 44533509398537) (lf 1144021517400522768) (lf 846777896155971622) (lf 44533509398537)) (node (lf 106114751766697) (lf 6863008537417445982238) (lf 106114751766697) (lf 106114751766697)) (node (lf 114362968260804) (lf 927851481917931592) (lf 114362968260804) (lf 114362968260804)) (node (lf 1957999) (lf 1071950177184858124) (lf 1957999) (lf 1957999))) (node (node (lf 7969822186296669536392) (lf 900827140743299136) (lf 7674692308155511570480) (lf 7969822186296669536392)) (node (lf 1531963) (lf 8264979106917989695528) (lf 1531963) (lf 1531963)) (node (lf 1744981) (lf 14161477644) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 1153025967741452302) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 3457321) (lf 127555160834096) (lf 4630585349)) (node (lf 97318121824393) (lf 79172353769488) (lf 8560226102284798001212) (lf 97318121824393)) (node (lf 175926223028272) (lf 109958679560238) (lf 175926223028272) (lf 175926223028272)) (node (lf 1040479) (lf 1062977069569114216) (lf 1040479) (lf 1040479))) (node (node (lf 2885804043) (lf 3514795) (lf 1153014974101405732) (lf 2885804043)) (node (lf 130304812916909) (lf 837753101628162072) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455614661) (lf 112162668904506) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 8707745983091911983112) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403094675) (lf 107212987891742) (lf 8560081977201117233194) (lf 10403094675)) (node (lf 4094058517) (lf 102265185058846) (lf 4094058517) (lf 4094058517)) (node (lf 131405532717199) (lf 1008918474234003532) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946257) (lf 17181376524) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1261716) (lf 1144024269602144328) (lf 8781587024572645507120) (lf 1261716)) (node (lf 103916399648923) (lf 954855487496159272) (lf 103916399648923) (lf 103916399648923)) (node (lf 729111) (lf 140752454844436) (lf 729111) (lf 729111)) (node (lf 141304358953199) (lf 828752501322055700) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 15839199340) (lf 2617368583)) (node (lf 8560118009301034123428) (lf 105562780467216) (lf 9003074061943710777406) (lf 8560118009301034123428)) (node (lf 565315) (lf 1144037459110920238) (lf 565315) (lf 565315)) (node (lf 140752589668560) (lf 1153002877594271752) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1171471) (lf 3457393) (lf 1071957877390688292) (lf 1171471)) (node (lf 61026184060943) (lf 927825093638864920) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560226109437932765320) (lf 7527172407557188288576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108541542600) (lf 11408850956) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1237015) (lf 11544059948) (lf 8560136020396645777450) (lf 1237015)) (node (lf 11437512784544503578662) (lf 7600977379558972555294) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53331750395977) (lf 1008922872817385556) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846332147) (lf 1062977062656868364) (lf 16846332147) (lf 16846332147))) (node (node (lf 8191210140077751713934) (lf 1144030864524427348) (lf 7010609522600271380530) (lf 8191210140077751713934)) (node (lf 4094124077) (lf 7527109346167288709164) (lf 4094124077) (lf 4094124077)) (node (lf 2023623) (lf 2097375) (lf 2023623) (lf 2023623)) (node (lf 3162371) (lf 1062950677062189076) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926016521) (lf 3293511) (lf 114362363281476) (lf 40134926016521)) (node (lf 8633913990596238000266) (lf 1008885488885170192) (lf 1153052360450097232) (lf 8633913990596238000266)) (node (lf 125908377247941) (lf 864791191529979958) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 6125057697579801018376) (lf 1990851) (lf 1990851))) (node (node (lf 711647915559436422) (lf 3383707) (lf 1153049058962374692) (lf 711647915559436422)) (node (lf 62125695688749) (lf 7084306415907579953182) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928820162629) (lf 954868681635692608) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 846766893925957644) (lf 16846250155) (lf 16846250155))) (node (node (lf 1261021641035644936) (lf 139648916504622) (lf 6936777509209513541680) (lf 1261021641035644936)) (node (lf 7010591510958326464662) (lf 1144001175227400222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085556937) (lf 116010825875464) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 129751902421006) (lf 8121147495) (lf 8121147495))) (node (node (lf 8412490009117514285188) (lf 17046986878) (lf 855787295641944124) (lf 8412490009117514285188)) (node (lf 69823350956079) (lf 116559775957036) (lf 69823350956079) (lf 69823350956079)) (node (lf 14564368585) (lf 122607895969840) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 12349374500) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 114360618450986) (lf 1335431)) (node (lf 26940786663433) (lf 9371657637358869921808) (lf 140753327554668) (lf 26940786663433)) (node (lf 140200551866527) (lf 864793387331960878) (lf 140200551866527) (lf 140200551866527)) (node (lf 1728715) (lf 134154580066420) (lf 1728715) (lf 1728715))) (node (node (lf 110511187435657) (lf 3424599) (lf 828753601907441700) (lf 110511187435657)) (node (lf 59927477723173) (lf 83570937151512) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259987013) (lf 139650191573046) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 9002812823478508863496) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316511015049) (lf 1008913529116033048) (lf 1098979475289178150) (lf 97316511015049)) (node (lf 105564995944616) (lf 8264961087021922041886) (lf 105564995944616) (lf 105564995944616)) (node (lf 61028331806735) (lf 116561655005256) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574767) (lf 936845484885409804) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2080595979) (lf 107215269527616) (lf 8560145030894435418160) (lf 2080595979)) (node (lf 33539064487963) (lf 7379562412976084877352) (lf 33539064487963) (lf 33539064487963)) (node (lf 102762974726248130400632852) (lf 116011227922444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114816699) (lf 1153055654555844622) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 17181311024) (lf 4630814725)) (node (lf 128104447402121) (lf 6863008529720864587792) (lf 9003074060844199149628) (lf 128104447402121)) (node (lf 141300197744829) (lf 954876376337989678) (lf 141300197744829) (lf 141300197744829)) (node (lf 2089183) (lf 1099009165123027054) (lf 2089183) (lf 2089183))) (node (node (lf 11476885643) (lf 3309923) (lf 7231916400593078714404) (lf 11476885643)) (node (lf 1062946280693907620) (lf 864774699392434200) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912455614601) (lf 954865383100809274) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642343) (lf 1153051256106614792) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1220629) (lf 13087522846) (lf 828760199379959850) (lf 1220629)) (node (lf 7852154901) (lf 7600923336363444011038) (lf 7852154901) (lf 7852154901)) (node (lf 8781650092016033906830) (lf 13691191372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856716849) (lf 1044938474622779404) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1540244) (lf 112163273179212) (lf 1153049059767681072) (lf 1540244)) (node (lf 138001528610987) (lf 123156577386536) (lf 138001528610987) (lf 138001528610987)) (node (lf 974871) (lf 14161412144) (lf 974871) (lf 974871)) (node (lf 9445881521099734106334) (lf 1153011674492731412) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 107764756545596) (lf 13355786375)) (node (lf 8560118009301034107016) (lf 8265042144118633463824) (lf 8560226106682844512324) (lf 8560118009301034107016)) (node (lf 1663171) (lf 983086) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 96766150443016) (lf 1892581) (lf 1892581))) (node (node (lf 43433863553039) (lf 3252619) (lf 8560136017098110894116) (lf 43433863553039)) (node (lf 34637770743823) (lf 116558433779736) (lf 34637770743823) (lf 34637770743823)) (node (lf 1663051) (lf 900825486107148352) (lf 1663051) (lf 1663051)) (node (lf 128108541313192) (lf 12616957964) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3691241495) (lf 107214597963822) (lf 8707718980185845383210) (lf 3691241495)) (node (lf 105015777091763) (lf 8265069173412979130398) (lf 105015777091763) (lf 105015777091763)) (node (lf 53331750395921) (lf 14228062292) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 1099008059235991564) (lf 2007157) (lf 2007157))) (node (node (lf 417827) (lf 15033172003) (lf 9002857882564526833714) (lf 417827)) (node (lf 12685107373) (lf 105564659515436) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 1062965521542905892) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 9002857866071852417044) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760605869319544422404) (lf 3457353) (lf 17181474884) (lf 79791760605869319544422404)) (node (lf 33538393350187) (lf 1143993478645940240) (lf 1153052362060709992) (lf 33538393350187)) (node (lf 7822338331541218279556) (lf 900819988549009462) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 8560027915313891016712) (lf 7315726437) (lf 7315726437))) (node (node (lf 927828394321764486) (lf 3506559) (lf 1153052357497307172) (lf 927828394321764486)) (node (lf 62126769446959) (lf 7600833264370896437278) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132458639373) (lf 1008911877164236864) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722466349) (lf 1062939679260966924) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1261056275853262856) (lf 900827140072210486) (lf 9002812845468741419056) (lf 1261056275853262856)) (node (lf 9076653869361651826838) (lf 819747494782418984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008921229322191048) (lf 140751649439752) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114783987) (lf 6936723447322287325198) (lf 17114783987) (lf 17114783987))) (node (node (lf 88858040197222780681601030) (lf 7084234350616960499728) (lf 140750106329148) (lf 88858040197222780681601030)) (node (lf 69823216705591) (lf 11543642156) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564270233) (lf 140752455073840) (lf 14564270233) (lf 14564270233)) (node (lf 3211535) (lf 129753378816036) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597579) (lf 3178789) (lf 134151828045866) (lf 1597579)) (node (lf 57727649128485) (lf 7527046280379342618640) (lf 8560145037491505184828) (lf 57727649128485)) (node (lf 9371810785588751548574) (lf 1144016568389681198) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1663131) (lf 1004410481660166204) (lf 1663131) (lf 1663131))) (node (node (lf 7379382255801213173892) (lf 3391835) (lf 6494019616045590200356) (lf 7379382255801213173892)) (node (lf 97318390292645) (lf 7379517368183718068248) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 864793391090106426) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1098979473275912200) (lf 7047274535) (lf 7047274535))) (node (node (lf 96766755192968) (lf 13087473688) (lf 9002866883166711824422) (lf 96766755192968)) (node (lf 3959873587) (lf 9371765731446508404766) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644900102929432590) (lf 13422690376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452495) (lf 1098975073886666764) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269899) (lf 12885450816) (lf 1153025970023153712) (lf 1269899)) (node (lf 94902964506261946789871642) (lf 7822320299542938452008) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 134704470204565) (lf 134154579509260) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884496544902529118) (lf 97866467393556) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074183301) (lf 3522863) (lf 114361155321906) (lf 11074183301)) (node (lf 101716168319113) (lf 100065222246416) (lf 8707746012778725933118) (lf 101716168319113)) (node (lf 106115557171377) (lf 13825065006) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600517712) (lf 9126903816) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42332338626565) (lf 3342697) (lf 1153018272636338212) (lf 42332338626565)) (node (lf 26941189349415) (lf 7822320290746845429784) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668906181) (lf 123157785346106) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 140747017928716) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5704458261) (lf 107213658374184) (lf 846777896424407082) (lf 5704458261)) (node (lf 7852040213) (lf 864777997927317534) (lf 7852040213) (lf 7852040213)) (node (lf 62127843434573) (lf 9371900865823608832078) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 1044939574134423564) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10551960982613777399822) (lf 113260637323342) (lf 1153052358302613552) (lf 10551960982613777399822)) (node (lf 9224227824150620029098) (lf 1144006672785473576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777863) (lf 1507423) (lf 1777863) (lf 1777863)) (node (lf 9408965512754617893054) (lf 8707655917696434176020) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 134153036005436) (lf 11208417415)) (node (lf 32438747488267) (lf 7600977371862391160848) (lf 8781713136357328388164) (lf 32438747488267)) (node (lf 97926681079912863791333380) (lf 7379535399074901999670) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 104462731952136) (lf 1876131) (lf 1876131))) (node (node (lf 81605370723237347941498886) (lf 3449251) (lf 1153024869706203172) (lf 81605370723237347941498886)) (node (lf 61027123585063) (lf 123155503644696) (lf 61027123585063) (lf 61027123585063)) (node (lf 15772262603) (lf 8265060184905422045248) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 15570108428) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282175639) (lf 123156241842222) (lf 1153035865225297962) (lf 12282175639)) (node (lf 105015777091751) (lf 954849989938020382) (lf 105015777091751) (lf 105015777091751)) (node (lf 62127843385361) (lf 1144037459111116896) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443654372) (lf 90169483231246) (lf 16443654372) (lf 16443654372))) (node (node (lf 1466531) (lf 1144037463741677664) (lf 1153025970157371442) (lf 1466531)) (node (lf 35738356244535) (lf 7600977387255553949740) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973385241) (lf 140752454975524) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 8781713109969049321492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92918464454791) (lf 3359055) (lf 134154378182736) (lf 92918464454791)) (node (lf 24741897609229) (lf 7379409281792660979736) (lf 1153055660864077932) (lf 24741897609229)) (node (lf 1630279) (lf 8265096208204882935862) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1153012773199069192) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175854093) (lf 878301992559493136) (lf 828759099599880230) (lf 26939175854093)) (node (lf 62125695672361) (lf 819741997224280094) (lf 62125695672361) (lf 62125695672361)) (node (lf 100344827885064449117683724) (lf 12885819456) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 846767993437601804) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 101715094462601) (lf 12215148598) (lf 936849889374634032) (lf 101715094462601)) (node (lf 101717107875993) (lf 1008898681950552104) (lf 101717107875993) (lf 101717107875993)) (node (lf 1008921229187940496) (lf 1826828) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577781943) (lf 8781442890692871716878) (lf 16577781943) (lf 16577781943))) (node (node (lf 100616656707719) (lf 8264825971336519286800) (lf 1044942878038360132) (lf 100616656707719)) (node (lf 34638307647519) (lf 139649520484396) (lf 34638307647519) (lf 34638307647519)) (node (lf 1007709) (lf 1062965522482430002) (lf 1007709) (lf 1007709)) (node (lf 3457297) (lf 96768163708966) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p37160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f369e68812a7df1794315819927ae06f29e1c7950f2619ca40dc81b278610b29f6c6370f2e105c3df53eb81d214d22d2c5870b494fa623285a0a7cf159c9f2c4dd0a1d4f8e819900b05aa3ffa9f0c85f272606fa9efc6870e094f762c385a0a7b722bc45653d982620c8a9ebd2af02e54f560a893a4814f122c2ea40a5814a002405353d38b5e19029e8c2f7085d4f3e38b87a2a73318bc9cc53cd91de22929e5c639081a059c0e453998c822294477881311da4e6236cc1650db14f260d280e1038d4e762ef858127394f1e948842b278b22b49e1c8af10bd22362c085df02a204fc0b98807101223bc4758813111a06f43008596a78322949dfc8ef11d94ef6317877507d61e829ddc13703614ee60a381b0a76f18bc3ba84030f414ed6209816725414ece2f28640a7631e849d7c8ed11de215c21553ad828a050401253ab82ce4a3a9d4c6330c994e9e9608596a74b18c41f1819903794e8e18f8342a74312b4439c88d11d621ca9cfc5810bb2165c9609290a73b165c0b9939b911a23ac4045399837a16dc3d0539782b606329cac0d502254e4e457881aa72322b445788e2a71f10ac9c6c813271723bc42b538982be1df41b9470d8c661c329c3c1a50391079601b81e4a70b17bc2d1538388ca168a413c5eb02ed1ac603a882711ce1f82357c6b10d5e17529c0c6ed0e454dfe3cb937d8efa1ee29aec1db070a0d9c2ea86b126b94dee334866d026a0ca29bcc8e326ef22bc40753438d2a4d0a9bac6870da14dce34486d0a6e30aa41ed533f8d524cfa9b7c6ad0e454db605b8622a6d71b9c13553698cd21c129b3c44307b5231e0ef88c6a6cb1b8415d53638dbe0b6c057826284631aa4118932ca6c301642ea535f815e0b4c131535d80c208229adc0b304d94d6622784f908c54d5e418881ea6ab077c3a88326a6a7077c3aa832690d7228c43553518dba1bf29a7c6a50ce54d362458024a69702b4065534983be005419353478d124c6a9a2c5ef0ba94d0e2cf8766a593010496453418dc21c120d4c1ab0352009299fc05b04194cf624a84e926211fb647487eca67723bc46c4fd5906a1f547ea47cf8f9e001a3e8c7d1000d4ce63498704a66f1bbc31148c391ae230a942c1d925094cd60bb87df8fbe20420f8c1d90d1a07c2999c693266307640f8447d88a611f2997c0610ba9230636e81d5015a13e4460532d80b60822995c69703db07640f648c19182098a462c035015a13e446286faa5df076497748c782624bf23ecc7d9118d4ca64738826a64f0764021869903e120ae35186d08fab1f54415453188aa017429886ab09254c9638193238dc61b9431153218ce600941018673004a1dfc98fc16906ed4c7600d826706514c6e3a8875ea63302b413c8260906720a44748832a613089c0ec931903de195c32c9308a633002400582090cc209b298bc6e704d907ce0ec800b03e54c560ec81f2a62720c43f5531188a6010c34c8478a61f114c021869908f54c360ec868d03d920c64738830a6171b9c38353098412004c1365307a58a06d2982c6fd118b032c46287f191461fc2981c5ef0b494c063f792ff91ae21a297ec75106514bee0568287019507ae0ec81eaa5f30764021869903dd4bde461882191ae208297ac6f1017209ba979c0b325e31bb413648c18df620c447388c0a5df0c8c192800d0cb607ca386c5ed0c951c2638486590e194bb615787049fab075402782d303f5299e3fd8a5f91de204a07bc68b0d9d03d607a801301ed295652a8fd514be154429d8a6694ab4bb452f8a590a7e2952976d2ed1a16150468752ed8ab2153468352eb83be06740d083289fab157c2a985471a51297e52f8a630a8a294a7d9cfd51f660cf486b4fd586760cfc7ea4bdb80961a7c0fd4b7396e61b045ed52e983be4b140128131035d4b9e12a824d0d1a1b3a972c5bd0b76067c971c0b90c454b862de85bb016202d431152df81661b9c13852dd8f164b6e21787dd91ba237c42d47db91c2238c3ed87dd10ee203c25585b502e94b6647092d791a221da96ac6330be615d432546d981ca4b3a36bc6d90cae1b5a969c6330b0e17b42ea4e778432084473b52d1829a06ba967c19b038d12fe25f84b10ba9366637687249b2f365c6cc85d4a59b4b3439f873d24154b368c0873923054b2e374872089ab069401244cf89aa16fc26752c988a6167c34a847ca58f076434c81f28dd31bac3748622a58b06740cf8024a58717dc0c852c1914e4afe475888ca57b069405d52bb83b2076c12952b98c6e17543d48622910f1f7444345b18b6e16c43d052b78c6a121c26e85630a691eee3cb87baa56b18cc2b78648a5671e5c3aa83288e531bb413847278e52198439352b182ee4abe40988ef100d4ab63be8420a5571e84954c81b115e23da953c26904da068437781938de2188a0c4c1930b8606221dfc3b1016e09ba1dec3bf0c420ef237cc6dd0df14a9634486cea5470f2c21552a1834e072294fc3df253b0c7c1a8529b827e05d294cc09b09a14a5e227855b0aaa117a94ac5eb0f0d4a4e1f4928c8bf7062c0c68095070916a62c085a90bf6165a948c62b0bb21894320528f83360722946c15703794a2e31585610bca1912944c6270c56155c2f2863ca50f19b432c9285807e07ca941c131064d3bc60e881e49ceb39d4019802d1c8539d677880291ce9) (ReplayFast.packedGroup 6 0x121643784848257200c09547d3900a04aa003c7d3000d53ae3b694618f220664a3054e98d3e07f60e981fc8c7b18ac31e54e78d121d7aa72c157037b18c40de463f8c5618faa71c01b06514fa62f793e8a9c3066ca6fc15b03911e9631787a4a52b1dc494a52938c624a4aa01c633280552662fb9498a70f18e49c353d983be4f629c2c58727094cfe0ed933ea6c707549b1535b83ba4d6a996c1db26591b6631c86d8a59f18e496752df83ba4b7a97ec1df25f953763568d988f7718dc3dd52b383be4aca394c1dd0e5111d6229847488f7114c23d43bf83ba0efa0f7c1d903dd082e0ed820a841b076c106426983ba09a2327c6330c9d192e319864a8c9318cc324420983b60822103c1db040d08160ed82048b4f161c2d345a38b0e168a273c45709cd11de229847688f3114c23c45358c6a14d2249c455092509c60ee827084d70774135426f83ba09ba136c1dd04d914ce31a85328a6f18d429b47bf8c6e1efa3dbc6370f6d0ca60ef83288657077c195432783be0c9a191c1df06450c960ef8324a507077c94141cd8c7207320e3c639038d4a8631c92a0839318e40e441cb8c72072a3dcc6370f711ef631b87bc918717cc46141cf8826073a118c1db04614bd60ee92f4a6130a7c98452b58be64ad2a6dc025275a05640c554d9814a1b5c74754d7807a143aa6ac137035d534e312939ca51f18e494754d1834206c2a67c13f02e5533624485d4a99706ec305851aa99300540a654c789ba144299ad33511614fbe0a893eea98b50c43c353ab8c6e10649d554c38cc61b42a60c13f291952fe0a581ae89531b0c25454bd8dae4842a5dc635090e1752a5ac33f21914f2631c93c8918718cc2b7864a90d3230c434487d915e21f243bc68d0da5203e43984a48b4350fc3c644a98b0e01c42f594b50b6e16cc0bb880d101e2344457887711c612a43c684590eae1682a5cc8d10b6621dc25540e581c2039401254b782b65052320c62b0c8152d62c385eb0d8652cc3c585b511c2238c46888af10ee203c254816f08b204dc2d154b38bd601c436194b182ee4de43c554af8aca1432a56c8db0f0552ae3188151037952a63ee8428a94f156c3a354a5826e05baa51d38b085d528609b85a4902716bc409549f90ae10b243ac8df10e95276a378176a93717a40bb480b9016237c42d842aa933056c04b818aa89b18bc3c8944ca92f1e2c46c88ed91de18bc47687a0a92b4e443c554938f2218bc1fb87750f414e669cc85af0b5a4aaaa48c5e30f220ff49cc53eb8c72121c2b593eaa91f1dc43c5537d8c7210649be45958b021652a38d471086152363ad939ca89718c4a2548138c6210bc42b885b11de237c40988dd037a16dc3c54bd98d7e1b0c5ec548b88b64972a44c4810955521e43f87faa90b1d2446e88df11991f5e00388a30fad4ece31893b2a5e30774978548382a205caa40c06b02ed4a3631884032519514631b9450a8ff0624a3ec18b02be0e12a3dd2d7101951e63c58715221b44344704891915e2242a3bc6d7211120064318800a8eb0174079487f91de21faa39c6a30e414c5e317876d28e505e60ee931682df05e42d7816e90232044316851d10c62222a39c7170e8e1e949df88c8a8e305cca37d3f910b54fa62c393e8a707161c9c1546d8d86179c03784810a8e12aaa35c8b128d32184218510d8e8e233e46888cea133443488f833521314bce3be92f327d9519e42b842e907f218c41f546590c210ba1aac1f506a94e3e318938ea8c70f8c0a8938d88564e349d253e18c620bd406993e108594bce3cb8415034e4bcc0e7546187fa4aae31792aaa6ff17ac9bf545fa87e1e1a9d8c62f2761517609b8170839f18e40b381a7039d516e2e885cf06e5516626e8622a85350a43c348ad8bc622b2a2bd37902e54dfe0b993790f0d0dc620386330f824dfa1b7c36f0ba60dc2a03d4070f054aae95581bca8ab051ca29c15f0be206329dac6392769514620a937ea89f215c951544d8eda0f949d8544b837a51269c6842ea88f14ac07a5445a71610b2a21c0972585510696281aea87f4afc46d543d811201f4012543b8c72066c0e386d901c204649d6818aa607161c9815439874650de425885391d6214aa1ad33b06a1212647788488c9b066c31c815b0bea4a3c326843703654e9e2c0862525221d6c9d354338f0e4cee99d8848a8634efc46c542f8902225647788950b7150b63bb877b0ce550ae31b93f10822174c3dc5429867a05caa13d3c5085d509630693b6a8471d5c3c35421865a3fbaa0fc6250eb64e7a430c86310c14eee42b8807085605cc1e493ba915b4a4445688af11c650763ad8786a83723d4442c8d1110950660368176a82f1dc494e52f3a5e60f0aa0ac639082e4a82a09c5e728231af43c553cf8c5e10149e7540f880e0f5422353cb83364f2a31ec5e10ab618f2a06c0e9256d502e01c807d28134b140d954078b6612aaa02c6392809172e2e585d3280b102495053d390ae217c47788af102622b49e981bca7674ecc0a888b1037a2076431881ca80715cc32554018676431a9ffc351109b237c42653fd82e64fee45493f991be202a9c7d38f03794fde42b885f11de22bc40988ad037a180432053bd866223bc4248350a75f0fac9d793bca7174e2c47653f58c6e10443dc862103914fce0a983f527dd4fc631b8411251d)) (q (ReplayFast.packedGroup 6 0x2292b0bc6a9041957ce20287172be652aab0ac00b013d584e2ed9518ac231c5c3d2560f81660092b06c2f90225582e295857cac13126444a53398dce4ce2b03c40517915816aaa851eac074ac4ab45601a84a2292affc3511092201aafec4570c4557ee035945c892f125c3c455f9880a57b2afbc6250c7d57d69e69290abe74aa43d255f185f2034c089553580da1af4a9a554f87f6553aaf7c3ff2bdb034c0e055eb87ea57a60cc88a514be5392af3c6f1017209b2af2c1992bc70fe40df528d91e64a329ccc19907fa1e449cc55e18eda1e1a44dc6cb0d9a19ca435c89b10d6117aaefc00b260d0f063cb83c0abbb01acad588e326ee05daaedd30108bd55ee06a957b0a39576606a81baaad30664ab455d78ee2054ca9f471f90da209238ec71f0e3a19caaeac69108f1574e0d280eb038d574635e85e70eda136424087150a32572c44155cf8e124172ae6c4930ba954060ab9500aa2f164ca8b85028f07164ca1f8782ab9722743c555c99006238aae3c80511e55616ac281baab8b297c0df55c380ba124a952c689254a5706331875eab7f138428955bd903a2392addd3db0c8156e63a7875eab6f22743c355b58f2e1efaad9c15f032156c619d8feeab5f020cad6c15d031556ae35f878cab53227443a94f0ab4f025c0c455a58b82174c0c555a38c3e1442ad0c69508f5567e06a81beab3b12049fb55158c4a17642a7845b2a29566e0738024aa37546c2cb5599a7ce1374acbc47b0d221442acac05b0419501e03786c3280d564e04a8188ab23056c9e486d92759563e28f81030e8d563634c847cab171dc4456558982b64b3aac3c15b032156162da851a8b4316842cb558388b25412ac0c3f503325392abfc15d29b555f638a851f0a3a16d4abdc60b037555e61fa9416a877056ca1d55778dc21c1aabac055049d55ce22c875727b955c620c81c8aadf221447a87a49023054406a881102e555b63518724a743116c31493a10b2955aea2f8596aad30ff4a55556782a605d2a9ed53d11e9559628c941b0f3d05c60a880d502e254be9fc952eaac74afc2cb556189020354a97955f90ea12aaaaec61d0a25556e3be84190f7d508ea1185a4aa030664a8055498eda5522474c0d511d1556620b95578f2e1ee2aaac8851031029e02c80a6aaa704fc9ce55518bca04fca7d554f8e2e1e8aaa6c1732a9716dc3c355498e2a1e7aaa3c6b509a155169cd816eaa8718243cf55418c1a1e82a12ca5f277e4a36a12928caa7f1d6c09f937eaa7b221428e553b8eda1e7aa9cc0d3080a070495487a0aa6f4edca189294aa6b54949bc948eaa6700e404f487390e6164aa98c0b325e154be40b888311d14c6698c8622aa5b1f3c40f529b8bbe4a6aa95c7912a531db43d054a18eae5282297c6e90a5e139aa93c4e10a1d54960a981769133120428d46c58d8a226445d5523807a11daa90c68f0e09058e0b48162a5834b042c9551fa55e06eaa8ec5952a374afc4538640aa33116c2ca84fb2a2f21ec44754fb8c4a53eaa8ac595257e229c31f480f8c52116c40785948c1f183c47b5513833606baa88c5190e82543e44388d2aa1b0584012550b8bca1912a84c5c3259d541e34a8478aa0b50fc2c9550389ba14ca3b3c7190a3d1d863b3865b0ec154063c883f5255553fe305851aa9fb19f477854fb8c7e229c95f93d2912f1ba439243998732225a3ebc7d7113553e63be87b8a9ef1a2c23c54f58e5a146298fc1ff263d53c6a788782a9df1af42565491913a5244a7784590eae169aa67c151299d53b6a768176a58f010c96354eda7f253b2a79d3910c8953c62d984a4a9df1af43c654ed91521912a65ca5f296b2294322549190ea227435e84a50b661e2a9fbc4d90a314f4e3ad8596a73f010423c536ba5da031a9b3c71708021e929afd39b0b294d662838622a63b1c5428c531989c20092976c0070fdd4a9e41187f1019939de015813b00ea1f443f14bdb807200f42d148ef82d223ae02b85d482c7058c01248e98c5a532a315c62b27ed239e31593d28fb717a43ed48df83ba4a9a46ec1992921235e312939e911b18c444648c1850e2302468c33d2969079634281e4917f07749b548b783a64d7a45ac68126b122ce1579366915f1b8c97648a3842e39da450c01d2639227e10d8bda90c7075498c41bf8c6206fa0fbc1d303ed1916315864483f7074c0fd41f983a607e2131c1d504c509860ea826084cb0754132445f889e117a230c44f08c1118e22784628b3316042cc451b8c5a146a2cbc5810b2d164e2c085928c8718ac32147a18c5e1e820e1c631038506ee31881ba838318c40e047a38c5e1e8a3cfc62f0f3d1e9e31787a68a4318b4290451f8c5a147a28cc62d0a311476316851c908f218c423460f915e183a401c8af1005001e46b80068fcb235c3f2489991d222623e8c8e90fa1219e474886690f7234443d47ff91a21ffa417c8d1105d201646f8804913b237c46e486f91d621ba3e9c8eb0fa521e64758878908723ac421483b91d620ea44bc8ef112d04ae477812a90a323bc428483d91de20f242ac855117d21b642a886c890b228c24247f991461fe23f3c8a30fcd195647386548f9f239c3e747f591ce1fd232ac8b30ca9226e45b8654913322d432a460f9142183a44bc89d0c1d21be44f860e8b7322642dc4805912e16e2401c89b0b71) (q (ReplayFast.packedGroup 6 0x200c62693a3068a1664ab381c301b20794017804d2a59322e31281570eb6165c445884929a655e4558478996c22d94b438a828b5316a43e083812752175cb1e879509321d84a64837b2cba4f6409b8c8b2a66330474b8ab1154e58ec3c44e979d2e320463c8a3f0eb6593274bce971976345cb458a6c9d2f1dc40a886310eb6125c3c48cac99832c745978b4d150628545b0831f00da1d6c74b4c8b8b521f041c093a90bae193c29c963d0f2a12643b0837b2cba4f6409b83150ae615b4820913919162d545a68b6916c233045ae5139956258ec18f91eca08332046478c7918f631f4660c6bd2d2d322e0a88631026e1dc46458cad19761d6c24b4c8b8ee2054409b8199063e0fd41a8884f26ee4e4c0ba81c300ca321e067811e962f34f406d8c4495a706641fa8aad82ae4f5ca724171890205c2422c0f90ada03ba3cac3812cba16a4208819b03964fc40b0814d007e2b4c2e184990ec22ca41bd93d9026e2c5ca15879516c64ea413783c9087e126c4228aad17de18945f94845955a2f345f78bd5063e1d6c2cb884506852ab6556875b1eba470414590f8955b32ec6408c45063e2ab2641d27123c60cd48744b1788822d8a56cc8210fdd2b4e18783d9154b0acc96f82bc893316a43b0838106f659749ec81371992324c571831f093235749f98b6d27e205840a6803f15492ab61f9825b22712a96b23843f08820f648bc8f25218e0a2c5fd449987022b8c6ab85df06f6324cb2e8cc9063e16a49ec81370f824ea4327963d0b82170c29c8d2327ea591418a85730ada358c69b8d490c52136424084988b5359741c0837b0b5258223c4c31f208116a62d4863b06f659741c081372c5e1774448878918d6333455881530eb618bcab584970c5258fc65647898f1222463b8876d192d1e26b1a875b0bba55ac3c385ff11b221249df95d703361e2464b8b71063e054c1fa83508f131e84a4983fd163916a61bd965d070204dc2d4849b162e1dc4b179685197d16a61bd8381026e59742d4819b093658bc3c48d610eb61e4444847898c4a59a4b3345a98b524fbcb179655115a1e2464495011ac116a655685a9154a321a2d4c5a907ee100c5964aad95a6126c5568c8315522c7c645862502a25232569c7712d122b4c4568ad895a72b4c66056898ee20fdc2018789115a2c9a556c76d155a2c5a0b5c16b2d325a2489682951e055a6613a828b05123c1ab44c27d04fe3c520b5c16b21663bac141909e82d705ac774828f2145598613a828d05124542a9bc27d0502464a0b5c27904ee3bba096c12d02d5532600494c8997b00fc63fc6972629318e631840507f62c3a631caff07fa30025b3cb6707ee100c5804b6787fe0fcc2008b3096c7066c0d94b298016006c0a64aa598d2325458d83fd15492c5e636876d18c52b666418cbd16c64fcc56c4b158eb631fa569c3f516cd2ab61fe8b148f13597c5698c65155a32d45948cc10eb65a24a9b449b8bc62b4a24bc581092e222c44992bf112a1f7c46d817509361e2258acb172d0a2c52631cc652d0a318a9f7c7712cc2597c3b68c6d27de2c7ab4bc481101d357e0a893d729552dbe020847c8b53357c5b78cca8933203ca8c873b22f1125e2c085a90b3212640ba88070fbe2254472849689331264250889511b21e220b8c06d02e15a562ff8640ad271e949e0863ead23055c0a98a8096df2dbc9f98ae495a717742f58ad2898718a42cb44b5898612d42ea568f8d4e1a942ea53a3879e4e8a6a7c55127412b5656a85e51a9d5a36314943f0b2d5a2e036831f1cb15a262ff956a954b31a458d93ef1549592e2b1850eac8309f41449134a8035904b25940123b1592e198833521bd590687c96412475591eb23964aad0f054c3ad94d2ad0b1d6cb4156498c4a1584b0cd6190c7d591eb2383312c9129063b6877114815a0e312956aad03054ca0b53fda7fa4a22b3fc15302e5592e82f964b208159f66408b6108063562b3dc131029959e66b4840316d959de0b993fb0c8159d63b09092ace7415421d9060ace31774b37c75b0c5255aab36c5dd2cd718a4b34c75b0ee255aa2cac45b0b2948fe22d923eaccf177464b875b0eda55aab32c7872cc74e4431f56618eda1dc4554565f8eda1dc4645565d87aa596e0d081b2acb340d407f8ee4acaf17ac44e93f90f1616dc0b9565596c22c74ac58b64aca70354b1256518ea24a0ab27c00b04d959360368e6aac970cb47fc564986763fb2b23d03b066a3fc2b22cd5719262b8c5b68c5714f2177c0a993d72bdd590e30085ff2555590619691ecac6711049d45609ac662b8aaebc891192e575c57348918bba1db4ab587870c4a18a446c88db11c64efc95f93770f4216649df862f0b0258d444894932ace054cb1f8895093232b2448c3dd0c5e31ac6448c7b07fa230c58e8c790392053cb048174908b2244422507588b641d2b1fccbf118632bab1ec5f3275158ee3ad8ad6ac734ea421985c3039158dea189492ac6b2a9c5718ae7156253163b885dd0eb65312b19cc931ad23324b18d49307ee4ffe0a9831f0eea4ffab17cad719023564b16cd57197658ae0a996298ee2524c1fb831f27ff4ffc47956278bba1dc4a62d4c52925589675d8e4702123d8ab11c5610c8558861f481572c3f18ac215561d81360dfc0af92c288db11b40a59384ac371f6437d561991da) (ReplayFast.packedGroup 6 0x176c2d456d38bc2150c31f56d1825e02c401256cf8bc21912aa7c7912a9d5b360b3840d039956a62f386bd2b515b2e47a88f7110a4f6c28c85ab0c7d5b2638a8abf0eea55ba0a4c5f1011205240c556c7828e06bab62cf1521660a648c95431857a09aa903c03d0d16130423c514da40e45fc39d9204a1ab1b9c34982a70e0d422e84590330e764212852c76d286142560a385a29cf7233c4554e71892a1b3a737ce71043e08641118e6e9ce339c411082151cf52f665ec90a5232939c684a8e70a14b42fc14a8f2097b32f6486f828b1e792f66144828f1df92dce5ba8bd916e62fd279ac03901453bce77990d504fe3cd2779c28304fa3bca784d14d1e120a5485256b7ad8a5adc78382811ddd5ade14396b6ad8b3ce486c827f22a15b0eb618283052a42a2b61cf0d04fa3bdab60c0f500c525d64b989752859251e35a80190022114c4a28947013a134435e8942ad7f005c00c942cad7b0e548ad56bb900222c2b5ccecf04fa3b2ab5bc29921455ad60268388ad431b8434996a126295ace13c8f22908f224c4238346a15b42b4879827b21793bee77d90f3052642f2b58c3351fcd5abe85f8efd052643d2b56c39d2041598eb31878aad571bb4135509584364252b54c5e30d7e525432056a7847607aab52c69325093f168e58fc5067e4302b51c69303d95a86007801128595a7e3569594ad3b17b49d44acbad3a155c2b08acaad3b28042aa89faad37178c32056998a3a17f431f56978c4e18fab45c41101c95a2631385550c7d5a1e36c9408ad0b03b40758024acef17942ae806d0c8a4feca925669917a1b1ab33c1db03b20942b2ac03f0b4d593601f80430b455916332866b0e49590e32c8724ac7f08343bd86ad0f7d58060ab87710bc6100cb2194f3ac021902a50c89d27f25282a08c5e30ab653cca08435383a6075c1a95639826e1e22302c6050a3158be40c8885102e18c4b1756358bd61af4036817728f612b2b17c0d509022014302851aac1317ac0b956058bd654d2a50c5eb29424a52aebc6090a31572622c84aca94352840b955798ea2559e347875eaa5b0c943aa87530f71546e3af86950b4554663b885eb2b02066440b8aad113a508e09b9422a8631e1ca18879ea70717bc9c142c98592401aa8bc14b036d03969de80e509ab4ef40e681cb02ca1352a86c19f033a022e045807f004953d61fa9254a9a70c14818545f8ae2049a9d1c5e50c8141ae10682509fdb1e44b0c4f9fa046409c1ca900a93af069c0e545d18b86174426840d9abea5392026d06b27460e0406c849b1f3e01343ad8625027e165c95f88db11261f7caa6404d9f3e41ac1c080d9093601341bd945f1fda1104553875b0ee21e1c46c8849274e275a7f6d06b1fda3e7aa46c75b2125517e02687889fdb1d6cb3a4fa58cd21d8a7cfc38120d601341bd8fa528be102c2088c8116c236b465d44999f3e1264199832f1fe13e7e7cf903b06723fb2a2fc7892c5d50ae0ab96289f4b0dec640906b1f4a11041ea8cbb1b5a0c7c5b093bd0646410a7d2c37b009a32043b08fa5274e2d841ff8c44a0d750ac6ab4fa59f4a415419e906aa8570e04a158ae2a8731894a8d542ba74618942ec837b027e324c0a99676a74703649d18d5ca7eb1c7c22f53ef87ea055c74b8199109e4e4c0e153a3a7460e0406c8adea747036402693a31aa14ef60b0928ea7471d6c9d153a7833606c29d1c13f0ec23ea298eccbf1d2e32227dfc28b05323efa96fcaa7063e2ac28f1c6c722eb01d43f388bca27314ac2bd4fa389b214727ccc75726fd36b674b8aab2b0134fe9de880699830594a864abf8aa21364240931c9487154426c94f52a31275e7d18ab090830c7c1fa94391d2d200e2ee85e7157d125e3e084968f2b34fc38c8c46892f4ea42e085c327e90d16ae4878a868715cc32740d986f60e04026834513ae290c06c85dd0ee21e543c4875b063e200c09f81530ec236b47e48343092e0c8c420819d109206c4a0b844107ea58f45a648038eb603642ee87710f12330440186291f32116c820d45f0b253e8e5418e9782ae55e2401c64f0bba16043ca8e970ee22a0c566863102ae0fd42b2941715a2213c24088029f331e246608e97ac7a2b12660c7c12c6903663c4876101b1322e3e0909281b31d6c06c8ab094870d14026878906f6290c65d87950f1206dc319844108660f6432793a90ae615b42dd8c8b064a0c8c334875500360674273862299171c2418f8b6117de354c69683f50dee4772521c04d0f2a290c5b04ad38d7a45d2521c04d0f120e041bd8a430f8258ba521c34502ae275c3b8804d0f1258f45218ad319492aae9c9884e94874ea42eb834513ae01343c4838119162aac5219535196d322e1a2815713ae1dc4569c31f03320fd41a8884f272653924ebcd57070201344eb834493b758140e149d78f2a1e24571813f0bbe33245698b6c86873f241a1832307921f4e0ce81b0868b0dec649837b068a32023cac19b03621104b1c478983420f540d845a98c52116ca8b44999f460cb47cc43458eb601341c0837b0ec22a9c06cc13f1f5101362d4837b070212640268c81093604dc9d38c88809b0e0424c849b0f2a597409b8789009a354465d93f315ad01361c0820f0b02055c31887711916275c56f89db197e1d6c18f819907ea505c425884f10864afc3e993772726)))) (q (q (ReplayFast.packedGroup 6 0x403d47858f0a16b43c657c78aa21af49d057c58eda1c54be1c7a528363e8abe0cd1f2f72323abdfc6290bba5efa886c75b0bba0c2435f910d2b5521062f386311a7a32ec640848107961dc40ab88410c0e0d12bdec5dd0c521d6cbde97bf8d7a116ca82d5050f195ef63ad85dd18f232b4a19c77128663a5abddd0952f620524a834d219a4232446aa97b98ee24102bdbc15f012a24961bf81909247248c4928024af6b24cc49b8024af670574042818aa083179c314845b0eb64102bd8c1470b493e9632c8fa4af5f1db43c887152ac95eb63be8777064d5eae2f985690c9559be2f5813f2cdd5ea62df864aaf4f1694bd0875708b21e3496c84a4ae2f1c5429f8744ae2b15b432585bf0b8614d430f81c6adc318a42ca4b1f87be0f9458f46fb85321bea4bac77d12e94536966914c9083066442055ef8bd652026a7c5db1a9d4e862ed93a0901f176c40753e187da4f82383c6e70e0d54de1f597169947328cb8a4d0f84f25b82683cd071a1d20ae344882aa6cf1dd49b3552584ea54da56ac49b15a9318e0ab95ee96cf318c3ce8b668b0b17aca4744858bd65492095c58502551146228848487431a541d0436d80be0db2b76c0532dd94af627292bcad4f00ecb5348038bd6200abd2c0b304d155c60b3957083cb07440f248b5806a22d2bd1c15b28095e862f685a2af3f1e441f29528af3b0df40af8d28af371c54aeb87a2af33206c0df463d8c7a156c45588cf0e915e5e36b857f20f14d162c393448a5b1ebc96986ab0a5a1c92bcac6230a5f02d4297579380ae12cc249560d80da5832bc8c15b03224f24a1e577988a619bc32e9778af1b0c4cbc6578fa08e109c812578d87b20ae292dc45308aa199432e85ef24b547c690a91f106764332bc5c31305795d961ec9764a4af5e2c1ec9257036d5e2e229909513d61974b69866b0e1619bc3b29757242a5e264a989bd0dee2792bc3c6650cba1b42babc75b13995b4e335865d0e0a5dd292bc13708a642544e696d30c4a495c4ee56d3af0e114c4f5875b0b2e4afc453925713ba5d5c29c975f135a5454b6989bd27ce270a92bd6df069e26f496a87c124ae2792bc3c5d90bba176c4ea977d13515e1618983d92f0709c415c43c187aa068420583c0af030c148c954af88a6115ca57577f8bda4f72bb8c4570cd61154332856d2ee15df622984550cca19742f9857524b7132c26680990da1495e4f889eb08a619ac332865d0d9e26b42a8845b0d7a495c2b689c30e421c5492d577b88a619bc32e85f12ef31d7c9ee57778f36188a4e4c5db0bce2722bbac45308ae144aa7dc09b1e11271e2f189c7136e53eca8a85392ebe269abb9c5e329f53fb63b68fecaee31c8c299576f8ae2143abb6c7230a6d42e611d81eea13739f44f3871b12c939f638c871512e139be1779316914739bc85c88a32136087473e4f0988a611542fb84d09de73bcc784576b87fa5da63d097678b6e06f2bb2c31308955d8e0f096b7052e5b0a1dac3b50c455d86a1882b4aebb18dc2c484552b3f1df4bae49b187fa567a4d2c9b10a7a153c4d249b19362150c4d150958be24252bafc45308aa025c2fb84cca2073c4c795827b1e0942e67378e8f2172084c881575d82be1752383c2a30e0d47ce18f90c0a19f4724867832d23e55d6e98a830f2661290e407888b10fe290abacc56d0c9d5d5e2ec863e8743167c23d439f874218341cf551987ea54629d9c5ff0c1a4ecab1bc5eb2c6e523aba9d75317fd5d562859310aea72fac38a8bf6aea3002400580f8ae9f25ac4b68672ae8709a4135800b2e855d3606b8b5cae97077c0ee83c4913f074c44f5749885e4e2c3d257478c5610baba2c1dd04de19ac01257438cb207baba0cdeb04fe368ab9fcdef05263852b9ec21f05162dd2b9dc6a906be081ab9cc19929555cde3468243007607bab9ac0752e671f9c4115713ae262d0ab98c3fd18b9230634088c0ae5f1b741314ca38c725c24651840507f62c82651c6370c722d0c1fc8ca291bb189446e54b182a252c2b96c715187d5cae38d8d46ae531ab4103572380b60812b84d7092e455c9e2028ca2ae4b308406a8a28ae4718dc31c9723183e0fc458057238c6e18e41f183e516195c8602a8208ae3f01541024b7d8e2e1c545be571d81fa030a575caeb15ea0ffc5c54aeb880a100457555018eea54021ccc4950aed0e5e1cb8398ae370fc41f583e5161d5c6641187f101855c5e20183f716415c5631b8639182e2c0c1fe8c2aadff012cb7f571387ea328ab88c65904e15c3e11780552e1b1ab4104570b8c6e18e421057098c6e18e41f783ed07c22cc2b83c04b03f95c1607d80f4ae071b7c13157018d3a1b1a027c04f05c25bfe35081faadfb1a7c0fd56fb81661ca2b7cc5d92bed5bde363885510595bd602880f0ade718d431b8726ade31ab499656ef8166016c07c434f8bea4ea21a6c34f0b6e0d32743c21f04423a1ab76c17b02595bae01a845f26020312b74c02d1de14bde37382a326b51bee34196e725ee1beab73c0331de15b9625e9310adc721b43f456e1815a0afc13156df8bea500ab6ec71b0f455b6e24085430a3534a62fa818c86db174c3db87b90d5a0db41064d0f9a1e342c2a18d289a0f15542a4855b1a0d343e29e854f1a1d5b663708702adaf14cc29b81190afd5b56029817b1e694af607592bc8b53) (q (ReplayFast.packedGroup 6 0x4faac32d20b219a088474e586384aa07fc2115861855a1c22c2fd1f506724342c2ec6630411484e8c1920b0e6a484aa18c6592861616ec29968aabb30544aec436b8d2a614c3af436986d60da42ea58598efa1ef2c2bc5bd0c45615634786910b4d614e32d86690e05344e2ee85e71a25614636187dab09f14f4b4b584d82ae60a49fd9608b08b1a4c98a559b88062ab2071c0e32b3557b652f95eca7af32fc0a885eb189a0fe49eb58418d2e4cc29ebd3d72e7160be9bb9482acd74c0cb35568b8d1e1d72946c81725195a1e8aa9135051242bab3bc8172cd34fe4af7562b891e14daabacdad197d555e3b68712aa37329c3618b8ea933546c2d253d38d8618a422d9504a58311040db445188a259a23ddc40b0f753536211844699df2ac4a498ae69483290412b4cb787b206da648c3f92e71321668b806d14d931de1ec978a98cf31e40368a3e954760546ac4a4b827e1d6c2614a41aaea027a4e3c3fd2a5526fe205955692fb0544af6497bb05e2a8c4bd899519ee265c4be8137028e56446779841149525f62f1862729c2066c4be863f115222749608c6f0ee25074b638cee92fb153c2ab8cd72932292a4bdc15b27965e8c9f8897b0ee225f409b8147137e59c46a649bf828e04dc3b894e107ba056c96784e90c4e178c9e98c670aae14f452089c701d226fcac84c678bc618fcb0c88a70f224afc65b497d9ab625ec3b8819b12fa5b1c68f8a3ba082354a4bec5e30c4e056c9f897a329c20f74a4c8cc51ace29d43c885572c3125ee0ad93f12f464f2ca7083dd190a25ec4be8c671922189c2f1876d0f2258642a7855718ee28ec9fed59129314b069da92c119392a8ec178aa319fd4b062f183dd08323fb46804aa39546356c9609513308e2d8c1ea8d531a3e2b844f289e327fa052cb3b841101ca29d29fecae11ace58ac66253eb8eda3242960c5e30c4e347c3ad92c09547356c2f193eb154604dcc23968707aa354c57089e513c63314236815327fa58a453a968b1acd5a1e2f198451aa627944f18a7508da5a1ac22c13715c24ff60a993fc95474fac55187572606354a9f5c75b1547178c31398452a2604dc55187710f0e238c9ed96970aae14f49f58a74b09703a496753eb8db227944f18d531a8e600c27293ea95474f2c55198498bc61904454889d27f25532c23d3cb191d61162c793cb0ec25ad4828582fb05e33fac21d61d28f961062ab9772b07f1a445b7583d828e06dac1dc7710f0d60e602a80a0a583153c22d92c10c7d60debd992c4b06b1a5c3af58338c6e1e5c97183c2b0630154106582f9ab62da4c178ae1306660c2256c6c3095960ce1be94551aa6057c6ad85e30c4e190445392bf0eb6130c2c9813708b606342fb8d1eb063189c64787710bc619044528a5f2b0233141ea81a1277222b46a9582f9ab6178cc1488a51152297c9fc9483026e1e24662973907f2314ac16c40518a559ae98885a6a7a73244b358d5494d731dca158ca8948329ac520967094b3153c52c4cb7a7a632dac15c5f12f611e869d987a0b053189c9d1582786f60c54a0758258bca189ca419823a7f64e8ac10c60d037d607e0a397eb17b6062ac0ec2f7061a28cac0dc309061a286ac0cc1a12e370f5c0d94b1f85ee0f8438c84290e8e233c42e483d87965132389c15128c11ade3ad97be85cf0fa41f18c6c85c75c6c58f8b3082ab034c2ac82f707da603c21785af0b6e055c0aa885710b6217452f883d113a1ffc0df878b2826044408981970d7e1adc06080bf00ee1f8499488312e0e0b9c171871304c9605e38c98112a1e1d12c0ad66f0b6e5302c09c2f70eda1c5c1f79748b0231c647d1580f81a60fb4a24d4490381204e0cc83e31026601ac06c4d901aa06ecaaa851aa90b52143c5580b8796518aa14c1510eda0fc4a14980194be4efcc00580987a20c0421853b787e24e3c30693b0955b054c0b98aad100e18349df93b6b00f06641f1944ab00b0ca41bc542990ae50a421554c18c525302c01c14302960092a14c5eb11b2201ca1448ed8eda0fc4217944b10ae1834476580187e25ffea94860d2955528ea51979eaffb0f8c0a89739255e209abfdca5f277e06fc3069528aff313e48d054b18bd652c243ec55901821bdc281874910fa234a3c1c5e70c52116c3ad8782afef136424097aeafeb0774a2057f3a176549489851dd8eb633ca8abc19f036544ee89d915723ba0e54910513bafe645441c8913aafe70e741c991d4afe309bc32c9314afdf11542c485d4afdb1bdc3a256678cbe199c3679666aa0b1774a8257eba12a17c4a8397b0aaff170cabf57e9891e15dabf3c24109760112bf2d203242e13e479750ada15a5f94146827522cd5f968dd82812265211e42384c2afc716ec2e4818cafc3057403157dd8cbe199c5b797dca8fb17dc04b947d2b4d5f7e31081aeafbb1b442e857db8c364b142ea866709253b1e0cf84e501753b0e5d08bb90eda4102760cec71d820a3476157d983be076c1ba57d78b8e162c1948374a317462c7518223243d5f5604b97871e112c7e1f18b1eafa717dc0c5818d01360e12259c4b326895f460ce81df065619bc962541d8bba5072be7c5f7212a051c25e818a896717dc84a81470966062abe6c8f110a60e8abe5c7c527515f262c0862910dd51e67d1950f0e8d21ce3b6947880f721cc252407980f2) (ReplayFast.packedGroup 6 0x14e431992130ada2904b9e5213a7ae4b2c37b9212b0cb13a402094f70bda4a14bc1825730ca5cf6c3586f723063cac866973d2415628e32c865b0f355e5e6b38cc517ee0ff4bc5d1fb22fa0a4c793578587f231327d9c13106513a76212897b06d61d5c2748fb31d3a111421f84392f0a29c42ac908120c215fc2f7846d27ba11ac19d975b1ff55e1627483130e122fcc62686f724a210141ff83f91ac23224a288cbe9d3b1d5c2748e9d14e21564829904b088615fc82285ef08da0cec9ee8fef08d65d6a74ec4e906260c543848bf3176e1bdc35f8e9c9f672b7c0a885eb084a25ec27498a31f6629c42ac978506f63224a9a8d1b0bde528440b8c6318995e165388bb70d7e0c2c0359797205e40b48eac4c71cad3eceb2e98a3084a25ec1b58cbf315627744ec95172812004c65f84e91f665e2c8ea98bd26624ccc32c9784b17b0dec11f8c89023e033c9f751d589d21c240f5837b27b24752bc5c9dd13b2545ca0480132f1632fc274870917e61bdc1e790d9232662b61458f389f671d5c2d393032cd611e468d868b0d7a3ecac55c4e907b2110421998a717e61bdc92891bd07ea0bfcc5658a3b1460f54c4d58a3884a25ec65f98a314e236b48128c89060a62641ec8bf2b14713a41b58757084a25ecc5187c3318a59acc5e83d9314e62aac62c7c309d26314c5e83d9314e2fcc37b9183219a0a2c79558c589d232dc38498aab14713a42259765314e2fcc5e8c6f7242d0dae5e8965d06d562860ed836506ce62dcc0158838d7a628abb0ccbd2d834c44bbf523782a254e2879d77f0e9a1d7c32b878080bf0814103805f0d5d33bea7b92a52efd2df65e28b7d219d0daeb4e87c10bda5de43868633037213a41b59633088a4c5cc4198a1026e052c677837b21e6455c91b977f264e516c15a81dd3006058ca1897ab095e12f4c5b83672d8150c6a188478a8b71a44c628702a46f052cc36987330825d82879c4e90e1207acc6386f728b648dc87991bab14317b41b59633036d620eb4e87c109d2545cc4298a130ee5dfcc399882b1431c342b692d50a7213a49eb86f731425dfc91b91bb262243ce14490f2b1434b54a8b942b197a516ec3981b302d6067c137542b8bda1694a8397a086d71c3429c969d0f820dac1748443087a516c0a198cb317e0c3ca158ae715622a24c508a98a8575a743e0843d026e33bc828830f026e231ca15836f0cae082402f83730ed24dfac5fc4e90e1262fc5478ae715621bdc1fe9221879e4882c65cd67318733141fe9046a8b75a7422181b6a8574bf43af836f0cc61d34104805f06e50daeb4e87c128b60dac09b8cef99de2a9c900cae728562ac2677c89126fd0dae900945b09d217b4b4e87c1262e1c3429c85a52f4211641b58cb719dd630606a97c499df62fc5478aa719de281437b88f1018221e427f58bf82a262fabc1c4bd17b611e2a2dc4e92d3a1f0498b870d03724804a2d814b3186625cc6091572f065dfca7b98c8af0761ccbc158c9a42a461c39d920eb18f61ac54758978286052cb4e87c10bda5de4386986d0e125dfc34898970e064c9cc62c6e70565630e3e084e907b2629cc60d8c1151e281437b830501823c6ac60d86b0dee460c90a8f2b051632f4866586b82a261aaa2dc1b709d217b4b4e85870c661694bd0836b0d2a1f041ec84370ebe1d443a6945b0baa053cc5f5865951e2a2437b9864b17f413c37b986b97fe53ac5ea520189d25a743e093170e1a14e40dc92d50ada61ac0a59885317e1c9cc6086f727ae5e348ab920130e609c2c60d213254a4852c5fd69d0f821c3429c84e9262e4b542b681b930d6052cc4283d9315362a49eb586b8e1a4b542f684e90b4a5e8434a84790012002c5ed8845023d4f5e5ff8bd517ba5fdc5f553179ace2b84aab8cc4a22b101498b4bd1a7ae2f4409b8adf30d6102c1ea81a10f2e0f0c2c398330c6e4452c35c15130d635829ebcbd1026e4f5c56f58bd8896111c20787b3197e31349ec8c8923930c7c9f7916d059e4722c5dc43920d962e605c8270b16f122c9a258b5a5ea188ac59c6e704dd62c60ec81dd056562be19690d0b15b32241bd8bb6b14f0f643844bd1b15a10944bd98a717a206da8eaccbf17e6322437b83cf063e47525e8ccb708822fcc281c6f7211d13fe27f85fd0a052e3e5e88b8f0dee078c17f90baab7b4a54ade9580b15b629c212897b196e62ae5f998a98dee413ac53c4e9196e1c22c52c6bd24d5628e17c9316b1431afc1fe9316b13f1afc5cf589d8c4253e2623c3f907fa311ac4dc44b088e102c3e158998896111c20787c2a9ef12eca7b58978e120f64c445115b032237a74ed20b0dae17bc9ee932708d6130486686d11d3a084c3549114b12b60bc47158938bd60544aee589183421e5c1e1588f81ea62362928622b1171a443728702b1131c24348830f22ae1c0c23c84470cda12ec25e98630049621e7ab973d21e56216384986d30ee5dfac41d78d22ae09c2c40c6e70e0561fe34386cf30fb1984381578baf160accc3dc6e704e161e601f814ca40313a4c3b8f2d09f24802c3bc3d925aa11e498886912f1561d62e085c306e54dfe0a8937eb0e71964334875eb0e3035428d586f8cd209c2c36d8532acd61ae3b6937e8e9f1d3c3cd86592b7161a6028809ca87f50fcad554f98f82103ca7c58678ee21db45c553eb8ee2))) (q (ReplayFast.packedGroup 6 0x2b5c2ee86290c1e1f04327963d0a722b1435e845b0f062b44bac8a0510e22a3c1ec8e9d10fa1b5ca45487d809a0c3c2254871860a21f23c1c45b090212944388a9910fe1c6406d851e8c1f0dac5be84d72f022b9c30792d52f562814568855901aa5f142028a988c1f0dac5be84d715ce1db456b9781158a1af43c144d789ae183c8244b738dee2f72307c60f05d2135cbc087c1088611145b98c850be65eac32585391cc239bc0a894eb0eda17ac5d54e6f8bd6286ca078a689cc329ec5e286bf00d641342638e5a990b13a474e86d7259a1db4642907125962e8a5b9c43d08861f0417481b909d20c3c3848b730be65eac32580f50a7239847379115187e2f2406a86f71edd445606984051ed139be51984051cdd398653d8bff18b6352c37b80d3302d2dce274870905d22dcc74e91d527ae44547308bdd18661bdc20290669cc341c422d806d0492398288aca5d222a28ca9ebcd17188a445635e9114990b321468b86bd296147566ac98771a49183e26b860f209358f482480a50dae5a32824c04d20a5183e26b85eb2f021f04824860f08824f5c2f997ab0c9614e48ea876d2cde5cf25d5d22117562e4c26c87150f1204dc408573d94da2ec469e830b281f1afc43951d594f62f1418586bf00d6475481753d789d2029436b8e9d259a1db49eb907114ba2e8c185806b1cad4f5e5d88c850d7e52c2966cd5920e234925b9c5510ab22972307c7c109ae5e043078b72a29b286c5e298c117552dce82487c109ae5e0427493d71d3a2dcc52e8ba306164092824c7c109ae5e0402690490c1f17ccbd5864b0a724f5c22383dd29a61604314860e955b03d47b1460f87ba17ac8a6860f281e1e2409b8e6f204a2ab49664e6f94d239bc519460f82a2183ca7598c11965183e3188a470c1e29a2b19c4bd0976095cac6c0432b1945368a69024a9a729b46ac98c11a794f5e3e084e907aa0f64c53843730d61bdca69973d23f5412602681510bd613a4c309865088e0f745b98d2529d632b4a07878918f204dc5564b7396e6116c82452cd85f2304a8a6ca7b05f2316a5b9c5eb14da35643b695352f2e503c64044d7af022dcc26b4e6f81b65f125b9d2d5062a0c4c274870916e63a74737864f27525d6429c85c1036618840d097e508721ee428193d69cdf13a496a831506262dcc74e87090dae1f04222963320e22e8c5ee86bf0dee482a5b9c4e90e121b5c21f84432422485c37b8b7289af5e0496a84e909ae1b5c7378e9d229a5d94a458ba30d7e4b348db548b8d7a522abb2c6d717621afc8db82f31889453627492d51cde3a7426b86d70bd61f04b199071229958ce2f58bb11a2e356435f80710aa21db4b29878b30a258e465d52cd85e630ca838c6bd08b641c274ec477008206da737d2d509ae1b5c2f583d91cde3a7435b914dac662e8a74ecbb117de1afc17f91b69cdf135c27498a707b20f5496a86d70f821104966914d0ada62a226bd2d509d2013426b844b2eca629c73786b717a22f72737cbd117dd135e27492d5009a1f04c32844707ba39bc68b8d2509ae32b4c0c870917ba3a7461944d78eda16040a885eb0c6206643c8952911e223cc47b97c9100a4e4c26b84d908fe070c68880cf0ada14d2737d2d5009a1f04c3286b71cdd61de22d84e90e122ffc37b90729cdf154435e844707ba3564c3b8cbb30322fbc7378c44b0ef154422383dd02a206643c897f72a5234f447b856d2726070c0678124b0cb0f54c328d171a4a1db4b3758658d7a1adc2f598639976594c6ac586188ee11d4988803d0d16095abc0d86315c15a36bc0968d30c22972c31d8151aa5183e0cc879109b2183ca94586180d639b2bcbc15128c232eabc0ca1b17465d860368e6cad1b1b0c0388eb4aca71db43c883fd292d58ce3ad813f2d1a56aaa2dc03f266150c60608110a62f1e1c46c8a5f277e5504a5552218d7e01aca585213898e1b5a74ec6f705de460a5becadf06d660546a8436b86d63a74909965b0eae5dfc2f685a5242613a45be93172d3a516c222963308761c3402094f70f825de4319922122ae50c45588ae70eda0ff43c8952911e6227442694131d2e2b1455384bd06f6628499388a3151150c62d281370bd60544a18932706f605cc9fc9653199a4a346355653912251846d68c96a863455c2d280412ef20ad4b7281dd02c6600ca1898b706ba591a910d65330d61bdca698a4724425cf653d83fd148d5b969ec9646ac67010438685392d3a1f042f6977909d24b542b698772ec211e49eb86590cbe5024009826f02d5516e3ab921309d25dfc2f685a52d3a58cc21e870d0f825de40dc915728b60104a7b81d92dca4c9cc319802aca72ac45478a05079e1bdcbc056338eae5dfc90993172d3a1f0422398bf061e4c9ca2dd5b120894c5eb4e87c1262d2df63ab85ed0b4a5dfc020969d0f825de438686330b0e621434898530e121c0c23c978322ae198433697ab095e600c98b8b7d088a516c999837b0f024b4c053814f2c665894b2980d3187d58ce53d8a472c5228fa5bec0410d2211e4bd581430bda5a74c2983292db21c34a7b87c12ef206e4c4b988930c22df4965c6bf2099484e274870d0bda5a743e083d507b258ccc538443086e1d5c2f685a52f2e06b4274977f008253dc2c398650cae1a64235921315622a3c5738ac507fa1bdc35e9244a427) (q (ReplayFast.packedGroup 6 0x19b438182b489af4fac6908a3b14d50286b2e80a08987483c3618d1484171d6c6a940a180aa17d43258539069e1f0431984e909ae02840a08147028a4f643b086cd25aa5eac105817b010a12dc25e84c7229a130c79f8c8522ae009439381d923e226143b490ce89871d84274860e84171b340508145028e135c1a785f509d20644bee815d0416110c261978722ae536a261c15d028a53d2105c5f50322057436697ab25aa02840a2814709ae01543258539069e1f04319820b0986455c6a644c3869e1f0402a84d70142051c31985f50c9614e40a286cd25aa5eac0c8815d04161d84b72420b829e04dc27483d9314e06b40f5976504161ad4261420b8b921d8427485d116de195cc51820b0c46228c97a8b7517621d6c85646cd8142051c3b0805509ae0d3c3e086d7190a503c366843d1fb6421a79fcf3f0366186c2ea4fdb8eb650d2366c34f0f8202840a384d700aa051436693d69e7f614c3c08e0d8cae61f26a6c1d926621974a6d4c85828e04dc623d3eb2d191b3627484770dae1d84307c3d9088610dcc5381eb23fe3212050c4d700aa17d43258539069e06340c4814f02b2057419180a125aa5eac25e84c7012242540db87610f8213a41ec8443086e629c3078c850d9a26163ad94ac8d9b3f047f0873b1fb5183e0f58761188e278c4c240a1836e0d3c26b86d709d2183c2fa818d02ba06243e083d9088610dcc5386cd014200ec01e8c850ec247fa366c4e9069e629c21b84430c1e1d8426b86d700aa06243e0808908ee3cfc64244d780aa17d41a787c10c6641c470686cd02f6026c041914d09ae455c187931d2759135e04d8065026e13a426b87610e124cfc9eb843d047609246a6514d8cca19bc3c097ee9a9b47c4a1a86f72f8e2f72366ce0d00aa41c49ec814509d2135c2fa834f0f8206e40c8814f229a5eacb1986cd1a9a5d4abb6c66f0cd6115cbbb57538ec25d9498a872709d21c248f890cf0dee5d4ab19c15d028a4aeca7acf09281145362fa819102ba05148a6948b2812534e32f86670d9d522e32e86650d9d45361a787c1229a35361878d4ca29b4aec2fa819102ba05148a68257262a1974a04514da57617d40c8815d028a0d3c3e0864b062a522c2bc4e0da0e2051427484d70ec201541a787c10bea192c3198443086e629c0d6914d02f6026c04a808308ee15e498e933f29ea3cfca6986231c1a59f43ad8d9f1c5213e471954f588ae13949d654d38c3253d291ed68f0d9d3cfe79f875b31913cfe68b967d0d7a491491e84f91e7d50d668b967d0d7a47e28a6d071035a13a41a7844307b201540a284d70bea192c3e08633032205748a694352c66174436686cb262a083412644c3898652b6b3e94d2898717743ad84c3257e2244a56567d837259f2bb2cc8f198a58a46b35435828a15e498e9435262a093412b86a90d9d50d60ae85c90cba628c9d684e50c454cfebe08d52a29b17d40c8815d0b9206b41a7844307b205143e0863325aa495c08f931d275a02d431198a3262a093499f8256a0e313a426b834f0bea0624ad7808f013606dc3b084e907b2110cc53931d28825d5cbc4908c988f3f1419b98c8930b51044c294eb13cd0156b2e80548ed31cb48434055af3a05041be815f0bea0644325834f0f82311ca1a8769087a39bc02a81db22ae4eb433282088ed30d3c3e0837d28aa5e7409b94350bea192c623844707ba18cc0af819103665cf43b4968d0efe173c0cf861f028a050429c907125aa5eac8a650718ec206e42748e9d0dae5d9483885790a6e1c8c32c86e126620af48ff576589d2495ca1e865f03b2077433687032f1a47fab9ec19f0c36057cbec97ef11de4eb28a6d4d30bba1d6c26192bf11b656ac8a6568dace2354aa1ac5f5069e192c3e0979d188e05140a0815f06fa06440dc84e92c3a5edc0418579286a4c74a45d48b036553d6b4798a30d9d522e0cf92c5108a482aa1ac43d045e39ba905c66508aa19ac22b976c988f05140a0813706fa51543b0815f032213a41ec8443086e629c7378c4703d63214a1a84bd098e47fea45920b1e5213e48ff548b8d7e2dd437b8bb10eb6621c8dd5435990a1d8436b940f210e1d6c68b85e730c5503e35e86bf174532163b08d53198a32146b34c4782be0644032961d2f6e08dca0794350d7a5f1c65d8c4723f150d668b85dd0eb6130c44593bf186632b4aa78d24a81f1d845fb8a7518a6354c17680c10eb63c7a9ebc4470372108a98ec65f0cce076c0ec86cf049d4b3609b81b6a5971774ab54e61826e59c25c7cb8f1aa21774730836b084a1d843ad897b259604dc261888b257e212446d95ab176e0e04966989931364c72966c4e9061e0c543848bf314e21bdc0608f56a59739840db51d5a082346a88ac32f286941c602880ee9cc32e3c1b583d50ec23984838837d0866354465f8c890eb653d2838ce61171e1d846a890498eb6486a737c37706de1de41944e61886e2e3c3b083d907aa10942748d51197e2fcc3ad897b314e1bdcbc2924e990b1d6c1fe91fc971f0dacc1e84e906d610944bd84d7212a051c3c483d9314e4c9c5c790950be25ec434a977b028e06240c6803d175705744384b8f887e62ac5c74b7d888260f2438c75f0f0719c4a20460f828e4254bf5983d007a11040c444d7828e42541c08189013600f4bf5436b86d62df426b978109d2) (ReplayFast.packedGroup 6 0x28eabb2c7d50fdd5d4e18197ec901f12044074c23895214646118ae1140a5d9418697532f0306641f183cb2f315dde7ed8a98aecb055454c46498be615a4324575381a62a62b8dd2a92a515a361f882f501a610bcbfd8856984712a496a8ac515c2154435e968d0bce58ec2f6929515a212049eb8883184553c62c9888f257e4b5c46d94f0ad1b12a496a8ac515c21af4bdf878515ae236494a887f15a2308e6118a98abff1afc3c255d58ee20fa496dd2db0f0d573e3cb9833078654d637884e6a9eb0c34218540f85ea055cc075161913a552a512c6bd210514b62a0851a8a332ae4254c519144a458418681511fb614b425492d503425c6c2748709063257fc81851618a322894607c15118173f6c6294a25895214648b0852d181e0e1c6078c0b25aa06840a88a2507da0bdc217885b27f2582409b940f09d2575438483192305303e60792d51465303e20a8c0b25aa06840a883ed05ee10bc42d93f92c1204dc607940f87ae06c2607c4e90e1258d418c919898174b5453a4b738d7a1612296d1610a3212a40a885eb29ea3f6c2968b730ab230cca07953525c6302a5b9c1511fb63454607452d8f2e0684319877d082a51443df870f18a615641868b732e960f0c37695cf04ce14b4619940f188914b631985870bda5de429681b0ab9f1bb48c5826d0b0e2ca40da4b7387920f5c218885d119e31945b987448a5b188c0a581630a5953d628c84a929ea573c1c398192d195b9619e9050ad1b13a4384904f2bab1bdc68a8bccab9f53d425491610a32596c3cb84150efa1efc38783c907ae573caea8a32acfb0d6c2ea56358dee288aaeac797082a1df43df81a12c6a57523a0cbef1a7a345c37b86bd0aa21d02b1ac75709d258d461986b7188958d63198587297e1c34bbf86e90ada11e432b8724ac67216c21855d589d21c24aea8761211a57fe37b8bc8abab1e5c20a877d0f7e51440d086330b0e1c3431186e9231615b429683c70e4a0d6c3079050ab9f13a438483ed05ee10ac42e88cf18ca2dcc83355c1841655ce3b09050944b345451255118bda1692a7ac4a92cb612a428c81a10792314c0a883ed0856216c9fc94b9a9aa58229a6c455269952c618183d1086150fe1f682eb085d458628c91db28522a8a875c7fb0225165631486bd0b2a203c95f85b311b6504a28cc4a90a32596a7a7c3192061146625483d717ae33fc37b84e90e12146496a8a4f01823b82677c0c11eb11466a588cff09520f5c1e48cef1e9e477466d8519149d3d3e66d8a4f2f7e50fa677c79709d21c245eb86f7034218cca5c875723ba5dfc2c394bf0e1a336c98884790c4633bc2b686bd21d619647a7827f09ce02e48b054b989d21c245eb86f70342336c35e85512f7e1e1467988db11c252fc3868843119e50ac6778749026e3d3c1458346a96312a467f87c507ae13a4a56c7090a062f5aa42c5f32f9550fe28c8cf2a86b2364a0954238eda4edaa07c559281d1d0626c8740a81f116cb1a53d7913a21d43c69573094912a6254980b02a24f5c52393eb9fb630729ebd815197617b42f592d5195a1c3466285390ada1af465984812f4e04dcb2b8883184630729bfc30d18a54cfe52e830d1a3d4c5e42d842ea49301b406a84812a5e209a8ffc5eb0eda0fc498b45018ab2030437b8500985752c4a5c880c90df1df43db481590de2052272c3f9185512a60a885eb23fe32844d0899d033253ac6d698151a0a31cc67985870bda12a4527851919b611b467f855909ca33ac06a980d037616cc40b93f9113a508c0b944e58efa18cca5d84870ad205a40b18649258a139431187ab0a6514660a8855325c633fa254d81519e617b42f584e925aa336c3868cff249212a429c856d0d7a2e6c675831109b21204bd381370296595c6778883210640bc3988518a5c758d496084590eae5dfa960c5eb00da1af40bb93790f094a562b6870ca49361b49ee85a5008257528ffcbd723fe1bdc67f51ff99422f5c1e783db09d2573a8f8c27521bd476e3e2969ca3174b8c46f51158d7a5212867c6870d9d42b635f881297e30bdc8cf46b1913e012c3584a6b87c629aa51ccc0d1fb628e25e3cbf105ee0c0c5e34bf198920bac5f84b8f971e00923bdc77b0f7d3cfe30f81b4947728ec56f4d1587d2054464d90ad085528ee79f8d15147542b63b88151215a0cf419895ff2c1142b63b88151252a44549bf4d15834234840a8907119121dc464d842b079206d409b8d152c1141c61f683e918193cfe79f8ade9fc321841e884289fb70bd4c074f3f9a4250a402a8a3b0f9a51446b04d4d87da313269fca5f277e5ffa690c05519f5345669f937e99371dc42f5885710b6212444e93f906a24a5419b8172990b0f242154c658d7a15443a34c4788b24e12611c53f01b660425c7c16303fe01fc073848f00c52df639498b9033e188a3a0c7412a2223342d995ca94d70fa46324a3b80aa0daa4c2c65f0ce21d7a3b4c76907da0f8c60c476999360fe461146cd84e20ada307c6572b81135e0b198b686d72b7c65f980b19f5028632e866f0ebd01561b58b8f069e0284220965b069e02845be843b088211141c080550bea192c29c87c10c1e04dc9ec818109ae4b54bd58c47295a1774314875b2ce2165ca1f986689af1d8436b84d7281e5ef45d8967d2316476c19892488c1f0d3c96080a0856b))))) (q (q (q (ReplayFast.packedGroup 6 0x1541a787c502be607c3b085970c6605b41c785fb0416055462243079476164c2fa864b02be5f3c96a859714da28ec2c985f50c96057cbe7961d0b2e0c1c58acbb119762c546a9430780aa28ec2c9834f0f8a1df42fa864b02be5f3cb0e97ab0b2e14e420a95b50e1e0c1a2fdc77d1b9217ec2ea4307976234f46a983071a992e46536968d18892e3620197308b2f28ec2c98055069e165c3e24b7f8d7e1af45cb4b15861a42b23b4c3e902ae51222cbc0550b1e164c51d876923ba165c2fa864b0a722c54527857516fe31bcbdc8cd6962b01542c7859314761da48ee85970bea192c29c8a4f0aea5edc58a8b7f9472336a58accd727a62e623b4c75b0ed123a624083448ed328ec2c985f50c9614e44748a390ed2165c31485dd162a15d463c97bd0ee20fa4c0c878717ba23941818fe0962b177451f877107d2055cab5878711b22394424886106a20cbcc0e842891d3164c51d85f50c96165c3b48a750aea5f023b4c75b0b2628ec2cb858f0ec217d432585390ed228e458a8a5d2f6e1b5c4748ba2962b17d4325853925aa5874bd58a1b14d2443438c8a328ed317d453a85752f6e347c9e98bbc8b2f163c02a859723ba1da251cc62908b61af483a452d89b214b23b4c7690b2e164c51d85dd0bea192c29c805519fe31ccbdf877119b61e1cbd588d919d621fc06a981118511da602a858f0b2628ec2cb91dd0ec21df40af85f50c9618cc828837f0ed123a635f90868ed3372467f8b9b2f7e1afc66d84b5210d165e3ad85970ed223a4bc28c6a91d328ec0b687690b2e0e3c64781551825165e3ad858f0b2628ec3b0877d02be17d4325863300aa13a48288dc906fe17542fd85970dae421c47486c30d7a5e145c848e9af0a2e3435f8ca88b2f11fc31485dd0bea192c29c97ab096e062c09b85972ad6222c2db8a5f10fe4e944748cb28bf737243be80fb03421e5c20a86232b6a14bc2918f732b9e0f5c18e96588b2728ecbee8b150bf6348451d85930ee20fa40ab8fdb0ed228e45bf85e70f0e23644728bb514be2184a72842b032a0f249dc4b7faf0a329a51cc1a114720f5c9dc8c409473068468d85e725b61e1c18088e517da218464293b88ed30fa45d645938b2617ec51c8d208b273b0c51d8b150bf634842748ba116fe3b0c58a85fb1a4201542c982f52f0a30622c9cc49194e116c2c9876928ca224a5d0cb150bf6348451d820f060e3124653951b0aa6179c9e9806f0f1a53c465a4b7f96fe0bd4be54b7f96fe48ec68995ab18812dfe5d08b7f0bce56aa761cec300aa3f9a2c9c5dd0c52164a5dad78519692eb60ab87710bba18a4ab591d50f0d2c565d685fb1a4228ec5da875730562c540ab8fdb0eb6310258aca3b0eae60ac58a4bb5975a17ec6908a3902ae3f6c6264a3981f62ed48388c0d14720bd4ad34bb58b6e1dc451c4bad975a34842fd8a3b176a1d5cc15875b196a066462083cb27c1312662485af300d2ed65d68bb51a4156ae1f695c9301d31261f197a6976b5e1465f4bad9d861df451d815f0bee18dc27481a10f2e1054ada8bad0b0e42540a393032976188c374846b09ce02e43af8751078d2eb6be28a3b1a4217ec5da8c492c3a2eb2624cc4907da31026a6c6bf01aa51e2624c307085e353442d85af1891353618395aa989322747ed87850d7e31225daca3b0bf6348402a8d4d2ffe58745da57ff81f6083c183831b0ec2461abfdd5cf0c45353651d837f1a9a2ed61c78d210bf628ec0b68bb502aa2dfa6a6cd211a9a17ec69083070bba56ae21792db10b616dc44e8fdb2b563122beec7572fb360acbe257cb976e48ec62057a7b00e57262db92daab4f16bc96d5583ad1a3132a66c77f2999541635f897aa9e3238484a92d72b9151f63be84152b6948ee2f881472fd62f6c5e351d591b22394424886106a20cbc21545fb8bf629c283ac5e729e12f1e0af837f031d29ae2fb814708da5ecc84a84532f4d211e20d87b88bf73b0c6908a3b00aa17ec09b814714d6211c5e396710ee232247f3c7cd28a1211ebe28d510bba18a42cb967111264afc3b8886111b61e14644961d197e2edc1f183cb0852087c4234bc7947617ec0a38d5094d713a451d85fb028a051c23b87612f8a354483a8d1a8bf728ec02a84e914d617dc04b95a72cbe51f4c2185fb2f8a1d843e681591fce4754adb8bc71aa232248e085dd0c521dc412387872b0617428eac32323da0cbc199923b21f20f6c12081e903ce11f42e84a6b80aa28ec2748a6b2f8a35448ea8c892f8e346c314845b2a0a2eda8eac77123a929ae84a85f12f625eecbf596c726221d5c307814f02be05745ed9517032a06840c48a6b07b60e14188811f019e070c40b889d0f0a1ad483555b787ae06da9dbc3f10eda4edc21585af2b6e216abe4d34d09a15f1e1bf9592af4f4b14b634ec380aa1f1c51d8ec31a36597c3b097c52125597e84a85f1028e5ec4bbd86950ebe19c423698372d8d3b0e02a87c714763484bd38ec32cbe41046a88cbf03425b1a761c49502be5f1c3b097c524360dfc6a884950c52116c76195058d865412be3c4e90be2607abd3ca3b2f4e5f1a7ecd1df1fb20ccc87057c7af0a5f163ad8d50af4f17c4bd887572f094b761f492dc90270c3435e8812af2f2274a0e578583320f8c1e58c230b5e4e3a611c3e303320f2c951938f22c2216a51dc0551846) (ReplayFast.packedGroup 6 0x1da627385f50b3205543b48d2d0ec217743ad8dc90c9614e440885750ad22994c0e8d2b01aa2ea4aea8c7a9023414468686bd210e2eac3c286d7048231ec46c88e51ff21dc41f4815710922184215832d06a11da62fa85870e1a14e440885750ad22994695830d01aa2ea43b48c7a975318dc20a877d02be5874ada85d517521c3c23f86bf11ab1d1ca87851e902314e42c38d0d0d7a2a8c40b88cd102231ec94981952d8d204629c84150efa3064ada85790e1e5edc3a383091751139e2cc842509ce34843b08811070e41443ad963b1a2a3202408c5990f2e139c4618d210ec210543be95b50e1e204446a86bd0c9616ec31b8425175a1514654875b2c7634f40a884dd0c4631140ca83ed05ee512a654d051210e0e343518247219e40d439e908c975b1d8483f90630eb62eb246acac51a2e1d6c44683ed1865204640185390ae6159440886bd19520c343a388d3119a23549bb889d10c21e14218833d290658ea654ca6d19522812408c803158a29746888d1702a21d6c09f939d0bfa2042690c8c30e1a14e42b985651a423a5c68a8a05158a23bc5684e9798f228fc5538d4d82a24b8a690c70d0a7217b420a877d2b6a1c3c69086bd15462334c0e87469a432b14404ca5d02a23f6c61944e78b321e5c31b8155159a345463d84150efa56d438788091a1a348469687610eb604fc6e48fa903422ca4bd586230dd2139a690c1510e1a15d465aca651fb630d2404c5eb0d7a20246968ca98eb604fcc4a878490131af438685ed0a722a8c466874705ee30d22ccc1550b3217d469a88c32dbe192c29c85651a3e29d46a380d511de323c40485870ec2082c6e448ef81aa179c3b883e902ae58bc0e048099a3e18dc20a877d02be56d42ea85310d56124c7b288ef06fe391c0378bbc8b33055469a88c3145a1c343b088031aa62b8468f813f290620243ef92bf11ca082c83f8599093a1e12516c5390ae6159453a8ae11a3e351c0a8924892eb17d43258565212a051cbbc982b08de11c430798730ebe25d45168acf8ce25e4ca20815d25a52b06aff8309157b51a447249fd8862218444949f993f215342af8abc93f327e42a289fc94032b0456785471401329e39295b4990b23343a34c498c024e3a620c5af2a95308e551830d2c65306631b877d02be56d4293c5270ba928ee218818d9546216a0aac18d147613a40aa85e30c4e190445288a91162297c9fc8861163e30640ca8bb5295606f4558814f0be2597cc0f4c19ad8e2ac4a6a948297db0f8c5dac3ed18392ebe2d79160831b06340aa86270bc61904458886103422c5421583f117330fb462d4b15879206ca0c6c1550c4e178c32088a5109222a444e818d116221849fc8a3b084a2c5421583ed182618ec7f3418d8bc6063258ac1a107920f440d893b9026e520cc0c8a8e95471af42f3889d27ae16cca094887910e217a51dcb99147632ec0cc83e300aa189c4738b9694772e640aa86270bc61904454889d114a21245518a3b175e2c5468b4baf8c4e178c32088a9113a18ec2128fe70f8e3564829876d06fe1e2c3618bb0975b0fb46224b99973205525d5d051210e0dfc36b4ba1910204dcab14b1580aa189c2f186411162218458a8ba1172e015458a8ba10bc61d6cc0a8c2315612e865cc8aa38c4e178c32088a9113a229442484250c762b5c51d98011fce2a8a5ccc761084a18ec3e6948c962b1d8402a86270bc619044588861084a18ec58a87cd21261d6c5cbccbb163f0f8c9514b158ec2015431385e30c8222a444e88a51092109431d87cd2126082c58a875b14752c56b0e94510eb62ec46ac876d2d5128ee2f18c81031b1dc41f4815706a206342c9c5e32c41148e3b8941c80ab28ec2c985f50a46051c27490950c96169434a97830316057c3ab815500aa2c54b6381a119fe328466d86bd0f0a23644248e9718e52c562fa814709d2425432585a50d2a5e0c229846d145b17d45d5818a90e3179c2cbc6bd2ca5148e02a81550b2e33ca0c6c3310f0d05560aa8593147617d4274818d0a46051c2d296c7303e06dc3ab81950342053c1e4938f2f0a21061f48c6a8e830c448354523831a05542cb8a3b0b2617d432585390e8215b443885233032345c35e88408a472fbc18186f71a2e148c64048718b2e354a3a0c18d02aa165c6a9874108d5148e3b885e7222911ae68b8c810bce1af43b892dc831b063451d85930bea148c2369095028e1694bbd846b2b5e21c2291c5970b264b540aa8d530e825eac2914741861a0bdc5164523990234f453684c387d2055c06a9448831b05542cb8a3b00aa13a41c2818d0dae0c1c26187412099130e3b08baf0416130a183d0952fd6051c01e8188831b01540aa83851476164c2fa864b25aa063484a8147097a06220c6c05502aa0e142cb95c117620c2418d902482ab05542748593147617d40af8307303e165c325818d0ada29b20c6c3071476164c1a785f50c9601543e284e902be607c2cb8539031a148c6a947418d7a627a291cd171a7a32ec35e83cb163e31120c6c77d082a6064ada870f1aa6345c2f3874082ab015451d8593069e1f143be830702be17d4325863309d203ec2bc815506fe36f40c681910baa0504b9e85230c461eb4959938882ab13a42c98a3b0bea057c183981f0b2e055458a45fb84165e120aac4e91476164c2fa864b060e)) (q (ReplayFast.packedGroup 6 0x4dc8298173070e201c9fc87df28a24efc45488e51a0a1904322876d0bfe1e2c399879e84bf18ec3e681550372328412f8c7307ea2e9a12fc15502a23284a758d050c761f343d085eb04be201c52f924884bf1df46508ee709d2266c4cf80fb20a605cc0bb8137005606bcbef819f0f721edc614835f06ae1ca480490432042012c094825b04be4daa3d0c1550c763394c1488a5277e4a4c6508cff0f9a1e84639984d026e56dca5647a1a8a234143d08c28a52760a44528a5f02aa4926b9c83f918511e863b684050f4148ee3308704a3ff1b9c1df51db8ee2130a8eac3d50365458630f94d72589445630f81b2a21b10fc221921aa15b19b4382507587f21c644ed5071a64e144a835c6f522060a1c149912a8ecf12043b3506582a24ac40dd4ff980ba4d822cac5510b293f860a88157154d3ea65368a5d08b62992761d5970a1d3a5e74b82f505ee29d274bd37f1465370e17b8a989a9b0fa40ab944a9a2b345417b83091705345662982f1177932a62b9870c9833331417b8c1c97db091c8324bb594ce044a5d7cc3f01aa28ca5d5c2eb15312ea632e8024974f106c8364b9989ba159c2884b91826e595a4d8c19913612c5ea37843091df0c3406a83e32f31223640d81bc902314ecace436b914a20449554155972e2e643b68ba702aa22b45c8415582aa2e5c5cc836b084a22343e38b1711de051c84a982b1f5611bc3ab875f276e1d441979042962f2c5c5324ba7911a2e645cb958314e12e66477836b084a22343e38b99028e60ac3ab9785199a2e760d081ae972f0dac212888d0f8e414c4778b9707e220f48368b9d0ec2424c3ad97c519765804640837f06ae60640d09043035e0cd40a281eb1ff52e764468b97107a23bc0aa8b9d2ef6051c47481af0342261a5cec5f11a62580463d815f2cbe5eea5cbc36b084a22343e388ef02aa34e45cb8b998ec252346ac4b9793e227bc4744a2d8d861e124bac465212923be1b588ef2852602c66681a102a260640d78bff026e58249fc885b287e316a477c36b15ce2a64c098ae0911b0dac21288ef084a0dac4ba91db0ec2230c4468a2d285235646928a7b0eb604fc0368fa91cd62c7ea649532962f5a3461a488d86d610948ed89752dbe0dac51694291ab21d6c5cc888c945b0dac573963b276e20f41e4965b156125d6212836b23b605546968d390eb647fc56688ef8f8a0d3a1a2c771068923a6b6385f1028e42540cf819d08e20094a1e95ac902711942f7934d010213323b4d4a90f0917ee23293832a4e135a2ccc5991a161b0c5d345998d7e1af45ce44e78aca5ea4a8144b38aca192a235c5750e190dae23584e70bf6204c1b584b30eb6178c2cc8b970c5616dca088d528b33178c3ab982b0b322c7c2158ab107920cf46af8195036516662f1862b0b6e0544a088ae0896711ac27385fb10260dac3ad87570c6e05543b4877d09662c7c5cb8caf27d232b2259c5e30eb61d5c42b885f0c56297c9ed814f02a2190430081bf019e12cc2cc8d17256e2c5a2ccd3e930561662259cd0d1a5a12cc566436b8eae1094bec836a9027139c5f645fb89ce11acbc28cbf0bc6204c47783c9036e06cc09b81951abe2ac40a385fa9027139cbc28bb48bf750e465d44d788da135cc0144e788d605542fd87570eb6139c3b485e710262eb4474859308563204315982b02a22a9a409c75719125f1468a982b15bd1da63ad87570ed2178c4ba877107d2055c2c9833106a2213c9ed9393102525d663d8c8127d231e23b4c7571a62346c9f497c48bf711ac3b485fb11d2179c4ba8c89175a23ba4bac3e930761f7421548ef8856216c5d7862a8ed311ac0aa85fb0ed223a61e4965a90274a4c408c6010c811da65d6842b10ae216c52f889d18820704067876901b620442f1862a902334c468d92b71a811da66268593182517ee23584e7884a3f9a261c5e32cc911ae0aa846b09ce130c46185fb0bea5b7c32585390aca1da435e88110ec223a44098cbb19661d6c4778bab18d523a65368a470eb65e12408c46b09ce055426188c30bf65b7c2fa864b0aca1da429c8aa310b62c7c5238cb311de25d23b4ccad267e297468880d52f0117ee46185990bce1af42fd87692f0a1e145588cbb11c604fcc1747698eb658ecc058cba8bf7230c2cc870d0bda14e42b98aa310b62c7c5238d4d15611666656980b1589130e65784c303320f8cbc28dad07962c7c3ab875b18f64e3c42d8d2d0efa057c2db889d0e1a5dfc9699413095e3432273c46b02aa139c2fa8d352dbe192c2b28cc514ea351c0cc83e3163e0354ae2885689cf11ac0aa84c3118628b438685fb1989130e657980b159911ae2cc84e70bea1da446196df0c9614e42b288110ec232a426186bd17520f74474830d08d610bc3ad885b113a1e12474c5e70c6229b451f8a690b021dc40ab88e89753130c35e8c191752216c186889d08d634863ad8784995310543be95b50e1e32a435e8bab0eb629b469e830d0902035446a4ca99a2e1d6c886905106fe2e8a408c81109862a8c42d8c1907ba60742174c198d7a2ea4186842f175b0fb41f48c129753179c3188a3f14d21dc41f481570902370c1a244c3a67e297468884c318f120462c38637082a1df40af95b50baa1c3c29886ab092601841bb837f3036204435e8aa31909204636b8a5d1a222e8c06a86bf1ed9) (q (ReplayFast.packedGroup 6 0x550ac4ac7c12d394e9e1be9454a72f53849d38433272d5fc615283ad30c20ca400d97f0b11700ec0f85889a162432c10c90969f5f3ebc19b90d0b10f066c0e556c5b10e5b1414498acad8b621c78d82952d89621e14b8299051a3c52777d8871dde3bac14d96c49ddf0a447775887a1763bdc14790d8ab9b1abcae658858dde09aac3ec6270aae190ac3bc5870b161d92b08c3ef2c2158362af960cb0d70f9c9e843558ee20d52c33c19b23a961963be87beaa87147c28e85b32a855d26a28877d04e21bbc3db571581d25c523d3c71b07de0bd4ba44521838206fc2da85b70c161834290941b0f4d618e0ad81cc8dab1a2430786d4b06f0d7cc1b5861801a002c1d682a504de19a41945851805219dc27c98498942117ac21c2a7308960de1148204b05f016402e85d5030a0e1ac11d053204a110c8224fcd9f9a3f4419d8faea94b52940d75821861a51acb11581b8e2a40cac0bc6e726b560460a98c9b085552d61f181990bc65ff4a5595e314be043ca5a580f8f821122c06c16906e55f660cc83e3037d5f461f197d0ab0721fc52f9582aaf7035452f887f29fe0f743de870f2af5306e1f68c1aafa353fc45297d885cb034c17254cba9965ce2b5ad6b5070d5ece29f981085cf0684be842e385ce0b8a297c61f0a5d344e2f18d128a131424c4556e18bb65b82b84c5f72f65328eb848ca28de31bc4c5c55cb8bce572aae8c53f2ba1563e2a6958e928f11544a355dd8bd65772a03c5e7280d55362f5954cb00f545ca0456838bba5a0a3d0c7a10a1d60062d987a6afff137c37957ed8ea21d92afcc4052bf15dae0cc93bf14be1e44bb54c3d81aa034c61e47d782ae1f5aafcca5f2fda57e2becc0d50a965f6432286010bfa16ac0df955530e15fb60699820af835094be057dd8a9653fab67c55d2d9d5f662a5864329fe2292bb3ca5f277e1e8c3d2860d2ecd5a5634b87648b630fc442b885f0c564efc9ed96950b615f2e360863caf8f0ae499982b2abf34efc52f84050b6257e2777c2931ddd5f064528642af7b318c9e68642af73008c008814caf63004433957a98d1a4a12bd3cd692556324abcdc58d0b160c9abc9c7a50b665e6abc0d5273005552e2f29620a9e7201c9fc8a5f115253caa72c4dd2c5551ee2a480db0e32552c0e04cd7a9ca51ec66b54e58ab65392ba5c31104ad5cc63128d56a767101438b93b30f4623dcb54d3db272653ce9d1860129554aae2f2815108061dd4a7993b30c024aaa3ebc77525551c4638887d6a9ff21fc52f80d5038206fc2da94fead3305440e0568d8ac234fe9e2864486d74ecc0a885e30eda34fc1b556658bee5d72a77c45b29dd597e07e8eacacb3178ca415633866e0d4262ec3f918b958be3ab982b23b958261f4842eabfb1624afe5601aa362f22af1c151300d57562a18beaab9f1d6c69e55c98ac21912ae2d2c50c4557061e78ca0ab5b19743378762ab571d6cc1d55a782a25822acec75b190121061f18840ab0b56145c154598c6a5162accc4710b45565e8fb9217050a4522ac2d669115155f606d8a68a9db157403694eca9230354abe4f99a7064fa409b8f989723178c35e943d0ab622a45c894908b9f173c031558381aa55eeabd85b50a3d55be38082bd0d32144aa8dc1992a350b961fc82e4aad71df420787bcaac7136406a958485cb0bb412d82e4aa97206452f8885114a5a62a8dc0d32bc53cfe79f850ea9830544a60550797121afc647547b8ab651eaa81c75b2df24e4451654f18d7a18f2a72c54919a1309638d8c24a9af1b0c3c554ad8e2a55bc9fb45a18bc618943ad85a0a94f051c0c454978f224e72a47c6bf291d4a36a50928c8c0f154455f871509b2120444195650c0e2012a46c625027e1d6cc24547b8a8633a295dd4d3257551be348847ca8d30684ba5545da6ee5172a24d2d52891515e2f895af0b4611c4012544b8a720492a24c5730366187c76143a180820e820ffc1ff00c550fe14c9030a867156ca19543d8ab61912a19c8a52d9d50466af94830c02608a9dcc6bd294d4ede2d195070b494e96add885ea73b1db4a4b4d219a4222a29c4c03f03d5348644e8d20a6ff159cacc536b9cda3fec1099008a6c3047c093856b01f14cfe0ab83e90381146e08f8127019e14e428d52e38bba1d6ca1942e787e20b9a73dce7b0e8d4b761c39052a5b71afc1848746a563077c0ee83bca52700fcc2052498e1e5fb28edc3ed27a105ce0aa81731572476c6798cff2526336c92496df25623392949d2d5249305549248c730ee2476c67988ad19f549260aa91db19e605cc55c92932dbe33943148cff2492336c958d1dd2f7d4a4e0b981551572476c6798cfb0c4a33fc3e6924919b61af42ad876123ba5dcc93c81372f8e1b5a924c15f19e6177404b85f72c3a062c5cd91dd026e168635f85a0a3b705cc0aa8ab923b618ecb6f805519c9476e0b98155157233ec2f8899d134223a4bd88a6b303e33943ab8cdb02be189c2a791db18e541d6032813703112e9e31d805486ab055c1ff8354933f1a4434793dc91ab1f1c829478d8e32235228cc17528f652220b9c15502e633ec28c88c319b633fc35e94030bda33cc2f5815123ba04fca2b878c8a3305540b98cfb02da1464672499b8a8a120406d90748f431a44382425f8bd60d120b9c63b0bd605440b6815519fe1f3412f81a1035e) (ReplayFast.packedGroup 6 0x40d233cc4a12dd512d604895410bea15b408f95c30969124e2fa8493096b36dcacf44938bea0d3c3e0809128fe051c3b084b50cf206b4ab890352eba0514aa08f9d2dbe15b408f805d0a62124ca3e86671c1a0f6ca6d80b3056d3e76c858ed11cae03f47b1852901e919e61a785f501221f04a3f81470ec240d4813833b1fd512d62fa834f0f820244a3f81452a82230c33c975d0efa057c31b8db70366567c25a819f0916536c32f81db03ba19b445182b30e065cca33cc5f5069e1f04048947f028e1d8481a85f501220d3c3e0947f028e4b546db959f09165504257815f0efa18dc25a81ad2ae215a40a0990b1da240bc8158feb1cae19e422781d1044203f47b180f1016602d4805862304fe1eac95981e52066408c40f869d0dbe1d2c32a40919f3a04dc0d785f51f3a04dcaa098cd097a4e143b08091010a12dc1a787c10c36067c0d0819d1752567c1c28323026e3f141998faeab3f18dcacf58fb80aa1662c66cf9d026e06bc0ce81a131f62b3c3b09035204a633419b9022b1f70d3c3e08f9d026e06bc0d0819b20522b3c3b09035321263ecc7f4acfaa8217d40a3982b29322f6cbf5860f0e9a15945674f9db22e3e72c8ac61b0c6e64247ce817b030206b4c8a591783024092c8acfd50f621752c89c0b1033603c2c88c4f92dd56436c868feab21f0a1c84f523b8cae48eac86d00b04fe3b42c85ca790eb629b2c84d1dd1a05641e25b805709252b3e2fa90952ef252645ed8aceb20b0574a2059038416358ac80c75b188963fe60e83e3161563eec7d98fd87da0f8459758fba3ba2cfc1fc8c9e9807305c58183f5180530061ce82d106963002c7cd88d259e106ac46c15f02b6106ac2fc76d283907160e2988caa4b17a4b3f50d98bea5eda25fc6a5097e1b5a851d0a32cc2549489650a3a166436413d90a29f9b1024206832a91a33f34468985eb1ef0cec86058f5866247d2864d0c9066a470ac79c23d261963c60989283080e0ca24edc4810a8e03544ed5869830261a27d8c2391f6163be15596a6b0d300e4122811730d13ed67da805eb1db0eb419458eb8d060a64b73553d8e36035ca9e879eb1d3102422458dd8aaa190abe6c79107ee0c7cbe69492a2fb63742208437088645f2b65c71b09b25b2cb6e58e7a74a10b2addc5ad2b7563969be86212ae1618ebb38856a8eb174cc4397950f7d4e1e2fa81670c661df420c957130c64e1c30d864b0baa14a4a3a58e380c20822c5cc2f707c210b29c6c3cb271955062fa864a8b63215c2d888e7277e16b4aa0578f88265382b72c41d29c155160b3928ea587057404292c29a7f179469f842aa93f2ca4a6480f2a92f0fc4bb3949ea6bb04fcaa251d787f6525a435c44f10d53f56bc79044916f3f5445b50dd8f661c9a862d0452dca3e827ebc68b08f53f26277849f08bd3f1e7b0905507220e748084fb586ca4d727d8c2ab03d93d861c8839520250b3e05686dd04c90b26167903305923dc2167cf61059e0b847ff4f619ec60b2c7b04fad9f5a475c7e3833b065a3f227d6cfad1f62437419b90c29f630cbc19e90c49f5b3eb47d883311f693f1e8eb8fc7066a3f5a8ebc33f06720ccc8eb56c3a06e3dd407f8ee6ad6f5b0cb5b573396ea62e4bb196c3ad860a6c1428ee88993061c26480a4907300bcb9980748ff302bc9b180df0ff220da416c82d107263860fd800504c5637e83098dda0da10d481b58db81b6549e0ab81c0a83317a4a0c4081824e04940d981b7011a0204b6848138ae211b49c184652a4e050c4099802af230f645b154498ae651240d981b70c3e010428756c988065b22a24cca92891068e0ad81912f2204640d181c6b1b33e84c6bd3d920715516aa296e0b1ab60ac84a8695028e17c40c497830e19634e2f88a6b11d25eeac68c1470f115ab683696ad2085633e2198386b19b0d5c19158cb8426087488358979f560ccc8214eab9d56128491644e389c614daa56c015003603caa53c7350e7649f2a37c53f2959502619193d90266062a4a4d46f012e252402692c302ba529c0c483d924ae0514a0457c98e2a625aa37d4a7012e17dcbea946f02ba0c4c08f8cb707b20514c6694daa8df025c2fb818b028a5f54a538949012e0c4ca2f85f72f92632ca3784d109160f64a6d811f319b02ccbe358cba94e025c2fb818b062631dcbc68141023e626c059934caf935f24346868718ed5f2604b831328be4cc4be48e0d18ed5f2604b831328be17dc0c5894916de529c1ec8141023e5f1c36880b32f91529e18981d903ba0f64159494994d607640ed86670cbe025c18994a707021b444518948ae675ccc0f256638bc6598ac4dd32726621a3426856e387a6626ab5dd6bb022101e633d84a100f25b8c22f426184c220cc0fc58c7803e00740099806b18b4ccc15c81eab183056c9f84ba983b22ea499858bf8ea20c92c5ec19902ae0fd40e158b9ad6e0aec5ba58af809200a407e8074b15b19dc34f84a30e721b1a414c67b113e117c4338828b1572a9401f933326620ae432c96c5816609c2777d6c51ddd5fee3cb86372ff562a62d785b509555ec6bd586d6a3eb472cc5791f4ab8b06240c881450b9217340ae95c4aeb70764bd8975ab14718e40cd95fca21307d418f9108a3e7078c8f958a1879e0c7c0f190c2b13f05140db53c1b1324f04bcf58998bc61912c4bc87f277e)))) (q (q (ReplayFast.packedGroup 6 0x6cc1e489fc894b0ba40db83c91ac635246918d5716da324c26c85db08b6120431483e90852215c42c885b10fe21e443a881109f61cb42524091af76062c09b80911ac634dc6a48d231aae12042ed862914865b82048c17301222d545a686b716c102465a98b4b16be082c82093d30ee20244bdb8b1880f30114aa0834f0f8201e408d95890fc501e61a787c100f2340a238d7090bea5de42368783293101e631d834f0f82011403c88c308e214a402a89632fa6056c5a04963ac3a0c6a294c079069e1f044618ce488e304dc0a38d0319ca01545a08cf3033655c4b368c72838b340c06ecce500aa2d0203cc5f5069e1f044b195410a7218ec238857901ba03ac68181c5131a14a40a380788a530d3c3e095410a72340c31d898d12c614a403cc079147233924c8c6d7048e09240c4498d999e015459945298bea0d3c3e095410a72340c4b1804505d24254c0f8acf2d8e11640af81a1083614a43878cdb0d7a56a46424471869e1f042388d02818b17d406249638eae60acc844471869e1f04aa08565008a33fc29c84708f1b4b64a36447185d2293c66d8ceb0d7a1204614815981ae1e32062d095028e2b3c2389905031501160ac80c5008a0d3c3e0888799fe293c17c8c289103572c44147f5949a33f417c8c2681d718dc0cd94e102b6071c07587b101da5fbc9d681ae838b58bc31b8ce100aa2cf4a5b819b29c2056c0e39571193a5b1c3d681c518de0c7c3b0979b1c050566062834f0f8217d4aa096df25aa03740ac87e38fc6340a0bfd2d52dbe17d40a396c731a62b3c0db81a102ba057ca3f817f07b51f8e0b98b4081bb003c4c6899913222654bf586b71325031606e80c50cbe07640ee866d0fc65b7c38182b7129d031606287e28fdb0bdc1868a308fc73a5c022474198a20bd4539451b82aa2da2062c0dd008a0d3c3e085f52a825b7c96a856d02b203120bfd82b2fd6593430792a50e81031606297b7012a1f8cc0c817f16d2047c06781731a66330c6a28d1d191a62f426c84812aaa146a3f1cbc905ee2fd40aa8af88d9b2cac18f8b1882ff0bdc585817318ad031606282f706122ba40b98b80818b0314178809082b318dc0cd94e128761eb4afe40dd808a55042fa82eb06060c0406e896312ca50ec51740dd808a0c0c17580c598a20554583409197760554578408f94e60554509407999ba015459c404580f2645c02240798bea0d3c048804500f21d8404d808f01061f04aa08637035e06dc0cf819b03420f6c062944125d25fd432f866703b60764336931d056e05fc1bf87030aca641cbed87b101ba6424c8a84b5067e42d206ed17722664414600919c818b1d8433792eb155a3f048bb9187047e0ccc85e407981362b3a022c091069e1f042fa8079008a5de40a3982b293256bc0d781b730e661b4338819f03424b141ed964d0d99011603c80912a820d3c3e085f50c76056451e80450ada5edc50899091082283469b8c931a92348c6ab83e909b2120428d888111124afc43096e1067a10a2039c8870851011651e80910ec201e4107954102da18ec2bc8515008a3d8c587990b1e3e3a440558029009201cc3f087e30fea1fb406e80c3018a09cc02a870914e61bdc8dd4841941a1d6c02a8d2c8a535694bef87be808b1d8481a85f51b6e550451e8079069e15e4294959f0a4a05643e0863732122f1c8cb868b0d1a01140ae85d5257228343d881a1108240a2022c0910bea0d3c3e0990900f228f4aa0857915a636dc294959f0a4a599c0ac8045028a5b4457f92b8808b0114a205197812217d41a787c1321201e451e95410af22b4c6db85292b3e1494b3381590c6e11d4367968f02ba2bfc0c494410482011257fc17d2b8a1eb43cb8afe978f28f403c9541069e15e429580910bea40cc3e0990932062b4c6db85292b3e1494b3381590c6e40bc39690310e1238345e3869305624f0c0db81b32b8a05f40d085d50f622bfa5e3d59504a12b4e3b09035155b5d5c4f54a3da5aa55042b48159155a1d84587990b2069056603c8091069e1f042fa95410c6e066ca70815b038e06bcab887b10f5a0644bf7815925aa15a46db982f0c4602d4079415982b6066c0e394e12cce50ec6db81c50af101e6048834f0f8217d4aa086370ade599c03c819b29c2056c0e381af2ae21ec43d68191028a0504bf78db7305e4c6203cd5410ade01e40ac92a5305505660ac8a118ec240d20acd5410aca5b7c508990a80f30244aa0856f0aca5b7c107816d02b205140a3807914232c3c5564a0d96da282e3ad8b6080f31d84274990b1e3e46d4748802900f2469c285847b23761a6485e8299254e63aa0acc0912a8215bcb3385652dbe17d40c595af035e2f1c0ac819f0342644c1918f63161e282c4848a45147a515c18f8761321645da505d197142628345058a11063e2b4a8cbc90d147e291ca2b92e314d92c3e76880fd1cad2bfe81484b5908212d458783e115fd12d61ef83e71601124e8cb919b0e5a4662048c34f0f8202441c2902481230d3c3e085f5012251fc0a2849303d605040ec84b531364d34054827326664c9c0f8902f1da2395c8159031005213e4c288f9da602032a25ac34f0f8217d4048947f028a124c25a9157266219640d998c5034209c225ac34f0f8217d4048947f028a124c9988657028e1d84aa081ad2ae212d46db959f1f3a) (q (ReplayFast.packedGroup 6 0xf8c0cc89989633207447c8819110a035438a9542962b272c95493ce960f1a14230871f8e3e079257fd533035d222e44596e095e3010cb2a4aeda052110c82a4ad3aae21884aad4acf99821752539c37d0efa0dda521d5f90ff657c251ec315012a047a51cc4810a8e147a304c7910f4517f62f185430bfa5b6c43f8885114a23d431f85ff2a5117f62f1876d0c1217f4b0c4a31828e17c49cb4a2fa59e006400f80f28757066c31c858931460eacbb64a138eda5842445c88b10fe2042508d415082e1e5ca3a49fd8aca143a4e5c0d3080a06fa4ddc03b031126aeb5d8642933304fc6af48ed82a223b24cad3f9262d264eb4e8761243526461a780450f892636313853d2d950316062982a92c755fc0c848b7833656440d748b391d229acbf548738a561c9a42cd1150a25210642083f907f62bd2420caed080a2e523d4d7ad137d1e960ef81db06dd1e0e33d98488ef7069c3cb841707851bee35086df05aa6382294c5290aa214ec61d4529985e14fc616451b8eda1e9227dc76d2cc5129610397290ef50da638b986323b508b6343870282f71d6c96540eba5ea1b9c9b6826e81231534439407987d20f8c634404582f60184048954114f201142b280c51a9201e45b680d501ea3dca03cc0612a8201142b28d49018a0d3c6b1817b012252dc0cd94e1270e33240d787b318ae324c9ec8719063e47a2022c5f500c20d3c6b1817b012201e402282e92a8208b45b694b719920f2c075422d94f20da466483cb04590da669b8d6303420da438496c717f61d841bac6f721190da63cb81a1037229e431b95b718ae051c06987611ee63724c47417b812201141a787c10a5205ec2fa875730560d3cc81806100f201141748cc907960da450680eb82b64b3c06794e107ba34dc4f48c5701d613ec6a4436980f201843ab982b19920f2c048990b045b06649f08c5682f702443ab982b3216018403c804505d20d3c3e095410aca05ec5068369034208b41e58cc886d32c543ab982b32160ba4294822d99920f8c0cc8c3d2f3105f6833872d20d105eeaa085650ade17d40308757305627ac048834f320601143e08637296e066ca70815b259e4e1c0d787b30f621eb418c831b27b2051442081b311660aac0bd822d00ba05f42ea422d93d64eb4270862302fb05f46fe83351ba905f60be83351bae1cb46ec417d9c021cb46ff417b802e0074079406188e21294030819b018a60ac506817a818b55042b785f50ec202840a380c50ce252620bdc5f500f211c41a795410f82011404884a50ade14a4030819b02fe18840be81ad1322421c0bd851a82fb06dc0a2817d0dae522c420417d82fa2da20bfc3cb165d05f6918817b8d7a2d32030c5f5069e55043e0804500f2024423884a50ade1594294817f035e05040a3876102f6186430e87a90f5a4acca708a0d29c206bc0a3814506320c6c07a8273041e06cc15588b305425dd428980bb08f63f5c0be865f0f064ae49d6806106f212d49278375223d05ee2fa834f2a821f040228091094a15940d781470ec201e4238856f0a5205fc17481b3079205ecc818a0d29c24e1c1ee959d0ee210a442d889d28261d6c68b417b835e051431b95fd0636210418c81b3054222cc155820f04e61e0c0bd837f045a4f641b494e101ea12d484c924f06eb3e348ac869f0dba22da1b4c6370f661ec4c7c83690c4660bc27080f286d338cc6cf8ddb1bd238dc36e872d0df505ee0d781450c6e57f418d8841063206cc155814102f60644041822f10b21df41bb83752fae0da41948663320d216631b885931f203cc2708e170c452166a7084b523f905ee0ae815f02f66234b1f82529083534c123824903225714270957e8f07458c7a890ed24e602b434180331de22b6406547698dba02b4065931304c514a6c0c83188a03077c0ee83c682fb05140be817b257655fa252c47102fe1294a5b8b54894b11c40bf809100f20114174834f0bea55045aa89bb195e53840ad938701d60f2c1ee8c7b0af210a43b897cf10b65e5c696447182aa01e20bfc079008a05fc0a385f509d24254aa0982b0d2a5e0c0c5815f02b61d5c31d805505d211c40d781b703420f2425a8769169a1af45b443458b160ca20bfd54102fe15a41a7863b00aa17d41a280eb169a2d8435b8b68868b278c4d586b7139505fe1a7863b00aa13a40488079008a0ba43e095410af205fc1a283490ee21294be98e6116c234f4a5b94e1259e32ec1ee8c45019e0f2c27dc0732f6512963b8834909d215e410597d3026e354c31492ca868b18ec02a8345191e4eac5b443458c7601541a28b61275632021a2c34f0f82011403c809102fe13a4aa085790c7601542ee86290eb60d140cd92cf2ae2304c0678c7d2fa62e84bd9434592c62c720bfc63b00aa056c0af8b1d02b618ec02a8b6916c21dc40ad814f0c5228545ae84d92ce2507409b88d911b6212443c929f0a022cbcadb8afa812301e402295410a720d3c3e085f50c76046c08e96df25aa15b4ac48091029e057c0bf84a502e60d140b98b6902e62d840b98b4d108228e21a2cb45169e2d445a98b130bce1af4240862d0b020d12252c5f5069e1f040bf95410a72011403c811d2dbe4b542b6811b2b1202442528d3682ff4b54b6f85f52ef25fac007817e894b057c0ae82e9094a04dc0a289eb1a4627a46ab92c52dc2) (ReplayFast.packedGroup 6 0x253c44088b715f52206212817317f521e64c885f527521f045ff8bf717f61db443c8a23140e157c35e863b2a82193457d805517ca15945f58b191102524243ccbf72dbe2f945fd8a070d6e2fbc38698950ada2ffcae88bea8fef2fcc2f198d117de1d6cb1c943881bf2bec5f980df2cba05ca06fc0df151d1f460a8928c8c57287c5e640dfa91a2fbc57d8a8f0c562f5c0a880df144518ae5118afb0fa22fcc31585390aae15742a58be517ba2fac23293e48c571f443158bf28fa32a3cc4a8a070e1a2ffc036853917ee290c5e4462b951e17ac32288a927f258e4b2c460b890214ec17b871918ca543c9fb453da76a2f5227ecbff2bf22f22178c54d14410706b8a9403140e2fac55f8be4832f4efc43f87150a9a5e4a015c151144600ac51188a5140e2fcc9458bf6800f001c5eb942917f5037e7ed8bc8800f001c034d65d17a9001e0038bf317f617ac0a8819929d626645ff989517dd001e0a896a90bca53cc427941102ee2fec09b813f02720dac5f78bff01be2f5c0348b7500e2001c6238bdc81bf1794a08813702a218acc05842b17aa0f24a6840698f122f54a0b8bcd06f6103c823402babda2f22003c5e502a253cc0bb9411005604dc3158951129a01ac038806917ba4e0c5f28627305222944538a5f10f206f40e097390c16065c5ea87d1000e1e243fb87ef17ae030c21784fd05e214f406f4a8d90c22f5c17a8a8d15f60fb42174a8d97ae253c97983c90861287e6318bc8940f2a340228bff151a2f745038bd717d25eac96a8a1f1c062bea50fd5410a722fdc5118a2117d5281e5f495410a725eac96a834f118618ec57c8a07143e2bec57e8af7163226c45e7805517a52bde57b8bde95fb011457e8be6943f538421b8b62940f18ec50f864d140d2fa60d08be123aa2f5a5f0c425132128861f88520943f287c02a8a2095f318ec5fa8be100aa193457c4afd808a18ec5fe864d00aa2bf257bc63b17d2193402a8af69c07066c1ed81b28a431c5458c80d50a412f8e1f58b51085d2a365ee8a8f17ee2a3496a88c30e122f8c50f8bd71c060bdc5e44e03ac6a3d3a5f1c8c30be65eac96a8be517c62f5c1868beb1c062f3471b8afb09522fea71bcbeb27562ffc39383193035380e186864b0a7210bc42b885b29fe2bec0cd8bfb27f2054ca5c4be391862f945eb86330c760f745f18bff17f6015457d819b2756621c0e48bcd0b92174c1ef8bd50f2e5e54ada4be387de2f225e5d4450f452a365ee8e03092e230c9e58e3717c62f2c5468be702a6619cb148bce9c6f380c24b85f325aa5eac325853917fe288c5fd8beb0eda619c26c8bd50f2254f45e44e0395f6230c5f2863b00aa2fea700c41930b137f606a854709020544a97941890d70544069886b038537a62a395609bb7593463f4dc9a65e573203dc5db08b614ec240807a8327064c1e34c8d863e472a425c84310952eee81c942120892aae331877f06520dca435ca672c1920a620384488ffb01b424080d70a8e044ca43851e8f9f444c10f90fe8f070ffcc6d47738ae21442301c071293516e6555834c8b07010423b451d82a65202275c0d52b0643aa228d39b02e90c96035819920c90c862ef8b4485b301b49ae425d97fe106457d413bad3a0132095c3a7064904466e48c8d050e3b2c0888c8d050e375476d41119b9204ec0888c8d050e3b7c64682870dea09ccc798bba8223376c646828704f6372408884a11d963b44c778e3e82233234143827b1da204446ed8c8d04ba0a1c139812b03d663bc0f680091c7e195c1048ecd05af086c414412b850e09cc0958ed9086a0c5a095c2d105b20b5c7668ee32de23aea088cc8d050e3724088802f1d9604ac143823b1c7d04ae143827b1da104466e48c8d04f60a1c0888ed11d961a7c0954111991a0a1c13d8ed102223234143812b04bb372409dcc8d050e3b2a095c2271d990446107811110523234143827b1b9204aa088c20f191a0a1c36e827b03aa372412e82d305aa0b44088812b9c7e3b4411d8eca82231a04227804b0ffa22e445d88bd265219543e788670fce5c1c2c18fc90f06118403b807502a60c843b986f709d6177c09d81110ff61ffc43f812b0a3a180c22885b88ffb012c340844f0d921b1cc5686f70f0621ac432886d0ed64ca43e787e92e0e01dc03a8153064204441a8884d0ff9376e37a8c8490531a7c250802f0d0220a444f86f72ded376613981ea9bab09cc9634c8d9b923fa46ec8c8d1bb237247f482731baa63cc80c4dd59b923fa413993891baa39546e48fe904e64be480a8f9b1d9e6144432932903d6003499581ed203e196c8078337201a0c9c1a483591ffa07f6025869f043607f26ecc6f5178d375637a8dd5178d375e139803b03d537566e48fe904e65a9a6e4c28105323b3a642cc851dae3b3c1428ee09a8b09140c0838c9a6700ec85c4d1d9f664bac0d74cdd99ba3fa414a901099bb0a0c13f8ff0999f420c250907299374064141905a991b08e48074c85990a406c141905c990b0a6c143901098df31bc76782751d9531be14582791fd1314613b8ece987b2f1c615c2730e11309e24a809e978f2eec5e38293050e402a5e3d01b04f240c25ddced11dc209ec7674ba182a217ac35e855f00da30aca0c4b5f80da157c35e842f10b621d49fc8b53b15250625a8c15319352d3e0a994a0968b))) (q (ReplayFast.packedGroup 6 0xeac1ee854f18390eae2068c128683102460e881102b6103420883dd068230546088957259e612c9fe864d019e302460285fd18190d06408852908220f744258c590eea1e4443986250bb20d041d59618868325a41c09591068121ce3268c4a9097104462d94c50a5120462948409081a10444b7895512b253144b34529946231121a0ccb706810eae40885290756257c4b088b6875720440ad83aa9023056cc25452982b6510cb6f852918690eaea2183ab185a156c61d43aba886150c2a48c2e8683102400383ab0682077c0ec893d12b262840ec81df086647ca1d5c411000e1974008893f03de0eac204895b004619bc7e698a0868322dc0cd840907ba001c408877510e652fc60e8a99170631141e7831f08fe078c09f884b068121ce2048c1d0692066c204800703d62d8c2198b83063e078c86093d9035d20462088c5a8fef0934b0b82568ef7199410692e68c570bdc5e5454fa7fe524a29ec8f5110a204227ec6bd27390dc60a9806d0bd226540bb4307861a0fac0cb946684bb1dc418694130fba58220e0c1511fb5037e24085450e2a575ca9d406980da1af42af941311c2238c96b937716a500ae4399090800f01a4547802b17fe2fec3b6800717aa1c4c57d80df17ae07049e58bcc800f00ac5ff81c1179a4ed457d960700d22a3c0e08bcd276a2bec015800717fd037e5fd802b17fe01a454780df28522bea06fc1c1179a14f45fd854f00572f243ce802b17e607045e6825d01be2f5c20783710f822f541fc906c84bb07045e68afb04ba551206fcbfb00d22a3c21281511fb60c1a015c63b00d22fec0158afb01be13f45ea402b83822f3429e802b17ae2fec0e08bcd2756153e41e8bfe89fb00ac5eb8069151e52d4183c173144500ae31d81c1179a01a49e5802b17aa037c5fd402b80d22a3c0e08bcd27962bec2f2830717fe103c27e8bdd17ee00ac2a78beb0a9218ac322454f80d22a3c4a9894f0ad62f241fc8c9120c6297c2aa88a50ef500ae0348a8f0a9e00aa3bdd29117ca204c5f7462b914a297c6488bc889fb07045e693cb15f613f42a7c3f9179113f60348a8f0bca5ce452f88a5287a2fda183c1c1179a4f2c57d8069151e0544a758bfa83832fec0348a8f060e2fcc2f281c115f6037c5ea81992b020fd4ade93f3102e297ca7980d90eae04dc44e88a5090a2fbc98185850c8a128c5ee430783822bec0348a8f02a6153c5038bfb02e61dc4a598b75060e013482987c117fe2fdca129434860f2fec0e08afb0a9e05cc0348a8f0bda62543e88bfe838301a41838bf3069207041c38a8f17f617ac3b88153140e153c6df8dbb09fa5c5446c942f17d507060348a8f060e2fcc0a98bfb0ee254fc5f785ed2942220c24b8a0717fe2fdc0e0960514450c1e3fb8069151e054c0cd830707ba07242e185e517f62fdc456877b17de18ac32243078fee01a4547830717ae17945fb877b0c8a2294424847f30ce2f523bdc5610aaa15242ad8a2317ca2faca068bdc860f0c1c21280690c760d243e392dc860f01a4547819b0c721fdc1838bfb115a2d44c088bef25460f242c38bd50ef61e5c8c547f78ee22fea315d4a11151153e0348a8f17f6288c503960517ed13f65fd877128262fda23fc153253901a60348bcd10f22fcc23f85d9252222a444e95ab17f501a643c8bf30a9e2f5c27e8afb17f601a4315841304ba4f045ea406990f22fcc0348a230ac22fda315c4fd29c22bea2a7c4fd27962bea27ec47f10f22fcc0348a232522229452f862b10f2153c5ea84fd0fee2fea27ec47f10f22fcc0348a23252222c445284fd151a2f222a7c47f10f22fcc0348a23252223a4452447f80d2288c43c8bf317de161c2f8888115f625345f2855730fa229452f887f12a22f542a78beb2fba035426c987108fe63445eb933f07e22f34acf8bfe8a9f21e45f980691446220457d894d17ca61f44528bef0a9e2f742f8858714422ffca128bcd02be52ec3bc85f1028e5262510c0691446220457d887917e625345f2987d114a297c5f785f10a9e2f7424385872b3e18aa4a8c87917e601a4511888115f625345f2987d114a21fc52f85570c4e2fbc2a78bdd0be2161c0cc93992b02558c5ff8bcd17d6121cacf494d97de153c4ba8bdc91d3297cb004881895a2fba2a7c069144621e45f996cf30561d5c4548875113a21e45f985e10a9e2fecc158757028e60eca298bcc8a9f2fec0348a2310f22fcc2ae85e1280e60ec5ba837f179912b60cd96c6860f0f9c5e4406991022f5c0348bcd060e4e9c5f7430791022f5c0348bcd06fa21e45f9895117ba17841838be50a9e116ca8a96f9026e2fec45481892b2621d403284ad16e90c1e2c7888117ae01a45e6837d12a22f7443c8bf317f60c1c0c48137028a5dcc9bf95d4860f21e45f98953129e01f404a808916ea51045fb81370b4101a65fd834912a2253457d888117ae254c4a7806917de6344459982b11d22f54c4f98bf060e0fd418f84410866477a034d2e300d125464a8813711022f5c2fb809713322f3443c8bf3129e29ac5f78bfb143f1d6c3b8968293330df4ad94951812e253457d888117ae253c0c4837d17f62f3453581b717de0f549718bd4929b056c4408bd7129a4fc45ff494d91022f5cbd18bd502b62f241fd887917e6254c4a792cf27fa612c0678bdd17d617f45fd488192a6) (q (ReplayFast.packedGroup 6 0x114c0088019086602742e8857d0a1a2954238924324ce47841c8978907b248ba238c5992a0a251a219c17d072e1134208838f004619bc9e5832b0cd6007c1388432889b19ac32e97910e0910ce0be97752f1a5e2489d8441209d0eae3e19052872f18e41c7819b12d10e2e0be838f0b864fc40cd896e86a70e3c011866f02fa4f2c195863908a6004432e909529c2056c4b3841124ae45340268433030a4cc43b18fac82fb0d4c4f588731342270c0be838b01f60e5c0dc80d52fb2207447c979f07561e9cb3289de87570354bec881d11f25e7c4618055136e34e418684712bc624521cbc38b01f605f44a88936871705f41a989eb10e6270c3358665089a0e5c1c5892b27561c844ef87cb07550e2ebbe895111f505f61a989eb10e626844e1817d07160e5e02a8397120a26544da4397aefa24321c5c38b1b5a323a1c5c0d52fb2297c42b830d2c1226020bec98106a627ac43989a10ee20f7c1cb80fb02fa24b40cd8967123217ac0a98529277505f64d0887313d60d4c1cb80fb07be270c1838483061a216c44e93f9090a27742f993a912ce230ca4298a30cd619743d587ad0e06411c814817d17da0e2a242c45308aa24ac49d85f3008a24442c2891b09090e5e1cb890c889b241cbbe89d2872f5df44ee435393d626844e185e311c20d4c2a5839712ce191445288b110c21134487892d11f6120e186842e889b297c1f195812fba23fa1cbc54b125226021a9c8e113d6178c4d08873138603ec4ca878b06a66264c278549136d0d4e24a8353148627321a9c44d123e260431285811162218445493f9113a229442485e30c5a1dc41ef858502a61214b3f8895278e10bc1a983510446120c1cb84db1ced1e2e4ca85e308a6425404b88b71e121ad448988a9113a1e143c5875b0ee225e2489d6972df226ca487c0110046007c00c83dd07be538449148e193d621cc4d089c3122e17dcbae88e10bc6152c32293c11162279c487830d12265f4449d4917922e247c4f585e31342270c2a58645114a297c9e093d51241152e2a58549120d24864f289eb0bc626844e185490c8a22c44308953124226844f585e31386152432288b110c2254c9d58970922f270c4d089eb107a05cc2f1863b122e152432288b110c224bc9d5892112a70f849e8492f922e270c33586650e421f2c73e9090922f24b49d589e691c317dcbdb97d48f4f21cc3d385ef138a268448b89eb0bd62d1449547a7934224144f589c3003e00643d389df0c6e1df447097ef125603c41f180d51eca0d847b447a78eda1e9c4b0492987be1dc42f18645114a22a4424889d27f260ec48f81532c6659fa48dc0652a8d244ea7083dd28c903661ef80d8921324ac02a89b490e727ac337865d10e61f3448489e50eba522c4d686bd155a49e2484c9e513d62424bbd891e921327745c889ac84bf054c12f48738c660e3c2c489c910e623de0cd976c90e7272431d89a1138621cc49689e113ce5e7c02a88f7136e4e4cab489192dbe26c44834873939226844e18873135227b449784810a8a254c38a88f511ee22149c9851f157e55a406a89b912365b7c48448738cd619944e48721291626844e18913124e24ec2a286bd2f3e1c54bfb88f311ea49a44948875110a233c2b9887311f5244e4d0866b0cca2724390948b1386244c0b989c3003e006407886bd210a3db438a80d5121d244e31d8055135e268cbcf88f511ee22149c9956912265b7caa089030a7252424e4c9ad134227244ed8a8d13d5276e0228a2331460044011814d2fbd272600f80191392628c07992cf310e170c3d693a8939301144e18a231392247c49b890d27aa20643ff815103320f8c2a3806d01aa276cbfe956102261cd44f04a8d82e624da543c2791dcd29ae8aa919504f648e2192c5eb0649290e2f79778945f5e8465e977e933706644cd4a238bda5de2439c54d0bce1af42408872944341547b0903c934b0664aec493f927e3f1419a8fae932b114c22b976e92df18e44b4c5892ed9259e0ad8a2e92bf47d4c7b90c892b706b43114957903a23e440c88850e2a0ff4c00851e92ab0c24214495387ca1e8a4a8c167145d1e8e3c887150f4503660cc80d88a1b114c22b850c929f18e40d395fc929b034c723493f9f8a3f4419990d0927b090cc4548e9aec65ada470c63902ce5fba45bc5392ebe2692456c3e3198d2206155932a8c9b0a2c79645dba6464f7a27ec6972fd9103636e8d0e8683176c27e8341081210342088c53183a313462d8a331826524c47b93db251628c454c45db98a6104462d8341081210341ee85db183a28cc6098c450f221dd42ec96488bb713f4626452399363b7a27ec40d08220f742ed8c5718b6304ca9588f3113a13f42918c4489fb0f742ed8c5709fa17cc629841118b654ac479840d1826193461a88910e1a5a742b4843b187e2204a378a990b6a5282440c70d0be618e40ad9587096e12f4879934489fb13f4619464d89fa230c61944fd882213f462c841109fa22043268a9a9103103420884fd182a31541a09605146921e624095c690e7563ca4444fd8bb60f743c88c5718a6179c27e45db88123072228c5db08a25b82425c0ff1c7d20467898eed04ea3c122fed49f035d160e2c181ae8a9f153c543806d16f5153e035806f152914a6424847e87571c54848434186822a642088c5b0812) (ReplayFast.packedGroup 6 0x391a082ce57020a3d8a56dd02d1cc6042476e4ad58cfa08847784acb8dbe0b5413143b7815a084c13f83b68d6300a435846eb8dd61442564c1111dc2406c13f8ff686c30d842ea4a9b8d260ac4942449b95aa126c2ec85df15b92a3e912915505a24472546cfc7207529ce91291d9073a455252ac99f0e05290ec1a96c0940330048044355a6760d524ffd25523fa110491149f9827e1d6c7e849ed8d161a249ee49e78bc617646ab49e196d2157c5a649df991e158451f49db87f221aa4e9c5f129311e863d0870893930f9c60e49c590a2215a1a2c58d0689270e2b294c693731e441f2842b276256ec42f49b78c3606ba4dac2a9117d0b2e5c2840315d107e616581f89367189426149b19b5638cc2c88e26935f185c2c3958d261e12ec288458983ba162c2c486e70d2619ca4d4c2a507525aaa127c24f0a522dd24d3d3572e5d1a8629590dc8ca7194c68741f98d4207e2162c2c52e05268e2c585872d29265e0c8814c932b186c0d941f1848207c24c6c49501491d8e2c585870d121d8a4c1c61b036925e6370872492ef162c2c683a7065111de30b85871d8611da4b8c7b30f8925be2dd985692d309dc79c496792ce25a478182851e2925a614d82872259259e78d91310506464a4b2d06b220609e48a24961a0d6460a4afc95f05160a4c13c90a892bf257c77b82751e19257e13d828d1dd12576988929327b9254e347987692a3195c32c8722929f15742b08d0a928f161c31149458032007c0774943928615642aa8a569287294c2b08d0889df13bc7a2925909e64982277c4ef24da13c47ac44ef89de13e47a64941838230c2437c41b10de1082497c92f219247d249dc015003603ba497d8f512bd24ae391938126c924a6956841a876f1b7c16a83b692471b7c16a80ad076f5bfc4198262876b0edc1da49218ef24d3a408c811124242c413c90a092430a2c13f912a920f31bcc864901975e034cabe436987e20da247ec8fd132e257417c890091fb23f44b282f5120d23f617b830d11f91fe625084608b630fc42d842db85b61fe248dc4b5180521ce2a88872923317a4a7642c3806e0b0a48bc2a52e8501ee314807a813b17a404e4915806e2c1a489c15f14e5243e1ea98e890271a047e4478b932a204a342c01f0f15118e3428462815f09ec0574905854e4ce2095c3570255132612584c8846b08d4b9d48ff8e9a539a47dd20b00c123e6bb880608a5f185c29748f7855247fa05cc0b92a692386a578060916f179c9eb48958f4a4c82303c62f0c0d14662f4851891231854b9e488d8dda2df2439c5dd29dd16562ee8594900b14fca3c47cf84965f9a3e5c5e729ad1eb62f294108f4f27e4500479f835660ca3c7c6292c251e2e00e95de8f031784a1e472b8bca520a361c3f11719118e01b84628ba31e7ca0d8a388b970c34446842d0b5e5a322ccc30d1a9a10bc300885f27b6588a0a4c15b029203921d7c0ad1f390b0e34293f503c902be16180af2e5d04d61d7813525f9161614682931d95152e199833721f1151e86682931dd914a62a385293111151e3e790968a53084410a91808a4318e431185c90391146eb588fb689b72b2c4ff8adb0ab22b2226ac1dd0016007c05984d4834b5e940d244858d065ba2238d08b0397072c39887352105072e818872d205d06960e581a504d111360b38e6e87170e2c80382c51ff90e2e16582bf20390c5632d94c282e350542e993ec80c30184b2e838a813b151c0b84061934201840aa89ea80c302744c4831513ba24dc9da893700c211342e181a70022008cbbc92d0889b24dca0a89eb126e18e48a685ed0be6175c03089c325420f74316891f139a26044b68891135a27c42c081530e36120440288f30a35018649b863902b6018422684710bea4ed48a64471862a2772226c937296e018649b831513d602744c180610cca056c31c85f52fde19bc3c0864b0336056c31c85f52fde007c00c81c9038e0d8c07981192b0d102644188f301bd0c5649b8315013a262420485cb0c7627ac22695ad2eae11c44e1866b0cca5564395909b250111c63358665194e1f0a226d4050b865de21c5c09d13110c5604e89371312113431d89c30cd619bc332865d129e1e3c23889a12e9e0fbc1c5831488e327c4226c63b282a174c3e695588867153429044118d8252221cbc45308ae15cc287438b8cd61974bba98190e09027604e89ea86a71e44aa4413b887e414a04ec9e5138604ec2a4809d06a662644528a5f123e3244335866f0cca1974ba7413b827627720bec17d0d7a1b0c4a2417d934e1afc4a1413b82fa02741a9813b0f8227c43b68713123d04ee2298011003241dcb1e948b20a6422409d80a31cda12844d64353813a05f422986650cba42541a9925707021b44bea95ad071618ec2fa9403155a63ec843438b88a642540be835324ae0e04bea837d013a270c4ee89cd25c6323c4a089770a92540a1a9c09d0372270c00f801901e2114c84a95ad155a243406a8f72862b27744de898d13e102760be838f0b1202743198937092e23da04ec93702fa007c00c93cb06a60e2c1cb84112ef2621c04e804d0866111c18a80f2886719bc32e875d071e008c195801107b24c54bdc893e813b05f41cb93f10ba6104404e96450f79027632e86650da205f41cb844d08224fc41c5838f004619bc9e5832b084a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51aa235c71705ee525a208c3cb03324f821a9c2bd0566267cc40420986ce0d946e441498bda4a944f68af680fb1c342b69895195211ac1a98d231ad2358c69b8d4900fa2b8c2f4814919261dd430341499ac662546b48ca91a6e1c342b68d4908d6348c55f888511ea05245b693b51992553c62b41498e1a14e42358d231ac615b46a498951ad232a469b8abf110621d457181491782221447a8209304e3322104c3fd0f4505262f48071082101f61a98d63312a35a46548d370e1a15b46a4846b1a46068c47c969d0bda161c319814916da5b24649837d2f3a057c4cc97b712ba01f408e921317822f341048528946328c46a5871918b528c638b972c86a711ac2f698950e1a14e42b683532cba3052303c1530c0d1c7eb26895d308259aa1a9d8950e1a15b429c8ca908d60d4c6b38d1f1a6a351c3b6879109021364ab2871b18a50d4e65498950e1a15b42f6863b06a630b469c871f15ce28c4617c05516e11c7ec4a8ca90bda1c342b68353185a34e431d80550e3e2dc2616c6bd0bce14e45518c2c86a71c342b68539312a32a4235863b1a4a3434688871506a61364bd788f50b6a2214b148fa318f2033cb6680551699068e32f898515ed05260a4843b034530b620491d7187d30566668cad198a32cc551840897fb17b4c36899f15ed1c7e38f819b03664f2c1e483d9182a325462c8d6517fa0fcc177917c982b001c64b8c5b02a60c7c1f9825b282e50dc1cf471fb0ce3332231c71f08c5304632f86710ebe07640ef8fac981b3a7c10d911698133ef48c3833722d9300e03086352bf930068e090f9043a3ae25fdcbfb23992ffe849833f1f552fee869833524352fdeb91971f023d2fd6025869f23c52fce8978f19050646425f7c279051e453a5f6cbed22420b0487e4bed857e0b1c8ad4bebad0e2fac8f8919497d7590413b90be8a67115422b853300c12fa68518be917d609dc14890a897d742ec142909e97d3428cb3082972fe52f9eb2781ee92d325a46f98d8b050637924b4c9691bce0a3c6c3496984f209dc6ca496792ce2f9c5f4827912d12fa65f39151051e3c325f3c291052609ec783477f8cc61dfcc024be5a2da430414691c697bf0c14c11495f8222413a17fc1e305fe42c2044c1eb271202222c2c95f0b0a3fdc1458ee092bf3faca1f8ed090d3257c4344bdd8bc618fa5ebc2791f792e1e7dc9147066e44da0f9c26b04d219640f94965970e618498a496192ca25825eacddb27b92f4e13a828b1e212eee5dd90be90d321a45e98299321d2f4e77582811e05269e05689a731d52f3eb9f8d831bde0a3470a4bcd8d5e5a3c2944bc3a1623ef4199916c977744d413f8f20977346f414c8f2097673bf485f8279215d2e961498dec8a8f151c8584b95852643325c5d21b1fa60cfc8694b878cb2196ca71826e970b0c7c8ef4b7984f23b223c7c4d90f1d2dde17496af051a0a2c7ac4b158056111a3ddc7bb137f0f4cb2d47bb800e102c58a906716ee24145bb840b162a419c13990131db209e41418aed137e5a843dd4b7788163fcc76c828b052a40a45bb9054962b102c58a902916f2415414d8ed896f3102c5bbc44320d92c561498ed89227103c48941bf87f206fa57ad001209a08547f74aaba7d21b5a49dc36f0d5a24ea198c61930c90b2e06b97b2801b0cc457a8aab218a00349aa402b859600ac21a965a95eb0cc4c7896510cb6516c510402b859610d40158aeb861e2102546d69d069e0532226c1990899210619888411442231c546484190820cc6822903917760cbc1988fa125264142555d0c530822a3216fc3bd26a60f0a165c2df0886596c1654a8da08a3fbc19c8fa094434114ad89050943b187c838493b840e08243be980c90831ea486292fd001a61023d4c03f1f66196c99844a594423f1c5468393201911363c88b1485970c3c015844d172612941658b8307f22bca252cb8907e62e0a226c02b208d06fe0698199037e4f34c4c42df80560f6422442cba77a059c0e6844d15564cb2015c44500565a74575843f061e0d3cb5a82cb17062f141fd840515e64ed45c942cb85be53e2015caeb0872111421f8313061e00ac1be906110825e8c1658797094a40245c182d105ba40847ba829f12763fec3d48bcc908321045c38b7716f20fdc5c24841aa5a410c1c88b9280570c3c1c4830f15d62f3c5c58313087e111421c802b10821df43dc82df8c4206ca015c2df059637346e78b95177e2bd45458bb9143a2f0c06981510ac252347ba8919176600ac5d2932d06ca17bca664b95880a2bca5c5c30f17050b7ea2883888057402484082df00552e1e5c383fb07e62e2a5c3cb8708022e525e7c30f27960e225e6c32d20852bae22298ba85972bac1658b76811302240c4461d8c3a1ed429b4bcb8f8a193a5e4c0e5175f066ca5f4b8d8bfe42925bec15b03152dee452987c96eb0d04a6f4873a0ea21ca5a2c5650c9d2c6e3cb83c690d3257c85d913104fe3c6a37ec681020e21a437e407980f22c6c1ef8b2c963363647f7833520a12c1e13695e704d606ac31143bf877e62d248dc4b512362c1c1f983ff16412c1e62e8b108f3f09ac3cf826c95fb461c858833522d92bee0cc83e311ce10aa57cc75102552bdebbf939f2a212ba658b817695bb110481b41078d0200d422f4105820a398c7b58103205904160828107021e) (ReplayFast.packedGroup 6 0x173e2e985ce890b121402597348207040c8135019892a15fa80ad32929d1350e3518d429ecf3b5c07e8f6691d7014c4755013800207ea0f6c04b1fe107ae0f681eb0cb2593a50cd65b14314036c0c8a19a2ae1ca24a1c55f1285153e2a78a1913e93aa6754922909463a92754c49d093e3aa2803d389036d40064808b0a8ddb1bb4ab64ffd815603f433c4ff389f23e72135c27304d5184630895b704e12b3e1da888c896f18e456740cd99824b3a064c4b7098a1752001c0c9000603327f8c02900e9392e0868e628207040c72080ff1c95040e08181091d793fa631a8525076a5b127edc19d029939ce1a7963d01491bee41886fa84473f6c739822321ad3f6e10f821d1d5115e624a857888f3125423c40ef81f603ba7d5c27f1f552b667d58ad903c93f5e56c96e89fa73eac56c96e69f5700cc9a540cb815a3eac0654877898e21da416c6dd057e586c4164fd183023cd27e6c2292de12b56016971915a90d9e1b385d494a7294c4a7c557129d3f2615f869f0d8e21544164fc78e5a5c027e2c23b264d34ce34982ad1a65298e0558a629f83576c0664a638202298a7cec0351f3a117a7dec273308921de351824310ed29666f982b294a7294c2aa8a589f7306040db4a63893a13c433d96ea8cf319dc27c867894a7298c2ad8a529d5702acb8e4d438a563662627c65928b50c76139831c98733aac91946ef8dde5b12530c55114c129265248717187129266a18719189d28ae0a88055284634e250cca2b00e22862507ca0f2e4a034c06d8a48941f283c59b80d7160527ee501805513f53ede20184329be71b9c680c6f126da09c25b5d37b0c452cae35f802a915b2cac7db88ad1a012cf66f98ae696572cf45b583e516553ede1f883fd19393ebe1fe83f119413eb637893369f574c4c16249e193c22852576c30507fa2bb27d1c65b26d13e6e377879a9f1b407c81a82791dc93e2e1458ff09b7741746dd8ff09ee709cc18c4f65933e376a7b0c2931da93c2610b909c98731c5461c4b9585162e5217ec2731e11078e0f182fd1fd53d465348f0514b93d3e5a68f0516b93ce657086f715993c56b1d8ae29e2733fc37b8ce49e1b436c79d827f22a53c26777816b133e4c2a783d33105793a7eb39904490e721ccb704d4f8f8611222d2c5f11d3e16923ebc4030fad33a62fa899900ca5e7409b8a792dbe4b5486c8d371a46358c6a78bc0984b0f4c203844698431b047324a2d80d216dc960478d8f1a1c5c38a8c208f1b309467445d1888a41822a0c78d145912ae38d854101ae5f0a204c6bd0bce157c3b685d10812120406f8875020612aa782c76d0d7a572c2044f038eb635a277bc43b087a45ea775c30328e139867308b1c9dd309e476b4abd8b0e62dcbf485d4955727b436849558eae2aaa06fc6bd01bd0db61b682528fbb523c3ee8954919352a4c1d48b78a9a1af40ac48198ee21e1e55e878689b3136440c47f5916e216a06fc7150e8e232443f93bf01bd1d063a087f4830706040c14add887e2b724d3c281134d1fe633d87f89db7046c89c43c78f2e0f1a56ac02d15a9041e27c8106902700bc409468580b660da308c0130d0914be308852e92af046ca2348918f22255a11bc237242512a60b684a88307060c4484b5f861a2d7a0bdc13f02f53b367668b5c9d9f2b443058a989d9b182c5854b0f974232b2425d625161e040c4254ebb884a0e1c8224e9f8ea2274a442cae7289a2ac226cc88509b1289e1ef83e7144d39f6067852c9cef4e0c5a64e6187ce2c2a723c9ed247938dec098c1c945f1cc49284a11a58e28ba29dcb4f10b661aa0d3c1a71421136626c853a9c2b348c9c18d369863115422b8c309c070c4408f4a35861a28d26f9d80b199937be0358e5a9bdb63f4585459987d2166244cc5e10c8114ee29d88989937326c003462b8c5628ca6f3d72b18a51ba69bd86e88a7b1c6c29e96dc9bcb161c4cf93249bb74c8c3824dc98e2a222a315c7910c5536fe1f783e516010dce1d483ad06e536ee14c8ed69a9b4d9c9c58d4c9b2b00e43fb4d8b94ea2da462980d31ace351c39380f50e363e2a357c5d50d5e638a51ac2f71469361e15d85130a2215bc9874d8385ee639a315c71707de18aa6a7c6c11a9d1fb637b8d368e831fb43a047678a8a1d9a58bcb172cfd1ef63be84190f9a1ef21e3c417034e0f1a392c6630e4935568e1910f069647ba392c6690e49353617b83e70859202e405967e81db574c07680249a770e1c4b04d0ba652227a569d4150b86500a302c62d0ee21af42a294130902236412f887f0c09056624081588a6310640b3877d0c6e15bcab88ad3039a186c310853126fa191c2ea4d098b66557a653c7950e4e49f2621c15d0321276e0cc89da986f1cec83c47958f2a310c69d8717186d326e37b8d528f2b1e546aa41158ffe0452621c71b0e2a310a64ac6670cda1c922e8c7150ba1056617c815898df1af4b1b4c5d8abe620a4aec5e312b92716c10842b0c0217fc4e24c59abd6572262ac5612f792746bb588a52b9216bc2d69460938b27141d149cf93a2273c0124c4b82124092623c7911ab130ee63193cd2b911d9e06d876693570c144d54c318a6e0182616c0a51d412f361f585e508562f349d74c15880a1c5cbb34bcd8bfe4e924aed5c911eb4f1424147a3a82a174caac4607a35212847494529861a)) (q (ReplayFast.packedGroup 6 0x323cc8189ff23961b341fa8403198d1dae0c483d50bea06440ae8141028a0f643b59403023e629c003896101665d123b5c189028e17d41ea899928120f641e4800717be422a388d9092ae5093ec11824f1cb51ae62af86bd00da1f6ca09424d8d6a5d2c5bf40f784ae093425d86a901ed14ee55a88b71525093e182824e8a0354dc58844e187c22c32127c06d140d05c60cd9571070e0f5c3cb820b02e2505420b8c030a0214844618ad302ca05844eb84e12d3e0c6401281af007e093436b824e8a5f068426e85650966139c5e587ab12dd0dd63ce87c481732f84212852f01720f5c003906b15a6082a1b8c85d0ffe215cbe48a69286234aa05cc52f06ea02e429d906b2756332464983df05974eac649819b079210ac42d93f9059629e496a8d2329aa5492165d3ab079210ac42b887f19260c341b88d2311865eac69b8d490596315a315c27307b516ce53d862b148d14ee05c8d628a5f0dd405c8d6316da602c66481a107ae001ca58885b27f214b453c92d51a4617a4a6794831aae04dca5f8ca9285514b65b681c118ad0d8e37b836286eb02e45714363957e543cb8b436186c60d820d3c5eb149503e696a863b159a23243d340b9884a1f1407c83c9161e17ac5a980b903364eac06892d50db25c54030820b07b606bc09c85ed0e1a068c5d785393006039407083dd023e380c17487dd0852215c42d884915465a0463c4139834e04e2105c19b0f2e105c0b885210a5e621a0d3c771079206bc09b813d16e6239443081a708520bdc61a96711889069e1ef89c8827b3434b388d16827331e463d86b71901034621280b927560e1c0cd83c9161e17ac31980d10b0e069c09c81af026e289a09cc4250c66161c0d383db2756066c5a985f32f5637941e48e5b209e04e4186806b0862409442b885b05420aac43f8b4f1daa403c7f78c7b18fa03f4bd989a6827328fc29d8a3281a310949d583870bd636f40d3819b0792535410540b987922c3c5a9842501724b540b98b55169a1adc5b092951d9902e61e48b0f16a6019c05c83d7000e1c2458b8a11103228545a6806d149902e631d815920ea308c18685ed169a278451d406787922c3c5a986330be65eac325837500ce06843cb83d71bca251c0038a1101722b22033c5390be617ac31d8159061a10c442b885b10fe22749fc8b4f184624d44988b5516ba2c743be8cb50eae1e1c3c28c412a9a16cc3b7876b0d72209c09e81390a5a4fdc03380d10e2132d62f9951127ba04dc2579471029e4b4a611c05528c632ba1bac3c9161e2d4c3b0907507ae001c384881916aa282c1ba4b538c6618ec69a87f52756323c3b881532cde354c2c381a7198a0f7c94f8849289d2c3e31d8ae1159a1e9c1a88a0525aa2326b8a8ecf15890d469d58aa70ee210941c38acd0c660c342ac88c90b0e069c55892df07be10a443085ed10ae216c444884915460d44562814f0b6a5eac9678e7d15a123263b0963b15ae385c2ee81a711920f7c55848198c7601540a88cb48feb2da402a8d348f4f2b3402a8a828a0b0c64812418d8d7a01b42af8b5282b3415450a40f9a0d6109431983c902b206843cb83d7000e2b4c07c85870bda28444a3945928061384461870d0a0e14149ee8757031a17ac56487a7149a4bc4180806d28fa206463c47a794ea297453494b10d7a151424087f4831b2b845628a050f4e0634c044ad38f2e0684569841727563aa4c43852102e20e1c28395310632258207cc7970342230c5878b17280615cc09081af0b764b84a64945901f12c5e4018b17060210c442d889d27f2308c6338ba11dd6569a587ca83172e2c3a775c13f1a2d319e5068b61027e5532611cb69299e354a58bca1514da29d40a8813f1dd52c3e5708ad7150658ec50283030bba1e1c2db977682b341ac21283c9210617b4a018b0f03364eac461870d096606bc1c38539026e05642f58a279cb63b546338b1710160424513415995c22b145028ad10d7a056454c4b0fa10617b4a0183c911861c34259853911de2c3ca318b69142a308c5a648ef95c22ac45418a0515a206644774b0f998a2cbc5878a46a10741ac1e4908303364eac46181af100604dc10547dd998a31ac3ee8b92a1171d8451f990b191a291a842c7612c764b7c8e5420b884a0e1c3b0905104165674b1d8b1710160bdc1ef8c1ca10710941ed83c9084a41c483a81730ae62da4506812715820c4457950758bd641d4a318b69141a2d8450a813f061a51c42db8786a0eb33145978a4719760544186813f28e141c65588a831e2a5e12835c4250f8941a63b680550e263262581c3fb1605419e3b69065289a32ecc0a8caea0cb2b1456b9041159941565029463148d30be6178d38924b057c492503d942a29ec0a894229d534a3c2e1864a9d4f54243254ac38bd605445744a5b80aa28ac5664a4d9cce394414c8e3e9407293466c855319c527ee4fd806b00de2b0a4fdca5b00e2280a4f9c9fb13e50d9e7548ea686cb0d941b347f9805e1fe281dc0ab15a92b3e31b87b5159d04ce09983229d4f48bc75384a1244d130601d9330897f004cb0a4477996e06cc01c8fda807b130401e86d308ee5b5425f4dd39ba637c41458d92831f17240c7501fa1ae3cdc13f914ea03b337476b501b85323cf2111c22321663a2411091909ecf3d9c72e46d18d521b422e9c27304d9) (q (ReplayFast.packedGroup 6 0x10aa033c17b008a019c50283c9016a0194105808f00ce29e450a981d1585019e105817b008a18ec0b78067031b1e9c5714067841614b41e4808f016a01940bd820b061a53d442d93f910ea05bc0228ac3031a019c5a6416f82de023c186820b02f6011405a806507922a0c571843110ba1ffc05c8ad10aca0d8c386907086c7014c297416f811e082c05a8065079253d442d93f902de04fca7a885b27f205bc09b8875113a0d8c5b68d5702a24e0ca0c8d2286c70c34561818d1cee319a047c20b011e05ec0228ae1041602d403283c916d2358cc058ac3198a0c041a8c3d7000d082e0bd8045016a0334461836306a228140bd80b5008a0334461836306a2082c9d58065147e291c53c815307be17aca0b951328ba213a1a8c19b0792131c022835115c5131e05a8065079253d41bac85b27f252921b1c17b008a02d406688c3008a2b845a98d62868f014c1ba4237969a2d745aa8b6906060d8a0d2c1af0c3e45840078ec28313550408c958882f7014c3e2417196462c948208b26827b0fc46df40e18eda1e7409e906501c232ec6238d3d188a14f469640e18eda0384b3780c50e3634aa070d66f186903360cd80cd00322bfa066c19b15fe12fc004801700a20332062c5eb0eda05ec3ad8b8c817315349ca40898966230c6758cdb0bce1af46f440538c7610dc22087c107aa014c6b18d67198a18bc3b6808915c217acb189847191e1fd45b488c302e20ff40a889c71a3e351c70588788113359c6628d630c7617d4aa094e10fea2da42b984b307fa362a029c3d907aa1f042208443086e02d41e48053199a35a4003808915ce2f7c53d92d500fa027c6928d590ec22dc435b92e313f234e464b80392cf661d4a0140899ad2333431d954129c202245b88d590ec2015478192e31a72325c2b988c32f3a057c53d8d2502820c1435e8e6f046e46d2044c0c531a9014e1ec8441088610dc05a805325aa01f43b0809f000e02e4044880307aa1f6c1ea83c90eb60d1c4ff408987b2001c05a80530882110c04a96df0112629c2c240b987b2001c05a843700a6027c03e92d501f60f543e0844108860f246648d231aae2db40cc83fd2f9a324c6748ae302a202e4c5395231a6e1fb491f40b999920ff496a8d230ae605c40928d49019e15140d2409fb10e0464754405387b20f543e08441088610dc05a83c9000e02e40708189314e027c3b0850127964a3c75480530266131cc6490850eb658b4ace4501877e1d6cbc58347868e461a0c4c6331186014c0c48501077f32ec56b955716c1062646180530b1e06243b08b1f13f106262ee88c3031103866648ae32c62324c9e580e08173110421b863b29c20efc05c859731aa34b402a8b608b2f17d446180c50966345c7828d3c81730efcaa0843729c20f6400383d50f82110422180b50c76163c3b080b9314e1d6c2cb84c73191165e3ad85dd0dd201542cb8cae8dd32d54bdf8b4c8b2f0154b2986bd1a1902e62fa88c3096602e4182875b233a3d3c1fe8cad1e0a32ca1dfc43729c20f6400383d5199229e45b6830507fa45f204fc6330b0e17b43868a11013e125425e8a072efe61cc3a783bf10d114062f68a11013d014e0cd928f00a62bfa04fcbdb0b0e029404f8a4100a6391a204c0551a7109362fa95b2834710245684189958a2ac42cb8a8282e318cc25984e70b7617042e1987506ee1ba49b740e5aaae325a070cd63199229e45b68aed1ad102e67a88a7a816b02e405a8cff02e24b540c48045016a02e428085ed2ef232a43f1819b0db24eac5d7820b035e0e1c1ed81a30292600c07280e10f66047c70182a1055608143c3824d1a051e1e74d920d1e52450c86583b7222514060c48045016a02e428093ab070e1c42280c0b9016a1f8c0b8c50103124eac02280b5017231cc0b8838719420c7cc6b95128a0302d405c8cff0312011405a80b90c76340c5a08a4f15720374461850119b61c343b5d90914591b3659a906919c510263c884088d87186c7fc4521a0523b640848e5e8a03230c2b2857319b633ac6fe8a4e85ff396c6258ed481ef03dcb898c7482cb0594682424f87fa2c0a0f1c5871ec906960cc88910385062605a87c482cb3ebc5a040f78d86140205ac43707aa110c22087c107b202d407b816514220694408800681ef10dc22184410f8202d41ec83d5031201f450880f7049e2fe453b81e3177d093ec618b68831310dc22184410f8202d40b2c7613206414205ac3d907aa1b34511818927964a3c0b2824f310e066c4c2874f2a26600c05a8520849f2844a888137163106261ea83d90d9a03dc508807d03120f243b5824f15220bfc545476b87aa0f64366807d142203dc1e4876b049f001c17f824f14351dae0c483d50ede411a07bca110e1a17b42c3863301ee095c4f6977f0ebe61cc3a792a51f460efc24a8961140d1b360c483d907aa1b343b58ea9034a15ccc538961000d1dae0c486cd25aa1d841ea876b10061e1c6ac87db96c232ec2cb8d168f0f0f6400392d507aa0f243ad89ff230e0d1c69286b71a7219362b98126868f1d6c1e4985f11b6210c3b7813f0c9a0d1a3b7cab107fa2a0a3b5c3d9000e0f545b68d6919920ff48be81271e4e15cc14998a723f51b361ec83c90ec21b34828963b049e642a366ca79049e2b8a0c4c3d5079217d4a708999031250240a387610ed6) (ReplayFast.packedGroup 6 0x1cc94792cf086a5e9461e800680cf014c1a780532d3a02d40338ab700a658f466c806d01f601cc5018ce319e2177c22d813f2dc2223c44992d70fbe129c2da929a80cf02d455c80532d3a019c05a80b90952014c06f80c51a09037e07d8b39275217cc066976119a503163b68067016a59bc05cc07300a618ec69c8c990eda1b349d4819b0b8617b40e48d2d07ba54acbcb88f2816b02d457180b500ce014cb1e81cb01f60334736806d1a4502d603380b50792221205ac06700e6014c1e4969d0c7628ac05c963d016902e6b1e9066816b03ec5b88d25019a5d82033c0671a06019c029969d23ba59d2033c06707ae0314039805315c634dc6a480070c92602418080c11a46217403685530229019e1eb807300a6001c38480671e72423a033c0b9079218ec03983d7000e0c0452d80c500a6019c05a8d4b0c92349205ac3d700e61c241e4843110b64fe444e800700a62f8c05a838717a231ea062c07300a60f241eb80c502b235a400382f101be52c20acc709061a18ec003843114b6037c2818d3881bf2174467854d061a145407d8715060e0dc4ba980cf16aa073c63d40c59ac602e6039863b0792296c57083c907ae001c180843110b64fe444e805325ba02d602993b52d3a319a039c053069e014c1a18053256a01cc3278565017228141ea80c5142a29745238a6914ea054405a40c580a65a749d485c307aa4f2c0cd81c9259e633ca568323211502e602980730c9e159429c83d907aa4ad406280b9092e2b145418ad115c6001c55880d527de2a9cab5870f1472222441f82e5153102e602993a907b2037c24b80532d3a001c18281591aae04fc05c41598ec2175c2e0815902de01b46fe86bd2b9e421c82884c91cd505be6888d172af604fc403948282b31d84506910d2069037e24b80df16d1031602980730c9e15941ea92b502b20314571415980a601cc3278565256a014c9d485c32d3a0f641ea817b02b2014cb4e87610792424c5068007060a637c0b783fd034634920b7ccad1bfa32ca0acc3c9033607241ee834105f2637a06fcd1f1bfa351a039c0df00e6293a0a4ca153016291a06fc073140a05bc06f807307920564039805328a2082c0a4416f80a64ea42f6864f01be14c403981498ec2642c16540df80e6037c1e4903d14f1037e0398a7501be0f242d940df80a64ea42f693b532160e1c4c9408f8ece5554af2407380a64ad4047807315662adc0b7864f0aca14ea039c08f15c6014c95a808f02de037c0398149158a0f24477805328a2082c3b083872436283412e959c80e7014c95a864f2752066c2b285c303924b3c56283dd019e2b4418683c903122a5c38c80731471062645b8a9881bf05bc047818901be052456840df861a153402992b5032e037c1788ae681bf2a1406f8a80832f2b1c1788a7e831305bc04780530c9e4ea40cd85650b86072456883c907ba0c3421683dd10ae065c573416f95c2023e047816f00a64ad40c4806d0292082c3b099091d7212fcb7a8a0f1f2d062602992b519b217ac0a4820b04bd023e02993a90bda023c0b7818900da1d84c848eb88313014c0b792b519b505be0d2834703120f24033814906c62d6c0b78b0886c7054403685e9293a53d2033c06d0bd2019a105c0532d3906961e48053256a0d1c0d283d704162d320d2c0530312069418683db28a20e1c28241a5868e014c95a81a51a490d1e02993a90b86066c0e385ed0c9e15942fe42e39f2e03fc8e042cb870e486a12fcb3319b2334466981510eb6554c09f860129064abcaec420ba8c632b20e5cb6d3016332207bc2e301ed069666d8b4d2852348a0d1cb711bfa352a0c4c053275217b40bdd9032ce905be17c87190ff905260298b44818b2b9c5588ae103462b1205ccd231a9202745b640b5933628ca044c7150189019e2af94f500d21af4684885a80a70224029806702f6011455c40898112019c02980b500ca33fc67280b925aa336c2a881490bda4a545ed870d276e33ac08c81371a061f8c35e92cf029e14620a4cce519fe4b5466d8cf30d6e340a05cc06700a60224672816d016a019431d8d030f8a07149d580cd18e617cc3b8864b097a59bc67985a32efe04dc3ab816e8113019c02980b501124b546548573072e052401c937f25aa33fc5e58cdb19e6340c3f18ceb09021af42c093ab0c5a097c6394089816a05b4047806700a6019467f8a4f1682230c66d81511a0602242f6876a813f269453380b8811f230c066406780a6019c047809f1322069204fc08f00ce02d40c4809f01f32b8407c8ae2834b2a0c5cb8ae282df054c2f5817526f260ea04fc0672e2a018405a809f25aa014c654857302923a9c01c967b022e43743e2876127560e1c0b781a51a46352462b854505ee45fa0d2c1cb05ee0694c8092088397461c8c299010e32573a0d2c2f70e6e640490c416f8f8a1d84c8193ab082e0e1c6478c8d198905260d781a50c3e0024761408f8292023c05a805300ce0f240b792d500ca2db46918151301617a466483d7000e0c0c5744149816a019c04f83dd011e014c1e4816f0596023c1a38d68811f02d40298067079205bc96a8173011e2d3435e820b0bda4a546548bfd0e1a05245ae8b550a7204742408aa30396220c9fb420b8ec228345609051210e092c579416f9ac605cc5b4808f80ca066c04f83dd06ea)))) (q (q (ReplayFast.packedGroup 6 0xc8a297c52f2a0e2c746408c970bba594a297c52f14162d84b138b708a5f055c97196291ab114b6664876118d62e4c5238cc5165e32ec666830b0eb6100c8ce448187020f64c0c852d09020c4c65b8181064114b6c0c8cbf1aba3224282cb6525c63542240c3810a0a12046498b6d13ce29e428ecc591ac5120628c959d13be2e246408625090114663b88dad142a282c5b48b610ac226ca282d8190a0a332228ac30b2126111481a4505b03231ac1c098190ee22e4c52385011989140eb5e91de8a03178c35f94952b911326ab481512ced130e3b692208903130c3b88481191d0236046811f024e15acba842df89920b7cc658f0889ff467c75681091e81132616f8e79042239fa16fce93319642fa0d5c1ab00360b7a103c207040a198c9a444c796ca34c402a8d5c897f06c4be3803f05650bce2f1947d15c21c3c17986bf2d12155473d44a7abf22dea24bc3d3036d12062f1959d0d7e18fc9c8878488a3179463192af0a3910de29c812686ab0d54a4741c5838a4222218d7a715c5105e6498c5707b70ffc3dd43d79ad2315c6b18c930eea57ca1dfc94511f50ebe0af86370efa1abc48943978bca054499a93a287170fe41fa8c1286eb541c64942cb859647da1b8c56113550d8e38b969285e32b74178434787164f8a1a0c72d235d0c86c55811e863339b481b81091dcd0c1e2e0877729310b7e13382de8603079c3fb42f18ba2409a065c27901950bb607d894285cb00a475542d98cee3f1a0ffc16903fd0b2e21b8ef684bf014c3e6425d80a606da039c0731b0d093e10d8bf483271e640c94237850e0eba105c21b0d61073e1568a1c839713e437e41c98bde2d3a0e2c445205d06965188de71acd023e06d808e82b30fc40ac413987e204e20d1c273120e62cc2c241978886241a0c4c27302e222fc0bdcb7717725aba0b8cbbb17a62eca0b7c3e5049d0566216813990ae16c452f93bf0c0217fcbb440f987da360a068c41929c10316672938319b502e61ef842a816b4f8430098e680f74084221900a80cf04448474053816a0f6400380d1017202d41ec80730e12019cc4a876107aa014cb1e834f018a03e409c8ae115a22b1456b807b15c504e60298067016a0f64c4a876100e61c2405c80d1018a04e46b187ed24fd03e69d486332eb2291c53a80f914661bdc12d91668273014c05a963d0c9e18ec0339895092e14e405c80d100aa2d8450a8b4d16d22db4bac86bd027e203c5ae40c5b12a0d3cc858f15312a640c37b97590c9e14e4b1e81391a46355c0628d488273125cc4a8ba71419034605c8067016a01cc029849707aa58f41a78d3516aa2b346868caf14ca0544bac8d2b133630d205cc0d10182014c05a80672c7a193c29c9895092e18ec05c8055141a2d845a68b690dee16a2068c053016a0f5403380732c7a125c1a780d081f316ec46f988525c9034669a8c3516aa2b3468689db195d01ee35e807a816b0564681807300a60d3c10580d10272056496a80f91a462db469b80b51aad056609c80730c76071409c805304161d840aa8a0d212504e6029820b01a25d6496a8073033606bc09b81391ac6348c6a48d371aae315c38c888a8273014c1058067069e63941c3876102726424828413980a60d3c10580d100e603e4029806731ca1e8c0cd92d500e604e45a940d182b2340c068815900a60d3c033816f28a20f5c1c383190e8246220b7cb6d15c633241908d5682b303443b08053069e019c039863b02e205bca28838702b105be029834f00e618ec1e4816e82e3339455c8b41298233ca0b7d0750f4d0346029807301a258f41a78a791a462b8c69b82d91aad0346033805331ca58f41a78387019a1c44029834f00ce01cc068415982b2014c03990491a5905663b08055141a486a08ac81b18c5037679080dd237903867158e3509f2368205ac5e90169037e7588e4509f23ada06ec4f92351022610a8e7e80cf014c039808900ce5a74bac92d51ad2037c06e8d5681bf0d3c57140dd9a6e04fc6a48d231b92358a033c067011229e205ac629027e116c9af94ce8113022405a40c5827e1e3a044c0532d3a0f64b1e834f00ce01cc0629759314e03740448d251ace1adc69c40dd9a5a326c6534089ad3a1d843b68007011259bc3ad8f3924fd02265668d35011234aa062c7613216424a05ac0532d3a0314039863b185e0314029834f00ce01cc31d876d01ba4b540b987e31006282caf088d9277e5e7c0b883d7016a001a06ec9f3149e50a450a40c58336014c9d481af026e17cc03985ed018a34e46ac8d250b2a359a062c0c50336014c32793a90b86071c0d7813702365d640e483dd0be617b41a7807301c20f5c9da83a9000e1c2469d40c580a64ea40cd85f300e617b42c180670ec2642c7d49264816b5d6496a863b02e6037411b8b7080cf014cb4e80b500ce02e6029834f00e634dc0298ae31aae58f41ec813f0c9e348c00396e10a72116c060888f10f613fc3f68d62816b02d4029834e816b02e46ac80b9016a014c573963d2cde04fc69285b700da114205cc067018a014c9d485c307b20f5400380b9077d031605a863b00aa02d43b6806700a64ea41ec85c3000e02e4b378a8281734a3c1ee834105da45f205ac0731a7202d4039806707aa2b34aab8cae816b019c3b08053016a282c84940b580a64ea42e183d907aa) (q (ReplayFast.packedGroup 6 0xf0418a98908807303490743d3837a0f6403783d3036606dc0ce94c9029a079c6ca41bd87b201bc201830f089611fc0de87c288ff0f64c1e41bd837a11fc6ae98c1090332242828cbe88ff630423f973116da29e46498c5718aa358a23fc1bd31820f640db813708fe3204ace88d688ff287c28c8cba88a301bc420440380de0f640de884083eb47f488881f53201081e0d991572f8e187c13886e72ade3c1a0dec207061e06f2103c06f07b20f4c10387c3001a1122103c02b00de06841ec83c10f2e102c10383c3092e0c5614f9283062a2bd21e9c06f07b2003422343af942a2dc45a68b69161631745b6438b999a291c6628cc9183a317465643899f5a09c21bec92f27b22342198c0831885020604084c330590c9603783d310510c2e029980e841302942a786d71d3506f603796e28377244c96185f72e1a0cc41d741a980a6111c22587c10845069e3cb81a9078505de0a8951f0e5505d61ec989e81cb32fc6448d612c622b7a06acdad147d02467f0809103320e2c06a806b2956205c9fc884d02ee16b42f2847f19110356048838b154e2a64ac081f525be16e2048cab1197e31ac2288c1c81030544af792af037901be1ec8b63303203941be837b00de02045b68cc91ac62b8c5e0809114f201ac185809f1a925eac69180a50dae3082048c3d922ae0c4c65b807d25aa0242040c06f01ca0dec1be8b6d1aba358c5718bc10bca6064664819902a2020453c8313196e04dc395880727f2297c45481bb0c8a033ca2540818bca01ac99a928a80df03540378cb7026e0c4c1ec98b101ca0dec1be981901022bcc5db8b9315122ef44a581510e5653ac9fc948d178a22a45d886370efa1e04c6384d7174502060378cb706260f64072899506f660640ba80d500de32dc09b80e506fa109404081a7044a0824178c97b1a6908965b280551a6108262d08b61304a34b20d3cadf15c2168456b40d580de32dc18980e506f60df406a4175aa2e631c0d997c70c2a18840ba837b2e22516a0bacdf318ed02061be8cb729925ee418983d9316226541bd81b308ee020430a92c5024e17e436b803f0ace082445140d580fa4b545948091a9923f4408f8845024d01be072838900de0decc0c80d5312a02445798b932aae2f12048c38901aa5a74222989501ca01bc2f5837b06fa6064201806b02ea069c5b48b710d7e0c2c0488b5d2f5653620d3c4c9044a359a0bacb2f044a331206ac0e5071201bc1bd98190ec203545d88af317261d6c0a894eb21261f045e240d581ca0e2403785eb3032100c035848101aa2d845b48a0b027e57fc46d88e3257e4ddc0d3817516aa16dc46181c58d722d3206ac37b02a2132419280d505e21afc18595dd038a5ec4ae742f18ec2640c6458d66844b0544af7880d105e01ac35f830b2bba089419d82f0890332ec5978cc50eb6624a201c3d93032291c50a8a750d7e594c0d9989d14f501be1bd837d15122814570830b0d7e18ec3d388c3158a029436b806f0a590e26240838901ca0dec1ec9819080629c45b28d5b176e01540a886bf061614546984403880628545b48af32516140445485b72cd1100e0a89157080653ac2978a7513c627946b389190c6e1df468f84d7036d14be0a894eb172214bc2b0928b037e5612297c90d1216297453d846d0c6e1df40b184d7316e4c1a201ca471726100c6624481871203941bd837d07b260645028a8915be2ac448e8a8315c2247c4e886bf06162b9c0e291570c6e1df42404515838a2554aee4481862a1b5c2f784d729310e26072837b06fa1d841c4843314e25f145b28d5b31262eda219c433291a2d82219c151291a29b45d88d53080757bc9fd928a87132814544963b0a2a2b82072d819090214bc0728389196e01f409b8cc919262b8c5b693f31ab90e260728c9301ca14bc24098192d220e24c4a853b08062db4a808d68880729146618b2d1996100ca128433100e32c4a0c97ab195514eec4a8aaf15025404572438981ca2db4c0c848101ca2b8cb48852f1aba332453c93f32b0204dc40b8a5f27f22294a0c92891c290396297848107b260640728313196e631c03e98b1026e050c1c483f3163a606424080e506260f6429798c700fa62c465b8143071204dc1f98aa7191231ac1c587ac87e7545c29e85eb0a762d94597893716d2022c08f8b0b01c60fcc5ae96810e32213c30293db169a5a243c58b548a7716049f993ef13ba14ea2c0ccbf198a26245c8984d011632b4a2f8cae8a7b2a0c558891f27de14ee0458c8681cb14bc24098190a76323c29e98950e1a14e42c08b1d0c7601540728a3718da31843b688c300d2317a2c0c5ed0c762a7453e8aa900aa271c55088f311862a8c54f453d8a762c74c0c853b191e28fc6448c6b0ac206fc609453b8a5e606429d98950a7a054c2c08b2f2c522dc22c0d8950bda6064a8c87d1199914f62408a830a5e62542409819240114ee29d8b650a766064aba453b8a7614bc29e81c9942a2da49459605115207245a6453db03236b45238cc52516581445481c9195914ee240981915be2a0c2f18a0515c23164558452f89025ad2040c571010114b675a84451d1d12061ec983d07020f64c0c8481008a0d3c8ab843b088a14c42968cb7313e0604be3811f04e2313c552452d8a5a14bc649831f178229e46b19679061645c2298d3d90fa6) (ReplayFast.packedGroup 6 0x230cc0c83af07f62cba015c02b00de0f64034800d030606ec9e583bf00d60c3c0c6406b8c7601bc0c1806b184a020462b8d63089a3322040c3d900de111c1ee8c250c76060c03593cb0fea01543b68c35195e31743c88d0d246e05d43d3406b881235a2015c3d900d206cc0ca9819118601bc006818303764f2c035830f0056058c05281bf01022b8c4fd8d23199217a406a408181022b1454c8ae10ede31720dfcdef15cd01ae1ec8069036606540db9819118601bc006818303764f2c1df844700d60f741c581bf038a358caab8ae0838b07145718c5710d6348a0e2c7910eda07143898a98838b1db462e9237158906fe5738d6718b621ac69241bb8c7629e45198a7514f601542028a651186606452e8871071506a65da9698831b26fc4204183881e0c2a0b1c3d900d206cc0ce981911860c3c006806f02c505d61ec915700de05d4bce961d258605049d68ba90cbe077415a416382ea057c1a7824d307210f4737406ba2ae0244c5885f506624eb2034c069001a4f2c0358b6c81ab0544b01406980d201ac6ae407385da34642a98d2e80d301ac53c8069303233244e88d6280d301a40358d69001a103c53c8d63251622a49fc807280d301ac00680d50f3a0f6457193a700d25cc4203939919910356035800d07b201bc5718d69274e103c2238761061e2884420829f312102460d981b7040e186c30a8621008200fc52c885880e717940a883d9036e57ec0de406b884a01ac178806b001a0f649e5981900e6356c53a8d1f0aba356c5b48a7518a606fc6624073836618548ab98191ab62da453a89e518a63314039951b2bea354a035c06b0f86003419283d901a901ae00693cb00d608941ec806f081e111c0de830f0d7e02442bf8a530dae4812048c3d9001a103c0de86bf00de111c18787a50c6e4f2c0358225037602448268dbd08665e1c23685ef1556455c0b194cc81232a0c54c8a05159a136c0df82f3156101ae1ec806f00d602440359819001a0f6403793cb081e111c0de830f0d7e1b5c0c1816d014a37bc10491f9142a0fe4523418387b201bc006840f088e0ba40d986210efa1efc38781bd0d7e06dc187981912761ea430d8615111a0aec37a874311a64f6c0c1945515be28142f195c883070f64037800d081e111c17481b30c421df43df870f037a1afc0db830f303224ec3d4861b0c2a223415d86f50e86234c9ed88c700d61b5c30f8d13030605d476185390c8a5f1484340918f86112c048830f0d7e51da035c06f07560f640db81370366188430a861b30320034037877d081e01ac22381bd0f7e0ba418786bf0e1e24ec44687a9118e0aec9f486f509361d0c46988cd27b6595c0c1cadf140a2b5c2b095f680e706dc9f48465130a216426b87792acd01ae0af85f703060642006c3d916c601ac6498073001a01ac647818d192e2c74aab981918d5063603783d9312a1f04b1e809110fa1afca5e407380d60f64006915700de324c4c0897f154e05d42fa8073275a051c3b0959d25860cc41ba86d7241d01ce694815d05cd01aebc8800d00e6054c0c68a7916da01ac3e08d690eea315c1eb860d2a710636039800d07b2063403587c1035217ac3b89819036606dc0ca8137039e07145b441cfab36357c1fa8ccc83531dc431d88c32f561fd40d48b7116aa2d745858401095506a602a8d391f6e34aa0c6c073001a18ec50a8a7500aa29944619819040a29745238c6f14f501ce1ec800d22ae01bc03989e913d6358c57181750bea55040e789630a72635469b80651aae0634961815d0662348c6948bc10d8204dc9d0418da75a0b9a039c00d00de01cc5b48933126e2a0c0e78b5531aa2d840c68b4d141a5efa0c6c04507b2455c03781a880e7003431d805500e61e74c0c81f480e7003431d8073031a011469c4073801a01cc0e78ae683534b0c0d493ad0f1101ae0b683d900de58f40358090862b4b34b7042e7835e304496241a980de63540ba83d922ae5eac961806105ce06a40a093ad06461d840ec892e835301bcc6a85f502ea06bcbf192c5130a06a2173c2e702824eb44e7898b25c624e2173c1af258a0b9c0ec8985127d07d6037842316ce411a0e7c3d9001a06dc0a38761039d06a6319806f0352108c5b3830f0056017c0fa41cf87b206ccc0c806f03520c3c0e7407387b206cc310861f0c36606403798950f820c2c0d4864f275215942e087b7159e01cc15689790c1e0df2102c3d9001a06cc310861f118601bcc4a87c10c9e4ea4048887d1ce615942e086d70f6e5ca450c807312f2183cc858402839315841b141bd80de2c52035c20f00d630b206ac06f15d6112a048c06f0056112a006c3d916c600346ae8091037a00341024091801a35740de800d012229e46498b6d15c633242f2851c8123105c5b6400daf220032034c06f1a9d0036006806f075500360488c89037a00340488adf02a61dc453882251ab63e640348d1a8123024458e8091147e277c6099819037e31aa048c00d0782072403783d9208a06f406a98190a62024481c802b088e0f7419787ac81ab035418a43c1878206f454143c1837a2a646d683ff0f762ac218aca4707b628ca006c06f001a0eaa102c43116d900361ec806f040a11241e9830f0019081610283d907a60c3c22841cf839e0df2102c3d3087a0c3c0de83d9036e5324102802b00de))) (q (ReplayFast.packedGroup 6 0x28486182810e0a44ea00ec01103ba077c1de86710cda0084007801d03b6197c4ac8225088a22546aa8972844b07740ed8a8e82fb0f3c4c340c1818203a20a2c16b000d03060a2800d000e19c40ec865f03be10f421c80c1125e0f3c3b289d9130e6344487840b080e247449989ef255625fa0a2c67103b2197c0ef80e9087224bc3b2843d2d3903a600680070cda07740ec865f0e0a2fa2060c00d000e07740ec90df22aa2fac13a843905950286048800d000e0f3c1ce91ef088a4892048c00d000e0f3c0ee81df227e111453940818cae590a039c01103ba583a030d6a3049900ae14a90a6804700440298257036e0514962401fa92623c442983f7001a001c1e7831f003e0e7c0ca825b16e9007e1e797cc802300ac0398023003e27ac008806108a64254bbc8a230b86612c15c81731222249c5c8892c80e70044039806080570044511865d0046007c4f580110cca1f34bbc85ef00561b3c2bf89ad314a2792011c0230102114c03093e7003e23f481b40238cde008cb69981906520284bba8081055e0ab4a0040818022288c3e6801f80225de42f789ad001a001c4f5866b003e199432e826d0222279438286cf144900660068007056a110c03740118022020432e866b044a1c0a008c08111c2020431d80110046007c00c89eb137a015417397b4810302044d0896d01221c3c4ee89eb0bc603044e689e5137a5a242aa82f71156233c96d87472772252c35a89ad29f6554448f409193ba27ac2f18091010214cc61885390c7e229445893bf10c2279450989f101d225143de986b130103a603080110046007c00c80e902e65ed2060c66b0cba5dd438284e900c2114c9f38285155a27ac337865d0eba199436780810f9a49e47ae817d041e279422992650cf609cc35e898f12063e74161830d015a43e48e0829f22d5024631289cc810327744e6862513ce0034003866b0cba1c14040890d05e20304bba89bc810327944f5809112da5e244de82ef29e25a242aa89ad11560204467924885e327344f2800d0cd61974382862513d6001c030890d060a1584b7c88ab119e0bc42868563135a4ee43878c31019e0dc2178c00d000e0c14335865d0e0a5e247ac8f1b088a3caa171c2e31eb90bb6138820485cf066c12b42bb87ba1ee43be891a857324244ea42b5801a1614003428580c2114c22b964a84af014c0d9424d92ce0ae4003422580c2114c22b89fc8413107c3e480f720d9058e0b18a6b226a0a148de4207a0223ba48134205857623a400341f583ea2c0460f83f1182d07d60fa83ed2e4d07d659883ef1641060e1f184e081730f7c05c831f10ae217c42893db030619020e7d5171165071609c83f10855070ec4b8ffa837f178c7f641bd8bb2189447a864083771e441e593ae831b215c42f885127b618fc0c1c6010bfe0e8a0bbc6d9300d05d6029944882c729ac13b829122d1050675a8213224904be09787390e6646e2097c341235904b6ba08dde81af035c14b82951dc1035e765829b1fed0356543902081930cd47f740a786b20b7a052c29b237902367688ed705123b2a045d2c717a901f666e96b9203901be7fd908f05323b9a006c3d916c6003202bcc152865003603e8057001a0c4c037844707ba32dc09b808b1aba2db43d68ae28117022c006831300de111c22587c3081e015cc0c98b1196e627c92b8141011a029404a8a3d024e038c2bb40a5a7b22fdc6648c9318ae44245e0408d801a32dc189806f088e112c3e1840f3032051c92b989f00ae0f74c5882070366455ca058a3d032a258c21b80cf0bae35745b697310c7e229452f81c302ae324a045c00d062601bc223844b0f861ec42078637303232dc4a4808d0116532459480c8811b0034189806f088e023422587b1081e18dcc588cb70b0e631c053408b932a532409680a480af015c03ec06f001a32dc18998b108961f0447c81b30c3e1884045812f25aa01f4c0c814d007e00e463b864d064261fc12b408b8bea502cae2408180c215ac299405781020034189806f088e112c3e187b10f66103c31b9819196e04dcc58899501aa545cc6381430366029c02b80d701160fcc58e40d781ae047c093857701ce1dec07140d78c3e543422a96d700c1022e0068313196e01bc223981908961f0c3d9808101aa545cc6398b10c6e103c3d88995014e015c0d98195028604dc048808b023e033c1f98c8902ee2a9a048c45327ce018202bc09131560c84be381251e6a09c42bb805709c5029e0a185ef269a5de49a298032dda029c08f40d5801a02044ca831300de111c22587c30f62103c31b9819196e532409680a5001a32dca6497b9062662c403781b308ee0c0496240c981324d82052d8ab064204940648f3481030034189806f088e112c3e187b3081e606465b814727b202045b08c45197647246404081801a32dc0a3806f0626111c22587c3081e606409b8081012a049c29c97730901020609b80913156089409285392ee501ce2b5925a805700ac5298a5714c229ba035c6811fe501a62ff87d68057253c039400d80de0034034818307b24f2c0158b6d16e228545b48b0b0eda0be438b806b16aa0204bd58b4d075e31941ee88cd037a22743e54081801a4f2c015806900de060c0358b5516d22dc45858717142a0be45b68b5d01ea1c9c06b880516563dfa035cb0b16e2) (q (ReplayFast.packedGroup 6 0x1284127450d9e4a3b2419b8f5c8a0b3f0c8bc8337238114060b98d5c84e733844bd8cfc80c309cc03044e584e62592270c27326810d3e139834e84eb09cc13a408b84e6022a003caa5000d12fe25f8006835706ac003400d801a001a26dc2732475135e8068006899309cc7d144c384e655da25bc611000d12ae1398dda82f309cc0bc449b84e62f9a24bc2732f5107ce13981f2890b09cc583448184e61e7a075c27301d511fe13993de88ef24ac003446d84e61e82235c2733165115e13985da88ab09cc9c4445384e64c32228c273302d113613998f2889709cc995444584e6621221dc2732bcd10e61398c7e886f09cca904435ab6e001a219c2732d4910c61399736885309cca98442384e65a8a20cc2731979105e1399284882709cc9ad440f84e64be21e7c8a1000d0e0613992f486f71bfc003437584e64a1a158c2b1000d0ab6156800683cf079c003437184e64c52157c2af000d0aae155800685530aa400342a7854e001a152c2a5000d0a7e14f800685470a8c00342a18542001a0f7c27303dd0c5e139831684d309cc134436984e61c2a137c27304dd0af615e8006856f0adc00343538e02001a0f4c1e9000d0ace1598006868709cc38243118622001a133c267000d0bf6b8d89ca858f0bf41a980068047008c6ad87c514ea358c1a183708047356c1ba8a751ab6008c1738b688047356c0dc80230c9617cc1638d630fea347c6fe8d47001a0da2163cd5b0046550457040239ab6358c02a837b079e2b844f18d350bea0b1c2b28d47320615045de83810662008a1e7c3cf1ab50dee6ad8d6300aa0dec1e7cd350ade347a1bdcd5b1ac601546fe8d350aca351a08ac3e702290d2e4c887cc858f014cc1e41638472090411f8229041e01341bd83cf04e64b1c977858f02c610ec207905b1d3e163c72e82c7231a44043fc804b0696405443242c78b1e415c3fc88652652400c163889e881f45bc8e791d11d2a442c8e987f9058e342c43243cf870201341398a11079e332404585ef156232fc6568b911989058e0db82732d4a07cc0b1440b9da20a4477041eba6521bea030c1eb00c100460088bc8839f00440e74177802205da204c0112d09101e00884b681db0044076440380222482071c01101c50fee0088cc087e7004445943ef802257121edc01131a50f6600885fa87af00445c743d38022601a1e3c01111350f06008871c877f00449d643af802250b21d5c01127850e8e0089306873b0044962438b802219ca012c01100490df6008801d0ec2167cbc04315a57e0c521bacd630c7605d41b8c2e70fe90da627389512682270a1b1d90118ad0d3e32f90ac869b00348034341801a5a9a0d3c011034d0a161428efa865f014c3e44325a2f6461c19d90b083bf1254369419782de13945a1418999ae3354673854519ed04b6190800d000e04b40cb8188825b00347d183d51a3a0c840968007153660d47c68b8703be0c92190c3d5136906261ea81888627377c6d1828b1bed06260068313025a06240034313825a2414006800701ab035481b41e39b6637d413c8da0825b003491d8fa3088610d4096968b03c62414b5186931536089cbad88af0dca0f5415c832106de0c4c8368a012085078e0068fa3025a5a2c2218bfb17160f547d9412d801a3e8c0969855065e1c1496386e700f504b6221800d1f46001c54d8341025a16741ea8fb317f504b64cf81e30e0a1b9c0964341953623dc03dc44305d200340038ee71ff609fc03d432faace169a0efc33703bd0c965eb8ec486430d145b543139b66188c4ad92eb170d00b6016821309090c2e85582951e1d0a5e14b90df1dfa0a6c87a4297852e406c91c4297852e0c2a187c0b703650c2e14a8f5881af035c6dd4305a0b20a6c76e43019ec24092178c33720a10ad600681f282230ad400683d503e60034003811105e10be6250820a85e3629c178908e85e73f3c8e3833724290bc622098a7209d0b2e7df8ec085335cfc6c84285850a0a648dd828b05090ae630a81ae856b629c00c42859eae0a3478f428195fa2f945ca8f2d066a3bb213aca9b137661120efd6b322d906362b08d2682b7369c70b83371bf1030600886d92792600a00ec01d018226720a2d0211ff609fc773413bb032001a060c13b018200744c381451266278c338866d0cce197cba7815b079203a41b489ee82b706840ee81df08d627bc58d841512fe164c4f4414593c618ec338866d03ba0764333865f03be0f1c0a287c92e9e1c8c1f7871723d643dc929832d082635344bf413b818219c433686670cbe09d44f1974f07960f8409d891d0bca34fc05c85490ac225fc4e0890b02ce612a09dc2f707c2056c4bf813b13d2528c4f7415bab12033c0ad82f707c20f2c18f8429138a215c485884910a221fcc25834d073e270416a85490a3e16ac0c64275926606641f180c1003a278c1e585cb121605cc4f4426d82be0de2112cffb20860cd4849417d8a5257220a2c1dd03be0f1c4f740c18182276209dc77d03b6077c20c816706f103a63cb94688183014c33881d90cbe077c3af96468143014cb2d40918a96146a010c1dd03b262c40a2401d8cda197c0068705003a0084221809080430084006800703ba07640b84091801a001c0ee81d910d1008609d801d801a001c0ee81df01820ef40be866d03b2197c074801d0122) (ReplayFast.packedGroup 6 0xa3c7c542af811a409c14a8fea855311ac15341f98872002c0fc423385ae3c0210fcd6b1ada188a108cf1104f63d62100cee7211e0a4c81b41f9b0e6174a0c9cd8f174a384a0c7c5bb031d05be0b78419035d05be0b784c9306905be21c800b178e0ec41344159847e375a05cc3cb0171053e0d68167038e1bc4377895a82970ec40c940ed88a2048a01ec68b0079038e16889a6819b033439b873d24f90336936873124dd028e24a80a2818304240614037801a0ac401b80cd006e0ac406081af026a0712066c25f0385031eb8c8ef08183003412f4037801a097c00682af006e1d848498211206d029e1a28e051bba0cd471d403786a2031c15482b1055e0074029800d028e052c0a187cd070e0e3407680c1019a038c0a7878b006e029c100812706ae01fc1be8c82829f18dc0a1814b035a014cc29986d029e15dc7d982011905038e0718158819b00740068147018e0e1c07680c1071a014c3e6814302960d4415882af084205bc053986d30a63ecc00e80c10286052c0d6805306e6053c6f282010b820cbc066857701c6047a053c20f001a014c3e680c705520ac4157801d09d21e2c01b8201024e43a48d98f4d22be08cc5f680a682df00740068147018e0e1c07680c100a61f340a1814b035a0ac415785c30b9a0d6c0b48de50f1600dc1be8201065d03060b380c081db031c0068147071a083c1c3834900a61f340a1814b035a0aa4157801d02de4eac0b3928f259e03b41af872720423b9c81b9009212202b40fc8833159505be00680530f9a373c063838d041e0e1c2c7835105620abc7fd903702de1df410f89470f7214241ab9077044a118c274986c843f1e4c9599567044905be210906d03ea22b40b78a35032d087631c8637194610847124201803a14e409c80e30249032682880c92071031e00680c681971d4c7d940c780a61f3482940a780660f5a01bc50b09d20aa415882af00a600340658761014e0804108926522d643e47ae81e5015a00dc161881f1046125441887f1058a031c94080fb2c160b8a108d90332120bdc1b14201a17e3c8489a8ad92351029e3b0820f071a0e1410090bf23820cfc19a8fc322f2060405342018ec20804c8183093211080610790f91802087c90992788197142c27482b1055e163c06585bd1bee377c1ed93dd043a0844107860f1af25c846f140cb8b0e003428582b1055e032c107838d0be2168c7da818105bd032e285800d019642541c640cb8a160d4c15880cb0b4e4c6c0e140cb8286161c2c7800d0a0e142c1a984e905520ac4157801d06a2051c4ad83872b724f742df85c10b860de41d582010efe1ed4359824b0196118c8578efd21ee42744918e7886f30d4cadc835106f60ac41f8879a819739d48d4915d24c6032c7a240cd828e08cc1bc8421018203321f8c75504490f6e6ef84631c590f6631a852687af02b47d587ef0fd620844188ef10ca2098a1b9ce071bbe0cd471e432f865e320a0c4c77d06f1024604890c7031247b20e2cbff1ff5062619f8fca829f17bc6f2413980a6062405a81391ab62d2c2a18b588273014c0a781390a8a2d220a7c55b0a922d1a09cc05316ae02d4673411585a20b5a05ac139016a0f8c1e493c7016a04e40cc83e307922bec9c7842b0c4e053c2d7885710be297c9ed86450a72045462293e114da2e5cb984115816a04e4bec980b022a07143be8637033200741e4837327c20f5c56683d9158a1e0457043d78b0e18dc1ed982b028e42542f8959f12022994acc869509ba123424783ab073a251a1b9ca99186a0f6c4ba8a332d9e30ca0e2c1c5016a0e3c59e83731ad1071609c83c903890dce05a813907c60f24bc2883d278e1d5cc158d58863b36c46dc828b1afd0beec058ade84eb014c53841599d8e0f5a05ac0b50273014c0aa8d5c816b045405a813906a2056417582fb04ea0dfc0aa8b8084eb04e405a811502b20ba413a877d00a6109446a427586a2057c1b9890704ea2f1a0acc3c902b20c7405a8115027210941a5945102aa359218ec0b506a2045409c842507920c0c0ac834b28a20fc418e837f20a50fc65cb8d68863b109418e9036822b04540aa8c92816b14a41e483f11992291c2f18c1d07da02d21f8c42502e6332209cc52f027204540298c8900a604e456f8053027210943e6945100a63574a148d60827304e429683ed07920714212805318b61f34a2892dc827304e45738115084a014c7f38aa682730f241f88139085a2eac1a8452f80a632fc0aa8aaf183614b61e485e502a2587a280c3ed2c3d04561e4811506a214b42c9852f0a02552c55745018a5e0f242968593022a0d440ab83e92c424f1c9c7842b0bc20654300885710be297c9ed933f0c86033c29c850119720fa40ab938f0c0210ac42f93db0c8632b452389750aae32ba280d6c70a023292297c15707d24e32296c15707d24e3408a83510a53014c65f4501812e048208ac3c9022a164c6b1852d079204542c994b10a52588442b885f0bc2297c9ed8501267e190c0678555256e34da296c3c902ae0fa46244529879204542c994b110be4f6c32185491a9114061e481150b26348a08ac053189a0bac1e4811514e2109402985008a3f375428942f58bca532a05ac2f5016914763ab982b1419146e33b869f04361b1a242c6930685064e0c984848a331a049a845158cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x1154146d8610a190a2e2a3828b051a3caa176cf2d066e3c8a157c0530f9202420ead253145e467a066c0cd237a46fc39791b2803f007c05a81d482970ea41d6814a829b014c0dd81b68027014c319813b0366186c31082af056610dc02981b3033a09744c8801302990b7e1ee986512350ace1598df305790b1e0028838855f0c44157813b06220b7a157c9910719028615786228117627c202401399524b5400e83d300262ff404585ed2cb60b1c126986f1485022e2f680a101165dfc57b93110cb20bb2045d87304e2081404583110e3d0d060298cfa84df196413742ef9eea04047734277875e1eda13ac3d12b8109b690b829b1e5d096e877909d043639e211bd1e7066e3f8a00fc01f14a1087e1c2826d0719075600f8a1680f3075403c8b3f07ea31c20f1c65b2931075603c8c9e83772a340ce8256836b0a0c810419187962ac20c0c1d51ba60a3c14a8dd082b7112421d8446827f186c08ac8eb0739007e00f813f276a045450a413f803e0f5451f8a4f04ea04fc1e48bcd140904fe00f83c9022a04fc50a978f147e28cc6a68a74827f007c1ea8a4e822b007c1ea80b5149d007e1e48115148e007c0cc97cd147d007e08a8a3f142a291c18f83f70792524c4788853073e04fc12d9631022a27d43ce801f2dc904fe08a879d001a5b940068a472c6206ec4fb4115948e045453c883d149d045613a93cb148e28541fe8a7911ba0dac53693a7140903862e485bb022a03840c8861b035e161c2c6987881c30d04070861b04ad03860ad813f0b0e185c035930f0a2634b43e6806b0b0e4c3c070415b8302186c0ad81b4831f08f418b4181822a097c70c413f936e04fc0adc433055904fe2c3858d02b6260c0c0813f022a161c035930f0b1616342e385c9055663b44bb83271b660ddc14382271b3635ec22585911b3d060609f858700d64c3c0c084fd136106062c3858d02b700fc0a68995022a17242dd98ef032104fe6e381150b0e16342e485bb027e00fc4cb813f0c2e161c035930f0a2608ec22a811531de06042c3806b261e186c30c829f1b660f140ad845d08b638240c78d8d072a32ba0c7d2fb0fe61f6428c41818b0e01ac9878e0e827f186c17786170b0e01ac9878513027e0aac4c1413f822a063c2c3806b261e11347078d8f1ade369c70884f9094204fc55d41158472161c035930f03022654155888131de115422981e304ee08dc30d86190c2e162c2c685c50b8e17242dd8d9b088a087c6ce98ed074e0c9c1ac8db31b2e04546c242778b0e01ac987858b0b1a389c1f88d75136238bc19383590942378410d8b9e846f265411c82ab1bb2002c7d88659050e174c6d941e388aa162c2c68329122e0fc422282871b65060621182ac80d701ac2c3958d132a375430b80370a2212f44d7877305560034029818083273a5c44341818f9a38c471a8df51aee368439d810914e9056e6c78e0f006a13e411b810680d70f1c0ad803b00d63ef40ac819280d7060424a858b0b1a078c4d18037054a36cc21a832907de111403583f0817702ec01241e38302260a0adc5bb0b8a134434684cd03020f1c13b861b036a056c1b884530f9e064c08890d504be078a0adc61b030206d42dd85c509a21a3424a858b0b0e163421a8037054a0ca43b28db302b603ec1f783f10d0211140569910888b35ec6cf83371b190fc66d58e33066e37fa1f7ce291b520cdc6fd415b8b7617142688181086a00341e3868d0b16161c3b2858d0652186c0da805307de0fc41c6815a87df09043e68e188303076430c86170b0e16342e285bb007e05340c084d103e20fba1f8c587069636846fa8e3b1aee0424c8541818b1a161c01f814d030236f21e3c61b078e63bc0d943c7878e00fc2e285bb09a208f4c4d43c78b8a16ec1e384d1089a0a7c1568db3092a35f46e38dc500d702b403543c78c360bbec7781b484ef0f1c177856f0c2e17142dd85131f7a10cc211803b09a211343e78277025a0fc213bc69304ee36cc2c486e70d96126a221cdb304ef110c6c982771b11110e14182791be10fc648287cd03c50f1e0ec861b0c2e144c01b82a706f60ab40d8803f0c3606c42c585870b1a17142dd84bf029a0f1c94c42ef8c2e143a144c10905f20bbc1b141d58512374a0e9c1d303aa075c87d43ab848e4dd2185cf0b07e23cda144cd890512360213ecf0d06160a0c13e8ef8840f0eac103443b801a1114221843b00f911162218445086e3ef40064445801a10ec2218c848877110c21c800c82f310ec0bc851e887b4a8426a83fa887306ccb2d819f04d110de01f81b6885b06dc0d9803907391066349803f03dd00ae80f802b05061062215cf55246a0a54878441984fa3bd2202c39d03650ed621d83b507b50da6373869306d10fc613b8f1887b710ec222936d04d10f5e26d90ce87771884075c07d01d6035a015c02b1e150ec621981b687570eac1478c508757402c1418ed082f305e40059842814b46540528f2085fb1014afc88a52d3618042ff82fc86fb189cc6e427f84fe3f4a1a6c23906990de6c62816a86e710f44b84363805e14520b1c16300190abe3aa82ae86bf1394152435b90d20ada19ac437006d05ae0b582b284f709ec416421984323f22197c4d92d310c260299646857b3bbc15e42df80a62102158c0fb20022404ba642af87763e6a046c2af011a) (q (ReplayFast.packedGroup 6 0x1d84095801904b9056600c81d7171504ae07f876100de0a9400c830702b2024419182910255056603782a500324f6411240ff8b0e01bc152800d0de25c2c07f841d0842066c0a78947014207e207fc06f001a5c2c37885870b1e0064567817b033638041c48947015202cc3c9958900de0a9401b82a1001a00641c3830723123e0c90b8f2f0ebe1a5407f8159240505ee3788587159e05ec03783dd006e0a8400c8053037604dc0a381e30422356a0f1c1f124ee49d439891b68377014c037800d0b0e5c2c00c86f1159e21bc31080a10f261bbc0bd83dd054a00dc15083c90122274ca4c81bb0ebe1a542df85ef1ab62b84289861d1a0e34fc139417b80de003400c821d00de0a9404a86f10b0e00340bd824b03c60d5c0f984210336053c4a381f98e9e0aba0f9c06f054a0254006824b03c608d402986f10b0e0a8400c8acf0f7a5d2405982c882f70e34064982a82b300d445a93010185031e01980c6816f02dc14640a18de202841c486230f260f3a0a5c019038a4bf40e14111a51e17240cd863916520e2207bc019083e03dc92a40c98ec223fc1c686d5070a42540af84b1268901be037832100de1b9c315833502b101be064823703f2006403740c98c5603241358269016e0444adf814b074206ba0a5c4651f490326064826b04d219a400d98ec8193052c21f82b50191052e14281f3053205ec9b889530766052a0bdc28502de05ea14cc019050a05bc189428583e6056431541f386420f540f98584846f0f540acc30b054a05e41d68159050a056418582a506d2125c1ba8301054a375400c98ef0826484490192171f063cbc7fe8ea082b30c2c152836902b20a6410fc0190401056618582a506d20eb400c850d06160a940ac83ad0752006411b8505261208e41c695a5043d0c2e00c83ad04490c1e00c8bfb17160eb49ec41e380320e1c0a385f116fa16941b8401f86a2003400c801f070e051c2f88b7d30560c1c0f195b9108d0c261e094dc803f0d44006801d00320e1c0a385f116fa0fcc07b841f09fe007a12ec357044906ee00c81bb03e2479419990ee83e3529c8de872d0e7646fa0ebc357012100fe01f81f083773f8c7f2872d1fb9063e0c782ac825b04b44c8415b836e3f6c0d9412d80a62654096800d0c6606dc0d9965b082e0eea0a6c6e7068504b6149812d04ba00fc0dd412d829a196c029812c829b05343478308829b0a4c0a6969d00a626543b0815b0d350536b4e963d00a63a74239814c82b70a4cb4e963d001a014c31986d7009a056c18588e8814b075c05243818032423a1bbc01906e3106c48d8fd882f700640bd436b8032414a1afcf590e763d4a1add2610e764972185c3b500190aa61858bef17e50a4e21d800d0032081c00c800d08760a0404681b32cb6067c154428185024174818828f1dc10a06140829b08150a0681382931dad097eac688c3261d04b697581b28033097c1ea828104be110421d800d00322a6c1ba826b12c1006612f8441025a0062140c25f088204b412f8441087600342c2816f050a0a044af433f866e34fa119c49304661cec3989246846708cc92243018602413a19ec037056d04d609a81ae81430d140504009b08260d4004985c866f02d46f643039e923d1c3968f4a85e73db47b8872d1edd0bc651f82cb148d0bb666282cb191d0bae3158036859b1d5cc1582cc8597179405c429984721152142d03905e23e82140c3ad06bd08ce39a924c82ef05dc39c873321e105de872872d21cd01a6be0860100d10256829825f050a003422083d5087602540bb835b05022f3c11983810d121d8cadc895a82ef025421d8441001a0a140b7849702ed0a169a3825f001a11041ea843b012a0bac1af8381068a0a141658fb30eaa0a644ad42cb8596151a175c25f012a10ec5e3800c859b147405a99088593047c42582c9141202d451442cb867e0b2a148c669003609c2146d37b04e10a2e01a868109f24c12060c029018105de179817705263022119c28b178505de1768ec4812b1104096401385d2109474b8d1502ee314c4b58303002631341198a99012a073c0938c45036e14e409b977318ad08ce0bb8c5306062d8c58582330512602c60e4289826e10d2119c1771d2e314c181842500262d8c5858c4d0f5a0f8cb2d8c1882ef0bdc2128e9705d6004c6ad89e31a2a0ba40bb8ae1012a073c0938d53036e14e409b97731ac505de2128e9705d6004c0bb82330f9241820bbc2f7084a3a5c17580131ab6278c2138177067a1eb45b18b6884670bdc2128e9705d6004c6ad85e50466323c9d58b6902a21402119c2f7084a3a5c17580131ab617941f392cd101505de2128e970026356c21381b7026e235c6a9814702ee084657087ad16d101de33b873b0d3e012c01784a10a3622e445d88bd2652219c3f3970708be118403b815309ea554a0ebc2e916ee08dc1088f5903ae0a447ad8f3d085226a40b78ebf1e82375419b828d059a3d141b8868d1ea63cbc0ac82290466391211bc2e905260a3c13c923922d205bc93f8289007e618411b42898526375493083711bb21a3493a921702b208a475b8289224d075e5bb82e904223d6439886db05223cf40b78dd51eba3d1433f844f066e083c14683710cb61a34bf88f531e4a1a740eb874b1e5e1b1432a823f0eb621943fc8e44851b00fc14643379bb2) (ReplayFast.packedGroup 6 0x81a057c00900f9029e00483dd077a246a050c009036d025634f88210faa404ca7e409180120d34136800c80f70024801407980120af203bc00920c101be14987c480034d8c41b87f10156145c08080c300020b6a033c49507410136004905c806f00245b1403180122f62013c00920b5007e30d81a107b5006600480d6802315642ab8d5a801300440048019001200341b5843f02de087c03c804d0845006603d8090801300647738095003e002405080110032424c8109343015a1b741459076803f0e0403382ea801301bc0088019012a00dc07082ab0012039400f8eb722d246f489380c1057e085c02587ef0fd61f54418865303f5007e072800901420dac04a80e1015e0aac01b80110032007c9939841306a00c40138751014e042403b8de321fa448c06480ad0cf2449203bc095006e0384155800901ca02841b5801f264e00c40579841004e60d43a880a70022006410b80b500ee37ac06440a78022074c00c91351f8603748d4910722f202b497d844f009604a4976401f815e0aac01b80110032083c120801f006200a4062913501ba441c05392fa818b004400c810900ee43f48929123015a19e203bc0370022006405a915d00ee459205ac029057e038a018c03700de004400c8e831c9e3a4c73f80df057e00c43b4401f8482079c0578697055601bc0088019003e3a0c7278e931cfe3ad436e82bf006219dc39d8769043213a423c401f8556006400f9036814f00640089135006e1fbc3f587d51062029c05a82cf063e2be48bc401f8482004400c801f224a03148b2401f821202bc00880190cee1cec00f90fd01821fcc3ec86f8803f00a40f382ab00de093c24a9311003e5682072c009012a0384155803706d602840378011003239147888f591e423c0436e821701ca09041af8f530cee1a7c03b821904f64cf47a240e5812a038415580191e4201bc72280091e02085c01b8f591b4602841b580af264e03247a280771ea50026050836b012a038405782290011038e056972f0ed220dc06e87f1018102be155803700de004400c916b1d723d748e0927f015a03043f58831015e10341628f9722523f3494040e18142006484981350385031636e80c12626343a050c36b00de004400c8095006e02841558e6d2042423c7739037015a03043f588312e5e02bc20682c11eea4024342906c818302b406040b59e4246f48cf80ad05a25cba053c04b03ee07f415f91b68143025401b875700ce01bc0088019038a3fec8108225211e4f64773835906ae40249b580e320d90256033862a803f007c2748349012a000a033c01100320d440a280a701420d440d080110032019c7dd8ec91b5e03841438fe30d2612aa033c3510022006454d8066814f0d4404880a71536087a053c0a106a2004400c8fbb16f23f0a050c13717390256bb281fc809b2bc4026406f80de00647734091802200640b8833c80df00440378091001a00dc15b836b1a8a0044048803700de0adc1b58245012a003400e838d0ec2061c2c3949917b606bc15c874d022902560088091006e01bc15b800d00320dac6a281c4812300640378011028901be048801931de24f401d8079006e01bc99393310cea40dc847908920ee1b7439d88c48123004400c902080f33ef410f406fb1de08fc00880192312452413c8037056e485c01d893d24221cec0379331264e195c90188c1057e5c8488c406fa42e19dc39d86dd041e08ac88c869f043209ec24a84e926225f92029c23f09810046037835100f202d4053806f001a00640298091002212d45b28b1d165e0b2c18f8a8323be0b34a9698bf01ed00460488079014e006402994e1002203946448cbf2a5a0f7c5c2401180f2028404880a729c2025403782a5003a0f242f2817d05e20044947811102c2052a050c0790122029ca70809500de0a8400c8aa715620f7c6e1919e812b014c6ad82ed15c1024603c80b5014e006402983c9012202546ad8b69198a059c0e696fb30b226e46b34095812a01e4053806f054202d400c8b0b066e2fc2048c079016a01bc01b800d003a014c1e4809102be059c5418b6516d21794313862502fa2d545b08a150f162e6409c833e812301e405a80a700de00dc00e801900a602545b28b2f16d2189c3128b5516c2161c0488b710c6e61643be87b90c421e4caae846f061202840c440918bfe180403780370542096400c83c907ca467c92883a50e62214c478860880f3029c037800d00f2024407f85870256340c639816d0c7253840b3814f02b22ae43138b91018905b6037800d054200643f18193206d0566037800d00f231cc681812b01fe024405380370542007400c8011039a293cb7d856130b207c427d8d04825701bc0068cfe81ff01bc15280370542003400c8761321249fc67f90f90d063d748e0873b0e621cf493c928124e25bec7cb82e30156031c1079213180102560539544812301bc006834080f301bc006805319f601e40b6834900de0a9401b82a1001a00641c38095060e485c8c49211317e1cec8e6831f193901e61a4806f001a01e455c80a700de0a9400694e119e6051c2d2837680f30d24053806f054a003400c858f01fe53843b0990924aa03dc03c952d143e04dc04840ff80de003455c40a781fe01bc15280190ec2029c0958159035a05ec70d80a117f505ee03782a501fe))) (q (ReplayFast.packedGroup 6 0x3b411382d882070c5c07640ff89a20112076c28101da03140b181032eaa040c02280ed03e20aa40b681c3094203fa081c10302c507c60b183d70207040c2b88c2a82c703b40628dd5185603b40628433061103fe0b1827901fd070e0fe827903e103b608180ed120a0a120c9c219040a12840c941af835e070c2508216850b040c03b81d3055e08dc373831d03dd074e2b98c2a82070524140810308a202d2013c14b004e12840e9416d82720f4c0b6427b83fa0d8c10e41ef876a0a120d1c135094207ea003c1a30712001c829406180f21a3c1484007800e0bac1b54007823e02840f78061049e001c62796c480c30184228807883df09ec16880c4823f047c1e341a384ae186c0d181a10c6618840f782b2878f212c0a4436fad7e01ba137c0fb0766092c1b783c7077a3da20f7c0a105a24a4c99882d1025a1a64bbf815a834706840cf80a103460b4420c81ef04de09321eac3af046d0f4e25081d68013133c004804484bf1c3412f43cf9ed203f476c43c9894201121d1d3cd30510a4603c98810189021e0438044829328cc53a8a79029229ecc0983a2829305241d1416b890e01120a4c24f07920524182990b0ec205aa0a4c3c9140a0a449d5814887930f2c52341758be6011207ac17505ce270c07a40a780aa0d02006c00d014d063e006818e84eb003413a42df801a0b7a1a5c00d0695065e00681968577003415d41f5801a07d2104c00d041105960068164878f003450743c5801a3c4a1e1c00d0f190f060068bca877b003448d43bb801a21ba1d9c00d12510ec60068d44875b0034c8443a9801a58ba1d3c00d09510c6e006831a874b003466f43a3801a293a1d0c00d19d90e7e0068b36871b003467a4389801a1f321c3c00d19d50e160068cfe870700346794381801a340a1bcc00d19c90dde0068aee86eb00345cd4371801a2ae21b5c00d07190d9e0068d0486bf00342104357801a30a21a8c00d167d0d360068b3a8687003459c4341801a2d0219fc00d19f10cf60068ca0859f00341c341b5836a3b9a11bc00d0f8d01ae2c3806b261d03ae6ea81870c36185431081a101d505ee0bd8237033a068497e408d85020b3c0464097812e011219ac4cf0089026e04d80448667230c02243258d7609fa022c0451a3d05cea13950a808b011401b8b4c808b011452e8333172e348a022c32506660cd40b9833d1a360114a078a94867b05cc2cc833282e705cc63c433787da25f219ac33302e60cd40e0833709062d446024337866607040b983e918090cd64a08332864b0c94692432196a258220b9c3251a4a0ccc6918321172e05ca190d3ab169905ce0b98809066505ce0068ac5008a03441908b4d02e64eac52e8b4d01a630ca0b9c1731a450c869d583351a4600341908a5c866b346c2b08335116262646914335801a0ccc9d5881d158a2d34bec8cad069651420bec5e3079605f2192c3250667003466d43259a3e348cc098c32864305cc5a6431f801a3f9a18bc00d1ee50c5600687cd00ed0c4e0068172861f055c2f297468617003467d42db801a31ca16cc00d062d0a4e0068382828b45d416c40e5801a106a052c621030d01f609b80a0801b0a4c03e800d01230b6c0a2407d814a10ec03b807d03420394048400980120d9a184c0091e7d004e004801285030024140415b8012056a183c0092a2d09f6004827c8553002415442b380120aca0c0c00903010c16004983c86030024202402b801200aa178c00908550bb6004842c81d70024075408d80120232175c0091f710b8e004852285b7002421c42d1801210da167c0090761022e004808a859b002461c42c98012455a030c00900c103a600480e8834f00240d342c580120c12160c00906290af60048f9e839f00240e742b980120c92010c00900410ade0049114856b0024c4840078012001a0d5c00903550abe0048dd28447002411142ab8012135a152c0091431040e0048102854300247b3429980125fea14bc009096d0a460048eba851b00246aa428780122882142c009090109ee004837884e7002423b424d80120932136c009094909ae004899484d3002466e425d80122162127c0092cb5092e0048fd4848b002495842378012126211ac00907a5089600483a2843f002477f421d80123cda10cc0091c45085e0048e208423002490f420780123cc2102c0091c3d07f60048f3283f700247c241f9801248720fbc009245907ce0048ea483e300248a541d7801246320e9c00920ad07360049228838b002488d41c3801238720ddc009245506de0048f3a836700247c441b1801208120d7c0091ae106b60048dc0832700246b94187801206ca0bdc009036105c600483c282df0024751416d801246420b5c00920bd059e004918e82c70024720416180123b5a0acc0091eed053e00490268297002472e413980123a2209ac0091f0d04ae0048ebc825300241e2411580120ef2088c00922a504060048f7881ff002474040f780123dea052c009001a01f40d080e505260292072c009001a10cc0d8407d85260394006807d00120c3c23540e581ca002414b800c81cb002421b8009056a00346ec81632b2d01f600483b100f9038e0048485120a1b8c37289690886188a070c29b24d9007e30a801e81bf29246ad40d780124162064c0091de50316004816a81830024b2340b58012) (q (ReplayFast.packedGroup 6 0x4b24345909326620cec7fd40018216008c3278dcf00ee035c77380a1056e000484785110e720a6c279908903e6000c01e87ef20ee4bfc3408035252e34c2000cee7022e3dd40558d331ff6024401982a3018640843f7800121225c3c80482d3012a422435183ab20a5042e06b8ee701420bbc0858e6d30d2414a0acce7109b607ca06bd08102b207940ca803f1fea035c19c8fa70762412a0acc1e5041e00fc7fa823f01ae398c0ac8213200a1aa49b982c483cb090c80b80d703ca0a0c1e0823683cb09fc816906303ca0dcc83e41e5807e3fd411f906f048603240f2881f1062405c0f59363200a3dac1188159045e052408b428387ba0e4c15a807c84ff00fc12182e9018908fe01f8243018a08fc1848283106e1fc413f84e9007e3fd412190171f563b72141c03f1fea3b741219017015a08fc34580c901ae1b448028acb20fa0cec415907e847f09fc83c8023047e0ccc1c4908084ff00fc7fa830101ad08fe01f8ff50cfa1b04121803f1fea405c0d88edd0d2208fc274827e847f00fc7fa80d708f2010419c8fa6807f090c80b80d7007e0a0c76e403f847e00fc11d8243202e0ab483d86dd1dba02b4145932720dd00fe825830302b200fc0504303847e08e49934159a0f2398c0ac906e847f0c0c11f80068613091c825430181424b24162c33b20fd090e01182431fea035c196903f016e061a121c2c5053e0a9c816830320f6001c1218300858b0b14482907a847f08fc825430395b6049a180c73d186d0be603e82eb87960dd2171c1750c950b2ea3e807c84db38fc72b8e4b024d063e0c78126814723ac0514195841e001a0abc26d02ab045403e4153847a006203ec33d02ae0554171833d18d2065403e82e7165901f619e82e318d20b2c03e815305950b8e66482e3067a055459742e3a7560cf466680231c6e3322038c0710f02156c36088a910ea4fe4c54860285af05d416b42e1836e1c32165cab1059604b465f42df803a022a041c08301150b2e1658ab085bb052400342cb85960c1465d42cb814204dca0f8cc884af07342ea41af84ea00220cac195197e32ecac58cc8832b0c1465f81af1561062e09480970315054e0a993ea80fb055c1f482cb00fa0b746af819504ad0b762eb85e905af06dc32542cb835e32fa13cc29d0e1a192c288850f02ea0d4c020821c835f0b2c0ab801304f1055e01b8b2e804700dc011409381260fea011c023070905060b585348047008c6628b69028210446294023804606bc0ab831f191d055e5b4814102ae302a0d7c1af070903ee07d8c2685ab03ec2bc42bb81f6406212dc0fb04b50abe07d857a81e303ec07840f381f603ca154c0fb1319052607d831a824f049c0a4412182420522092c125029107f60fe814883f707ec0a440998132052204bc09702910a762b98148850b159c0a4427b8ada052208dc11b0291046608c8148823b04740a441f38622052203fc07f0291039e0738148822f045c0a44107820e07ca09fc615027d06d60da807684f30fa418741018bb2040204ac215012909160ee843c834f09140d342698576040a05bc3b9016d096e24a857c843f125423a421d892a11ea10dc4950dad011626980448433132c02242178ac60112105c4bb0089081e25e8044840b1194022420188d201120fec571008907ee2b5804483eb12bc022409981320112049c093008907c6365804483df119c02241ed897201120e9c4c5008902160428044839f17bc02241cd891601120e2c4890089070eb798896835f2da40e1814196d206bc6b14023870a2da40a0863b0046070e0968c0f15c106ee0e781488283356c6b18b691ace06bc17e8c528113096c0a08221011106de0228575029106ce2b78044835f0c4c0a441a39e82597c7c74123834640ca082c105024605220d1ce6902123b8a0c9c35d2cf9063e72b8adb02163b4203ac4cf008a063c0c980751d19064e24e84a31d15063e267804523563a3c24f91a283070f3c72f416581fa0c0a0b1c3cd0011056626783c8828b15a4022413d85be040a09ac38920a504ae0188369040104a62fb80448223068409441079c860a6c757410382ca04f40c181f482031894a8e40ed83b20b4418040eba5d6061a03dc2b70a1d01d68d084a123550126ad18186805f0e3c7d94009820600bc02480eb00f6002403b81d300ea30aa03dc02f00921b9c23f40758dce03ac2b88045032606bc0f78236805f05840178268809f03ec18b4049803200be07580ed020600bc2268008805f14e407682e903c2012437a807b053a20ec465814b02c6087c02580eb03fa00bc07d811b0256051410e827b0942086c03a87e12652013c3a2407b81da052c0b1804900f6063c07580ed00120404081811b034504063498045062e03ec08d857103f604d40ac870709860be408082d5036501ee0a580490d26058c07580fd0292041c0e18009036e01142b884c300f606ec17082d3022106ee07e820b05c506de0758026828b063c0764107920a01260a5816301d6070c076804d001201dc013804903fa07140e683170436012c014804501f6046c2b5820b028a07ec16e81bb21ba07e2024c045062e03ec08d856b0092041c43687e9036e04d40ac821b03d906de083886d0fd262bc10782d8809300bc095821d043e012410d82d7028a0b740db90dd040d070e22680ec82c7) (ReplayFast.packedGroup 6 0x47a012c135030e186c30a836500bd003602380a1041607d41038011016607cc08d838900ee022400681b100c6009490b8e5b21a600b488c406383ba5f841df826705f10096023820b0022081c05981f306d500360088047040e082c059811b03e60284020803703fa07d4151983f028e050c164824f003a00940318169026600345c4829301ca045414640b384a2001a058c58716de26da039c35f020643847a08f8f249640ec756406b8c4206840cd83ba80b336846bb80fd1b49011e02386910a1611e4183821e808f011c03380a0808f00440d88187016e030201fc01100f100f6059805101e5005629582ae80231a64021803f08f2004415680150416481c01e4015808e004401f90d503b2010c34c958d002a11e40e7932730a6295428486e300b201cc0e6808703fe0c9c088803700fa03940354073873a02ea02cd853046a073c0e6808700b20114127818701d601f430a819b157a0ecc035c3892d59011e01f958d0d32010c23c82e105ce0044156932703b208d412f8087028a5c1408f40118d32010c01f84792b1a00441709327002207cc12680b103b2010c34c803f2b1a005423c81cf00d603b403980e7039a016402d804703e2082c1c48d99019a008a023c24d016600dc12a8023008e093c0c381090c6e02dc1b0818881db4c9c058801100bb07cc08f4047804608dc02e4011816207640218699007e563400a8479039e4c9c03580ed053e08f4113812702c20044763816b004a07fc2e78407021d004601181d9055e004402280471cc607341ce81c3021905860b08165806e5c120b0c015039e18d40b58409008a255c2928235049e02943798052824f00fc021869903b24c9cac68479016203b411e80150592049a00ac01502860892093c2e7039e00940e68045028a5c140ff810f849e03d607283bd030503b600d80b1807e563434c804308f24c9c0ec8087046900fe01f80a080bb1c9c0f1405380b601f47fc83b307aa0174b56403f804603b434c804301624c9c03594c90b3608141278187006e029415b8615007e142c02981f304f201fc126811f05563fe409e83b307120752029c1870c2a029401b824f00460764029801b053e08e411e822701ea173c08793a90966049c86e8183263e0ef2093c2b105e5043e12d8389091e09a40ff80e5030503d603e89571ff203d4bff80cb81960ecc1ea96ac80a700dc0ec823b0456014c028813f049a032c08784b304dd043e12d82ab29c900fe05880ed030e53241028023264e568c156810f0abe00fa087c07f024d04360b2810e816302c434c8043021a4c9c0ec8305043a022c04d83310472006a058d32700861a640ec81bb03e6563410e80b0822b04548a0404bae0a012a0aec38904364222037c3af00dd037e14480de822b096408a4155882a01f208ac11500fa0e541c991c4829f05bc25081f8829700e409f412580ee068c1c88f811e4a03f474c410182020552064c1d9069e06c2015c27d00561ccc0644101824a140a06fc7950202037a092c393072244f2008c023002215340c641238ab615146a0410f9f2a3e443968f92821b04a42f8821c821303941de8729046503c632580d70abe05d2058c097016102d60ae8256816307f40934095825a0284386804102b502460968389009704f41dd81a2808f0714022401b8162001c023803d0046043c00d81230096024408f8021012a09341408471016607a40f38241016a36dc76890310db603c4a7b902b039636dc16a8e710cc2183c7f4903527ba092c1d640f18c66139c0d98e710d4e1a9420380c39ff203c205ac1090e623b8204ac023000e1a4c48280b503ce0254084830d01860434092986d0c1e39c40d941259dca5dfc1d64095816a065404a410f807a043c058411783220dc2087c647063102c61c48318812b402c7ff89231da1006e0258091000e00f408f8021021e1a4c27081e7054e0c643508521024a025400d81750711006e35086e10a56006cb79811728e61c8435580fe812b1a4c28596d88037055c03e801b035a0e4c6da401b8a560174058801b012902c61a28329004a1d5405893592db101761a2801500ba016419181931cdd049608f86930dc214ac12d86330c8e03b4135836f1ff1045e3d587af034e1b0c0b8410f807a047c2958091000e093414096fb03ce5c1412286a10631030e08487351dbd012e003804b012302447f58079029e0cec19690352af2408a048c00700f2011c08481611d960cec1968ee52af23b4a023c0911cae052c71f828f03ce030c08780470096394a087c24105fd043628594f68187399c1268e57007a047c0618d430246042e39880228187399c72b8e65015b1cec01140479cca395c0a58e3f051e00f40ca82a71caa39b415f80ad0d3e0a3c08f802100461cd4091852b0d4214841c9807d10c6098441a83490faa06acb7e8047004a02569de80f0812301e4728814b06760cb473595791cb1012e11482fe807b035c136818f021e049a019c3890003035c0009037006604347734033800200a60108127024a014417640018216000473680331dce048401492f7204206d405681f3055a030c7fd87ef0fd62b543f290890d0e08c4804936b03d6012c7f890910d46077a019c0d70216008c84787392112000473680771dce028415b829b09e614440f980030fde4bfc40990770082)))) (q (q (ReplayFast.packedGroup 6 0x1460ba8218804b009403e404fa96e01f2025c0e900f9012614c807c80830e3cc7e403b871e5bea01cd78f00f900ae127807c80530c7c03e4027871e1bc200fd45100f9006e1c78270802f068403e400f803e002c001801b036604b4014800f002e009c1bd84df0a25005e00f800b06a60972007c017001e03ea013c003003606cc09680290552083c0118041004e08ec124804f09d200aa013c029004e00e400d812d0bda056a01cc01b00824ea2013c01f007200ec01340418052006c323806f030e052c0504029803604b41738565036618cc00f800b00060074014864704ba093c05082c904d60d4c1bd807d026e01bc06182a10096045c04e806d129a30fa014c029003e04ea014c01b025a0b9c2b281b300065c141509761022d009e14b80c48037007c0058003004e0074014825d055a001c020801a8053007c02781b106f60d4c01480a1003a009c0c3804903a600e409f806f1ff501260018027042e00a401b97051ca23d7c07e8eca8083021c1764029803e002c12e824f059261ec0f080c50052000c127807d003e002c01384e90292083c1618389009100a60018037049e009c10b83dd029201040728029039a021c0ff404f803e002c12e824f059261ea024d24103ee0e4c8ae404182ca000a014c037003a010429c800305da00a41504041803a009c020801f006e04a4005818704ba022c127861b0c2a0d4c1bd81cd016a03fc20196bf0411010604282de804f000c020801d004e020c16e40418712009c00180a1007203ec02896c3004e000c12d84dd003e0aa4107800b0a26008c27482ad05460924015d0891ff640841928ee6804f000c1c480b30712093c00f81870592029401b800b0006096c26e85130a56006c15682a304d203bc02d802a803f000c004c04f0119000e00181fd050a008c0c3824f0012007c0648027023a00b6176807f000d009e03e803702c60d5c1a0808f070d0026001800b04ba0dec1a98187033e185430d80a50142093c01b8009053a14e4c3d80270566001c01082d1073a01fc08f805b00a609540c28389062a09a401440278006093c01b8009053a046c08e802d003a009c11b8072804f000c005825d06f60d4c0528285053a009c4bc838904ed009e001800b04ba0d4c1bd83af005a07cc08e8187033e093cc3d80a5006e002414e828503fa14e433180eb008204f4024808b0052009a020c07d0d5a055c1ee90dd00820224175404989221efc359820301c9010616687b3029e0842018c2fb16c900a603e804b022e0f2c17a830a80130024014802d00060a740038241026900b6001800b055a0972014c003001207f401481f3043500ae035802c805300240c3861b0c2a18840d082b28013000c14e80290012031401882370c6e007c0c0845700f100262188009005200ac07181a104e900ae0bc824c805300a40a982d88053000c0fe868709b605340ef823d015d000e024802900060164020815900520b6415b80470a1d000e15b80030a1e093c0d780468007000c01480231a66061c15b824f033e143cc3d802b008d0166348807a8007000c020c3330065000e014800309ba531c28786e10d2211b402c81f30546061c050824f0081000e64a80810e4a016400186a312f21bac1c54059830e028415b95a309c209e2001c38900f6020464a8003030e028412782ed033e568c394807f0dc20102001c07b0102008c274807700b23acc9358f4d0d761b0400184e101c1000e00880031fae43a202cc1230045012e1c7817f0681011e00580470065010603e86150c36010401b8067043a60ac2cd801d073a014c09080cb0145011e0058094805b3d049298ead224243841db915a804b068414c400b804a0b9c0054025805a011c00581b7028a082c0088025054a06c2012c025004500b61648011049e61ec0628047001606cc0a2824f036e07d4103814905ce0284b82805f307d0096158970505e500369da807c8017002c182800d06d60044143800b0022167c0bd400d8022011c10381f504160034016800b040a161c0d882af004a094c03181870c6a187c31081a1111a14da012c00b060a00340058047040a0abc31a8023002200b40d88587041607d40f682cf06c2093c01b80a5054a04f41c480248017011c005804b042e02da025c047001a00dc1038459055e5c14100804b0c6e184cb79815b01220e2406f8e388097002c0068047005a00dc00880590362081c0c38621034222341c4804a8017011c0f78659002200b40d8800d055e18d400597df136e10d4680400b802200b432c81b10016093cb62400b849e196c02381ef001a0abc008802d00f2052401b8fb30015016610380b1042e0e24b828058801701f410b820b03ea081c0f681b10de214dc394800b08fa254406083890249030631a83b301ca1ecc30e805907b20d841b640bb9cda3dd41728ee6816f2dbc050402d871200b202fc01d046a07fc07a402d805a142cc1f80a0805b011c016850b0d2207d402f87030dc2138a059cee71cda03f47ba405f80be011c016800d02920a8c2c3820700ee18d4285820b03ea07b40088edb00c6094c01b8187033e01ac0d0819d01de04047fc875303260caa031c05b03b608d202fc50b0d220044148402d801a142c1574025a496494c3969250801b011c0fd81f5040e07b40088037001a00940f980c52dde) (q (ReplayFast.packedGroup 6 0xd60128367070e00d401d805306e20e241c083570bd6054407783f9003d00ee01b8340806b005c01a803f009202d4182807d007600dc1a6835106ee5be40658d208093005c09f80458162035a01fc025074203441cf403b804a0e340688342806b005c0298095006a005c0298095024e0c14029815f031604dc1c083830752235a01cc01707ea57a40974025802e00dc3ce802500760dc40cb812d0616189c04a81bf070100960128037007200ec0284039808a018a012c059007e0094024804b070200e4185835705fa0d0202cc017006e0b5c03183810c4e02545ee83570682040c452403f807600fc028c12d06e100fe3ce8237007d012e024830b002e189c1ab82db094e1dd42008341022212b42ec8382809300ec1b840458682015c1ab4043808a002c07f403f802e02443ce807107861c9c937403b806e0e0401d80630682045c1ab403b802e0e9c1a04035827e035a016c12b0212423a014c0170162050c06b402784f6035a012c14505c500860488126802f017c01b8049002e008402c812d00dd0086c05802a802f005c02481510bca01ec0098020802f005c013802500924a444528073020601ea012c0250c7601240168029010100b603d83e30c4a066447383cb01e10096012801700920364013c0b700de007600e81ba804b009431d804900e608dc0348539000100960128017005a02dc94888b110c2009c03d402d809606ec0374027810a10ba010c3ed2e8d006e033824d00f2004406e84ef003604d4930810b24c6350c43b811e8037019c03c801109de0374126801b1eb202b40858f531eb61a3435186ed1ce207ea00dc4f9211d006606b811d004200b2006c12b120a0a8c01d400582560a8c00289051fd5001609582a31da204ac37382a30d6a006401a80190cfa241409582a30d6a002c013800d01520012006c67d0d6a2b5406388a31d0e0ce4196833b1c9a3a14748813106b24d52002c12b0546006400580ab001a0014815400d920a1b9c09582a30d6a083c110808b114639240fd97232dde006c00640058156001435a812b0546006401f84a11cad00fe0958905054607ec41c8e490077001c12880372ddd009e111813902da075c16380c6803304ac151890500c219f4482812b0546006405580c7041e022c04b836b0571006609582a30032009c07b811902cd009e00c812b05463d8c09582a302320cec8d84019815e009c00c812b05461b9c482807f216e075c19d832d234e55e48b9403580fe01d200cc0af004e028c01a91a5003200fa01ac019053e009c152809d014614e492f813b009a0ce419d8fdf268649ea00cc03301460274013801908520bc46ea925e803300d4051804d004e14e435a82d900323d0c14a90e30476041c2518334803314e40908fc5003100d601380af014614e409191a5085201e434c8043081e041401981470131009e05780a30a72009c01a803b024610a47be8a631e3500ee01986b508b214e424e8335006a026416c4035804e14e424e867b014600d47ac82e30711009e24e867b015e027409582a3006a009c78e4035806613c401a8fc0804f04ac48286e705461ad422c8539093a0cd405780c101d6009c4a8897902d6014401483893062441c79090bf042a13c4161402781d6127429c803b12f2009c0a0407f8d22030203ec12901362492027c70f011d00961f483e700f9005e03f8017019200cc012806f02e60f9c03d402580fe005c01280b7095a0404024402580fe1764012807300fe005c05c8101009e0122012c07f002e0324019806907d601240b9806f095a009203fc05900fe0b9c024407f802e0fa4064812d00de0c8403f412780e2035a00bc017010201bc096805900fe04f4096838900fe016401c801f009201cc17e807a804b049c05b40038006009200ac0030029051e00184788287000c15d413f80060e62038c003055d008e038802280c3000c030405780ae008a09ec17d004504ee0bb8022826b0d6c01141339876008a097c37d004504ae0018c2a824f06f401140f981f2008a092c003098d048e0978022822f4ecc011411586aa008a088c1c90045043e4398022821b5f2c011409f813e008a084c0030789040e60a80228203166401140fb8c16008a07acb5f004503ce001822c81e362e401140efa8f6008a076d4f1004503ae0018e0c81d3000cc2940e58006616a071c80500450386bd9802281bf18f401140d580065b62066d6230045032e35f802281930c3401140c58e2e008a061c6f7004503060018702816f000c69640b58a7e008a058c551004502be39f802281471ce4011409d8e66008a04ac555004502462ac8022811f1d14011408b8d82008a044c6bd0045021e38c8022810b0bdc011406b8e92008a024c00316a9005e0018d3700d60b9c011800300d6020c186808516aa23b45d095e31a72051400b815504d60122042c00316260704603406b800631ec011800300fe34c44ae8c3530260f8403540838066035a040c00318f501fe0018d3680fb000c58240338046157c29c82e30065003e007835680f7000c61a4073800634e2037c003159901ae0148d3880cf000c09580d480c7014c1a6405f80060de202dc3ff2a4d014e0018053074901660018d3080a7015419f403180620c2a007c37106820e8c64840038006003c000400380460e24001800f01e1) (ReplayFast.packedGroup 5 0x6c0038009002a035c08d811d00160e247738f7520ee02ec02f87eb211e20c407582a312f240849b19090801b01a40074007800e003412680a101d200ac01780130579001e0048007023e008404c400d8012005400d800d120a004400c8389002d006602c80710031003603c80090dce03cc003800d007a026200dc053025600ec0264015808a01446a04009800207ec004803f0029005e00d8016801f3984007407d866e003a009c013001d01ee197801680ef0b0400b407581f2003a020c041001d01ce00b80fb001d01be07a800e80d32eb4007405580aa005a033c0e3002d018e070801680c3545400b405f89f2005a02ec45b002d016e313801680b3032400740538186005a028c0b5002d013e0588016808b025400b403b87a2003a01cc3ed001d00d6042800e805b10bc0074015801e00040fd80c9206e00040fd8149002e00040fd803b041e002c00a819b0c6a3b9c15b80a520ee422405f8947089e13e433d908f055a0a8c7fd92bd20420744a7e8915103e209442a802d212214ac06a81c70166197c049402d8d3a1b7c36486550eb203948494015802e00ec000814503f6005411b8039001601140758051055a0a8c0a48273006a083c05e80bf00ee41dc8448dcb1ff6408484884f709da53f436f881f106200b413180c516e1011600081fb028a005411b908f002e3b9c01c800b008900e600b812b018633ba00ac00103f600240078017000205ac0a281fb007600e400a800b019214e41c4812530fa22c44558801119e044c0678017000214e415b90770a6e13e4027401580ca03f402183890b8202947ba80150f6d014600780c9206d012e1c49036807700dc01d404589f241da01fc001028a0e2201dc0010a7205140fd820b05ba003c00b86b501920e240928627019a22ac467806b0dea037412397e4807300040a2803587123b9a000c001010600d416b8388806b011400b402d8dbe4d8c01682648033006478b402d801e18c40cc97d907362052012c3cb001d007e073962a8033005cbfc91ac801f005c00780350c7602541c480d7005a423c005907709f23b9a007c017070200d404a85e32d2e229452f863b0076003c012812b07120d9c00f82db06ae045402d813306ea033c00c805c806b005c1c080550075003e00b838100762e9c00b8035007606e40078052806b00ec01a8025025a014c01f816b02520d9c1a580391b9a567c16d403f802e0e04044803b025a014c04a862717ba22a443a88a7257e0574182803907060b6c1bf810e806b005c01f80350c76029c1c0403f85ce00d600b803700c600d416d8387068204bc4528a5f0f060d5a010c021002d))) (q (ReplayFast.packedGroup 4 0x35c0059031199e04747334009800a001c0018001001600246a8805d20e5001601a80070002002c0028003009e00246a8805d00ee232c035808b176e07cc8154009a12a00c40154005800e00d400680eb0006013c02d889901be03b408688ab000a233c047870f00120adc00f820d068e07cc5e04009806a000c027805b113222ac467808f0e1e00242f0807501da015c6b480250595003602480028013006c0038b65000600d40048a8300462bcc0f9804a8013000c00e80a116c204dc0304007825a18ec001804f000e009c00480550072352457180db00f50026001804f000e009c5ae807316d9001e001804f001e01b4004803501a6001a004c00316da01bc020802a800f00e40d440038012001c16b803300b2000c032800d00320ac400881130ff6297c43f807d00c62d7200cc2e7000d00360018065000e0b5c02c8033025a002454c8c3f05ce0ac458584eb0352027c38781a505960032001c0070c76000c62b8055002b0b9c5854003800e0b5c00480150006069439380372e0a0ac47b84015800e0b9c0084003800e0b9c00382d700b205d431d801b00120ac400a805516ba021c031806711121ad44308043005a17141ee80410005005600382d700122db46a4807d2aaa018a008c007001f04b431d8a8300aa2b8a003c0090042) (q (ReplayFast.packedGroup 2 0xdc004800516160004032839680030e2400980010016001c006805b0006005c30386f501bd00360028c4c801300146268009060a001400180a1026e018462240099532001601b8004800f00a400140058006001c014801b000e0014023838920ee017c7734005806a000c002800900b6037c35a8035009e) (ReplayFast.packedGroup 1 0x8005002a0004002863b00aa315a000c00500060024003800d0046000400d81f317050006046800d00b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37160 : (runProg 6 (evenMask 217) (s37160,get4 s37160 0) p37160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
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
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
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
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h62 h64 h70 h78 h80 h87 h90 h110 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,(R (R (R Z7310 u16 16) u28 28) u80 80),(R u1 Z3 1)⟩,⟨Z971,(R Z4747 u120 120),(R Z7752 u28 28),Z971⟩,⟨Z1590,(R Z5521 u87 87),Z1590,Z1590⟩,⟨(R u45 Z2301 45),Z6522,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z174,Z3682,(R (R (R Z7387 u16 16) u64 64) u80 80),Z174⟩,⟨Z1102,(R Z4934 u124 124),(R Z7852 u64 64),Z1102⟩,⟨(R u43 Z1789 43),(R (R Z5696 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z6809,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z357,Z4012,Z7503,Z357⟩,⟨Z1215,(R Z5224 u87 87),Z1215,Z1215⟩,⟨Z1967,(R Z5785 u120 120),Z1967,Z1967⟩,⟨Z2779,(R (R Z6958 u64 64) u70 70),Z2779,Z2779⟩⟩,⟨⟨Z605,(R (R Z4508 u62 62) u126 126),(R Z7647 u28 28),Z605⟩,⟨Z1456,(R (R Z5337 u87 87) u124 124),Z1456,Z1456⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6042 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3047 u124 124),(R Z7127 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R (R (R Z7331 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z1005,(R Z4810 u124 124),Z7772,Z1005⟩,⟨(R Z1622 u87 87),(R Z5544 u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2327 109),Z6582,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z190,Z3739,(R Z7413 u28 28),Z190⟩,⟨Z1123,Z4994,Z1123,Z1123⟩,⟨Z1853,(R (R Z5715 u62 62) u126 126),Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R (R Z6847 u28 28) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4200 u87 87),(R Z7545 u64 64),(R (R Z401 u70 70) u80 80)⟩,⟨Z1270,Z5258,Z1270,Z1270⟩,⟨Z2022,(R Z5813 u120 120),Z2022,Z2022⟩,⟨(R Z2834 u120 120),(R (R Z6981 u64 64) u70 70),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4584 u62 62) u126 126),Z7667,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1488,Z5385,Z1488,Z1488⟩,⟨(R Z2202 u110 110),(R (R Z6098 u64 64) u70 70),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z3234 u64 64),(R (R (R Z7178 u16 16) u28 28) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R (R Z7351 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1030,Z4848,(R Z7802 u64 64),Z1030⟩,⟨Z1664,(R Z5572 u87 87),Z1664,Z1664⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6722 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z263,Z3810,(R Z7434 u28 28),Z263⟩,⟨Z1150,(R Z5025 u120 120),Z1150,Z1150⟩,⟨Z1879,Z5746,Z1879,Z1879⟩,⟨Z2647,(R Z6902 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u78 Z486 78),Z4268,(R Z7589 u28 28),(R u78 Z486 78)⟩,⟨(R (R u26 Z1328 26) u28 28),(R (R Z5275 u62 62) u126 126),(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨Z2053,(R (R Z5845 u62 62) u126 126),Z2053,Z2053⟩,⟨(R Z2861 u64 64),(R (R Z7015 u64 64) u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4666 u62 62) u126 126),(R Z7687 u64 64),(R Z749 u16 16)⟩,⟨Z1515,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1515,Z1515⟩,⟨(R u107 Z2229 107),(R (R Z6260 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3300,Z7236,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R (R (R Z7369 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1063,Z4878,(R Z7829 u64 64),Z1063⟩,⟨Z1755,Z5655,Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R (R Z6772 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z328,Z3862,(R Z7467 u64 64),Z328⟩,⟨Z1167,(R (R (R Z5052 u62 62) u120 120) u126 126),Z1167,Z1167⟩,⟨(R u109 Z1925 109),(R Z5764 u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4404 u87 87),Z7623,(R u107 Z551 107)⟩,⟨Z1392,(R (R Z5301 u62 62) u126 126),Z1392,Z1392⟩,⟨Z2069,(R (R Z5868 u62 62) u126 126),Z2069,Z2069⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7054 u16 16) u80 80),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z883,(R (R Z4712 u120 120) u124 124),Z7718,Z883⟩,⟨Z1574,(R Z5484 u120 120),Z1574,Z1574⟩,⟨(R u43 Z2247 43),Z6386,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3351,Z7288,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R (R (R Z7319 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R Z985 u87 87),(R Z4770 u87 87),(R Z7757 u28 28),(R Z985 u87 87)⟩,⟨Z1601,(R Z5525 u87 87),Z1601,Z1601⟩,⟨(R u45 Z2309 45),(R Z6534 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z178,Z3688,(R (R (R Z7391 u16 16) u64 64) u80 80),Z178⟩,⟨Z1106,(R (R Z4950 u62 62) u126 126),Z1106,Z1106⟩,⟨(R u107 Z1818 107),(R (R Z5700 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),Z6820,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z365,(R Z4040 u124 124),(R Z7512 u28 28),Z365⟩,⟨Z1219,(R (R Z5232 u87 87) u124 124),Z1219,Z1219⟩,⟨Z1975,Z5791,Z1975,Z1975⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6965 u70 70),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4548 u62 62) u126 126),(R (R Z7651 u28 28) u64 64),(R Z612 u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5361 u62 62) u126 126),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6054 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3076 u28 28),Z7142,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R (R Z7335 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1017,(R Z4816 u87 87),Z7777,Z1017⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R (R Z5549 u62 62) u87 87) u126 126),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u45 Z2334 45),Z6646,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z194,Z3760,Z7419,Z194⟩,⟨Z1130,Z5001,Z1130,Z1130⟩,⟨Z1861,(R Z5721 u120 120),Z1861,Z1861⟩,⟨(R u113 Z2605 113),Z6851,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4224,(R Z7566 u64 64),(R u1 Z414 1)⟩,⟨(R Z1305 u90 90),Z5263,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2029,(R Z5819 u120 120),Z2029,Z2029⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z6996 u28 28) u70 70),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4612 u124 124),(R Z7672 u64 64),(R u109 Z663 109)⟩,⟨Z1494,(R (R Z5395 u62 62) u126 126),Z1494,Z1494⟩,⟨(R u43 Z2211 43),Z6206,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3238,(R (R Z7186 u16 16) u80 80),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R (R (R Z7355 u16 16) u28 28) u80 80),(R u1 Z89 1)⟩,⟨Z1034,Z4861,Z7810,Z1034⟩,⟨(R Z1674 u80 80),(R (R Z5577 u87 87) u120 120),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R Z2482 u110 110),Z6736,(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨(R Z271 u14 14),Z3826,(R Z7444 u28 28),(R Z271 u14 14)⟩,⟨Z1154,Z5031,Z1154,Z1154⟩,⟨Z1883,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1883,Z1883⟩,⟨Z2652,(R (R Z6916 u64 64) u70 70),Z2652,Z2652⟩⟩,⟨⟨Z500,(R (R Z4306 u62 62) u126 126),(R (R Z7596 u28 28) u64 64),Z500⟩,⟨Z1360,Z5280,Z1360,Z1360⟩,⟨Z2057,(R (R (R Z5850 u62 62) u124 124) u126 126),Z2057,Z2057⟩,⟨(R Z2866 u64 64),(R Z7023 u70 70),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4684 u124 124),(R Z7694 u28 28),(R Z773 u80 80)⟩,⟨Z1519,(R (R (R Z5429 u62 62) u87 87) u126 126),Z1519,Z1519⟩,⟨(R u107 Z2234 107),(R (R Z6286 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7246,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z149,Z3635,(R (R Z7374 u16 16) u80 80),Z149⟩,⟨(R Z1089 u87 87),(R (R Z4887 u62 62) u126 126),Z7834,(R Z1089 u87 87)⟩,⟨Z1770,(R Z5660 u124 124),Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R (R Z6776 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z335,Z3868,(R Z7478 u64 64),Z335⟩,⟨Z1201,(R Z5194 u87 87),Z1201,Z1201⟩,⟨Z1943,(R Z5770 u120 120),Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R Z6933 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4412 u87 87) u124 124),(R Z7629 u64 64),(R u107 Z558 107)⟩,⟨Z1398,(R (R (R Z5308 u62 62) u120 120) u126 126),Z1398,Z1398⟩,⟨Z2080,(R (R (R Z5872 u62 62) u124 124) u126 126),Z2080,Z2080⟩,⟨Z2999,(R (R Z7060 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z922,(R (R (R Z4722 u62 62) u124 124) u126 126),Z7730,Z922⟩,⟨Z1578,(R Z5491 u124 124),Z1578,Z1578⟩,⟨(R u43 Z2251 43),Z6442,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3359,(R (R Z7294 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R (R Z7323 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z990,Z4775,(R (R Z7762 u28 28) u64 64),Z990⟩,⟨Z1608,(R (R Z5529 u87 87) u124 124),Z1608,Z1608⟩,⟨(R u109 Z2319 109),(R Z6550 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z182,Z3713,(R (R (R Z7396 u16 16) u64 64) u80 80),Z182⟩,⟨Z1110,Z4965,Z1110,Z1110⟩,⟨(R u107 Z1830 107),(R Z5704 u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2554 113),Z6827,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4056,(R Z7523 u28 28),(R Z377 u16 16)⟩,⟨Z1239,Z5248,Z1239,Z1239⟩,⟨(R (R Z1993 u70 70) u110 110),(R (R Z5800 u62 62) u126 126),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2790,(R (R Z6970 u64 64) u70 70),Z2790,Z2790⟩⟩,⟨⟨(R Z616 u80 80),Z4558,Z7655,(R Z616 u80 80)⟩,⟨Z1467,(R Z5369 u120 120),Z1467,Z1467⟩,⟨Z2175,(R (R Z6064 u28 28) u70 70),Z2175,Z2175⟩,⟨(R u45 Z3121 45),Z7158,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R (R Z7339 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1022,(R (R Z4823 u87 87) u124 124),Z7789,Z1022⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z5556 u87 87) u124 124),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6686 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3764,(R Z7424 u28 28),(R u65 Z231 65)⟩,⟨Z1139,(R (R Z5010 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1866,(R Z5735 u124 124),Z1866,Z1866⟩,⟨(R u113 Z2617 113),(R Z6868 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4245 u62 62) u126 126),Z7574,(R u65 Z440 65)⟩,⟨(R u26 Z1314 26),Z5267,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2041,(R (R Z5830 u62 62) u126 126),Z2041,Z2041⟩,⟨Z2844,(R Z7001 u70 70),Z2844,Z2844⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4624,Z7676,(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1500,(R (R Z5406 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u43 Z2221 43),(R (R Z6236 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3244,Z7193,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R (R (R Z7360 u16 16) u28 28) u80 80),(R u65 Z115 65)⟩,⟨Z1038,Z4867,(R Z7814 u64 64),Z1038⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5581 u87 87) u120 120) u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2491 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z304,Z3830,(R Z7451 u28 28),Z304⟩,⟨Z1159,(R (R Z5040 u62 62) u126 126),Z1159,Z1159⟩,⟨Z1887,Z5754,Z1887,Z1887⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R (R Z6920 u16 16) u70 70) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4363 u62 62) u126 126),Z7601,(R u43 Z519 43)⟩,⟨(R Z1383 u28 28),Z5286,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2061,(R (R Z5855 u62 62) u126 126),Z2061,Z2061⟩,⟨(R u113 Z2928 113),(R Z7029 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4692,Z7698,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1530 26),Z5459,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2239 107),Z6302,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3319,(R Z7255 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z161,Z3652,(R (R Z7378 u16 16) u80 80),Z161⟩,⟨(R Z1094 u87 87),(R (R Z4896 u62 62) u126 126),(R Z7842 u64 64),(R Z1094 u87 87)⟩,⟨Z1775,(R Z5669 u124 124),Z1775,Z1775⟩,⟨(R u113 Z2519 113),Z6781,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z348,Z3882,Z7483,Z348⟩,⟨Z1206,(R Z5204 u120 120),Z1206,Z1206⟩,⟨Z1956,(R Z5776 u124 124),Z1956,Z1956⟩,⟨(R u113 Z2726 113),(R Z6939 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4420 u87 87),Z7635,(R Z587 u16 16)⟩,⟨Z1408,(R (R Z5312 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2088,Z5994,Z2088,Z2088⟩,⟨(R u43 Z3009 43),(R (R Z7065 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4732 u62 62) u126 126),(R Z7737 u28 28),(R Z933 u90 90)⟩,⟨Z1582,(R Z5499 u120 120),Z1582,Z1582⟩,⟨(R u107 Z2272 107),Z6458,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3378,(R (R Z7298 u16 16) u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,(R (R Z7327 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z996,(R Z4785 u87 87),(R Z7766 u28 28),Z996⟩,⟨Z1617,(R Z5537 u87 87),Z1617,Z1617⟩,⟨(R u109 Z2323 109),(R (R Z6566 u28 28) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z186,Z3721,Z7403,Z186⟩,⟨Z1114,(R (R (R Z4977 u62 62) u87 87) u126 126),Z1114,Z1114⟩,⟨Z1841,Z5709,Z1841,Z1841⟩,⟨(R u113 Z2558 113),(R Z6838 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z386,(R Z4108 u120 120),(R (R Z7530 u28 28) u64 64),Z386⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5254 u120 120),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2017,(R Z5807 u120 120),Z2017,Z2017⟩,⟨Z2797,(R Z6977 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u45 Z634 45),(R Z4578 u124 124),Z7663,(R u45 Z634 45)⟩,⟨Z1473,(R Z5378 u120 120),Z1473,Z1473⟩,⟨Z2179,(R Z6072 u70 70),Z2179,Z2179⟩,⟨(R u109 Z3151 109),(R (R Z7173 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,(R (R (R Z7343 u16 16) u28 28) u80 80),(R u65 Z63 65)⟩,⟨Z1026,Z4844,(R Z7793 u64 64),Z1026⟩,⟨Z1656,(R Z5567 u87 87),Z1656,Z1656⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6708 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3793,Z7429,(R u65 Z239 65)⟩,⟨(R Z1145 u70 70),(R (R Z5019 u62 62) u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1874,(R Z5740 u124 124),Z1874,Z1874⟩,⟨Z2639,(R Z6883 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u26 Z462 26),Z4250,Z7580,(R u26 Z462 26)⟩,⟨(R u26 Z1324 26),Z5271,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2049,(R (R Z5837 u62 62) u126 126),Z2049,Z2049⟩,⟨Z2852,(R Z7005 u70 70),Z2852,Z2852⟩⟩,⟨⟨Z724,(R Z4640 u124 124),Z7682,Z724⟩,⟨Z1509,Z5411,Z1509,Z1509⟩,⟨(R u43 Z2225 43),(R (R Z6248 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3260,(R Z7217 u28 28),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R (R Z7364 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1042,(R Z4872 u120 120),(R Z7822 u64 64),Z1042⟩,⟨Z1731,(R (R Z5585 u87 87) u124 124),Z1731,Z1731⟩,⟨(R u113 Z2507 113),(R (R Z6768 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z314,Z3858,Z7457,Z314⟩,⟨Z1163,Z5046,Z1163,Z1163⟩,⟨(R u45 Z1892 45),(R Z5758 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R (R Z6924 u16 16) u70 70) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4378 u87 87),Z7610,(R u107 Z542 107)⟩,⟨Z1388,(R Z5294 u120 120),Z1388,Z1388⟩,⟨Z2065,(R (R Z5862 u62 62) u126 126),Z2065,Z2065⟩,⟨Z2949,(R (R Z7033 u64 64) u70 70),Z2949,Z2949⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4702 u62 62) u126 126),(R Z7704 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u78 Z1559 78),(R Z5477 u120 120),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2243 43),Z6338,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3328,(R Z7271 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z166,Z3672,(R (R Z7383 u16 16) u80 80),Z166⟩,⟨Z1098,(R (R (R Z4901 u62 62) u124 124) u126 126),(R Z7848 u64 64),Z1098⟩,⟨Z1780,(R (R Z5678 u62 62) u126 126),Z1780,Z1780⟩,⟨(R u49 Z2524 49),(R Z6792 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3886,(R Z7488 u64 64),(R Z352 u87 87)⟩,⟨Z1211,(R Z5218 u120 120),Z1211,Z1211⟩,⟨Z1962,(R Z5780 u124 124),Z1962,Z1962⟩,⟨(R Z2756 u62 62),(R Z6943 u70 70),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4492,(R Z7642 u64 64),(R (R Z591 u16 16) u28 28)⟩,⟨Z1412,(R Z5329 u87 87),Z1412,Z1412⟩,⟨(R Z2098 u120 120),(R Z6028 u64 64),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u107 Z3041 107),Z7098,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z958,Z4742,(R Z7743 u28 28),Z958⟩,⟨Z1586,(R Z5505 u120 120),Z1586,Z1586⟩,⟨(R Z2294 u124 124),(R Z6494 u28 28),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3388,(R (R Z7305 u16 16) u80 80),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3401,(R (R Z7311 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z982,(R Z4748 u124 124),(R (R Z7753 u28 28) u64 64),Z982⟩,⟨Z1591,(R Z5522 u87 87),Z1591,Z1591⟩,⟨(R u45 Z2305 45),Z6526,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z175,Z3683,(R (R Z7388 u16 16) u80 80),Z175⟩,⟨Z1103,(R (R Z4935 u62 62) u126 126),Z1103,Z1103⟩,⟨(R u43 Z1802 43),Z5697,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2529 49),(R Z6817 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z359,Z4016,Z7507,Z359⟩,⟨Z1216,(R Z5225 u87 87),Z1216,Z1216⟩,⟨Z1969,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1969,Z1969⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6959 u70 70),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z606,Z4536,(R Z7648 u28 28),Z606⟩,⟨(R Z1460 u90 90),(R (R (R Z5338 u62 62) u87 87) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6044 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z3073 u64 64),(R (R Z7136 u28 28) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R (R Z7332 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z1008,(R (R Z4811 u62 62) u126 126),Z7774,Z1008⟩,⟨(R Z1624 u87 87),(R Z5546 u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6584,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z191,Z3756,Z7414,Z191⟩,⟨Z1125,(R Z4998 u120 120),Z1125,Z1125⟩,⟨Z1856,Z5716,Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z6848,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z402 u70 70),Z4206,(R Z7551 u64 64),(R Z402 u70 70)⟩,⟨(R Z1301 u90 90),Z5259,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2023,(R (R (R Z5814 u62 62) u124 124) u126 126),Z2023,Z2023⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z6982 u28 28) u70 70),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4592,Z7668,(R u109 Z657 109)⟩,⟨Z1489,(R (R Z5388 u62 62) u126 126),Z1489,Z1489⟩,⟨(R Z2203 u110 110),(R (R Z6100 u64 64) u70 70),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3235 u64 64),(R (R Z7179 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R (R (R Z7352 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z1031,Z4853,Z7803,Z1031⟩,⟨Z1666,(R (R Z5573 u87 87) u120 120),Z1666,Z1666⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6724 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),Z3813,Z7435,(R Z268 u14 14)⟩,⟨Z1151,(R Z5026 u124 124),Z1151,Z1151⟩,⟨Z1880,(R (R Z5747 u120 120) u124 124),Z1880,Z1880⟩,⟨Z2648,(R Z6905 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z492 78),Z4280,(R Z7592 u28 28),(R u78 Z492 78)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5276,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2054,Z5846,Z2054,Z2054⟩,⟨(R Z2862 u64 64),(R Z7018 u70 70),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z750,(R (R Z4668 u62 62) u126 126),(R Z7688 u28 28),Z750⟩,⟨Z1516,(R Z5416 u124 124),Z1516,Z1516⟩,⟨(R u107 Z2230 107),(R (R Z6261 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z7237 u64 64),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z139,Z3620,(R (R Z7371 u16 16) u80 80),Z139⟩,⟨Z1065,(R Z4879 u120 120),(R Z7831 u64 64),Z1065⟩,⟨Z1756,Z5657,Z1756,Z1756⟩,⟨(R u113 Z2512 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z330,Z3863,Z7470,Z330⟩,⟨Z1169,(R (R (R Z5054 u62 62) u124 124) u126 126),Z1169,Z1169⟩,⟨(R u109 Z1930 109),(R Z5765 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4406 u87 87) u120 120),Z7625,(R u107 Z554 107)⟩,⟨Z1393,Z5302,Z1393,Z1393⟩,⟨Z2076,(R (R (R (R Z5869 u62 62) u120 120) u124 124) u126 126),Z2076,Z2076⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7056 u16 16) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u26 Z894 26),(R (R (R Z4714 u62 62) u120 120) u126 126),(R Z7722 u64 64),(R u26 Z894 26)⟩,⟨Z1575,(R Z5485 u124 124),Z1575,Z1575⟩,⟨(R u43 Z2248 43),(R Z6400 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3352,(R Z7289 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R (R Z7320 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z986,Z4772,(R Z7759 u28 28),Z986⟩,⟨Z1602,(R Z5526 u87 87),Z1602,Z1602⟩,⟨(R u45 Z2310 45),(R Z6537 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z179,Z3707,(R (R Z7392 u16 16) u80 80),Z179⟩,⟨Z1107,Z4951,Z1107,Z1107⟩,⟨(R u107 Z1819 107),Z5701,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),Z6822,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z366,(R (R Z4042 u62 62) u126 126),Z7513,Z366⟩,⟨Z1220,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1220,Z1220⟩,⟨Z1981,(R Z5792 u120 120),Z1981,Z1981⟩,⟨(R Z2785 u126 126),(R Z6966 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4550,Z7652,(R Z613 u80 80)⟩,⟨(R Z1464 u124 124),Z5362,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6056 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7149,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R (R Z7336 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z1018,(R Z4817 u87 87),Z7779,Z1018⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5550 u87 87),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6650 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3761,Z7420,(R u1 Z195 1)⟩,⟨Z1132,Z5006,Z1132,Z1132⟩,⟨Z1862,(R Z5722 u124 124),Z1862,Z1862⟩,⟨(R u113 Z2613 113),(R Z6855 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z429,Z4236,(R Z7568 u28 28),Z429⟩,⟨Z1306,(R Z5264 u120 120),Z1306,Z1306⟩,⟨Z2032,(R (R Z5821 u62 62) u126 126),Z2032,Z2032⟩,⟨(R Z2839 u87 87),(R (R Z6997 u28 28) u70 70),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4614 u62 62) u126 126),Z7673,(R u109 Z664 109)⟩,⟨Z1496,(R (R Z5401 u62 62) u126 126),Z1496,Z1496⟩,⟨(R u43 Z2212 43),Z6218,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3239,(R (R (R Z7187 u16 16) u64 64) u80 80),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R (R (R Z7356 u16 16) u28 28) u80 80),(R u1 Z91 1)⟩,⟨Z1035,(R Z4864 u120 120),(R Z7811 u64 64),Z1035⟩,⟨(R Z1677 u80 80),(R (R Z5578 u87 87) u124 124),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6739,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R Z272 u14 14),Z3827,(R Z7448 u28 28),(R Z272 u14 14)⟩,⟨Z1155,(R Z5032 u120 120),Z1155,Z1155⟩,⟨Z1884,(R Z5751 u124 124),Z1884,Z1884⟩,⟨Z2664,(R (R (R Z6917 u16 16) u70 70) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4308 u62 62) u126 126),Z7598,(R u78 Z503 78)⟩,⟨Z1371,(R Z5281 u120 120),Z1371,Z1371⟩,⟨Z2058,(R (R Z5852 u62 62) u126 126),Z2058,Z2058⟩,⟨(R u49 Z2902 49),(R Z7024 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4686 u62 62) u126 126),(R Z7695 u28 28),(R Z774 u80 80)⟩,⟨(R u26 Z1520 26),Z5446,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2236 107),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7247 u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z158,Z3639,(R (R Z7375 u16 16) u80 80),Z158⟩,⟨(R Z1090 u87 87),(R Z4890 u120 120),(R Z7836 u64 64),(R Z1090 u87 87)⟩,⟨Z1771,(R (R Z5661 u62 62) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2516 113),(R (R Z6777 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z341,Z3875,Z7479,Z341⟩,⟨Z1203,Z5196,Z1203,Z1203⟩,⟨Z1949,(R (R Z5772 u62 62) u126 126),Z1949,Z1949⟩,⟨(R u113 Z2719 113),(R Z6934 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z559,(R (R (R Z4414 u62 62) u87 87) u126 126),(R Z7632 u64 64),Z559⟩,⟨Z1399,(R Z5309 u120 120),Z1399,Z1399⟩,⟨Z2082,(R Z5954 u70 70),Z2082,Z2082⟩,⟨(R u43 Z3002 43),(R (R Z7062 u16 16) u80 80),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z930 u90 90),(R (R (R Z4724 u62 62) u124 124) u126 126),(R Z7731 u64 64),(R Z930 u90 90)⟩,⟨Z1579,(R (R Z5492 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u43 Z2252 43),(R Z6448 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3372,(R (R Z7295 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R (R Z7324 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z992,(R Z4780 u120 120),(R Z7763 u28 28),Z992⟩,⟨Z1610,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1610,Z1610⟩,⟨(R u109 Z2320 109),(R Z6554 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z183,Z3715,(R (R (R Z7397 u16 16) u64 64) u80 80),Z183⟩,⟨Z1111,(R Z4969 u87 87),Z1111,Z1111⟩,⟨Z1833,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R Z6828 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4088,(R Z7526 u28 28),(R Z378 u16 16)⟩,⟨Z1241,Z5250,Z1241,Z1241⟩,⟨(R (R Z1994 u70 70) u110 110),Z5802,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2791,(R (R Z6972 u28 28) u70 70),Z2791,Z2791⟩⟩,⟨⟨(R Z617 u80 80),Z4566,Z7656,(R Z617 u80 80)⟩,⟨Z1468,(R (R Z5371 u62 62) u126 126),Z1468,Z1468⟩,⟨Z2176,(R Z6066 u70 70),Z2176,Z2176⟩,⟨(R u109 Z3143 109),Z7159,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R (R Z7340 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1023,(R (R (R Z4824 u62 62) u87 87) u126 126),(R Z7790 u64 64),Z1023⟩,⟨Z1652,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1652,Z1652⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6694,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,Z7425,(R u65 Z232 65)⟩,⟨(R Z1142 u70 70),Z5012,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1867,(R (R Z5736 u62 62) u126 126),Z1867,Z1867⟩,⟨Z2626,(R Z6873 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4246 u62 62) u126 126),Z7576,(R u65 Z446 65)⟩,⟨(R u26 Z1315 26),Z5268,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2043,(R (R Z5832 u120 120) u124 124),Z2043,Z2043⟩,⟨Z2846,(R Z7002 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),Z4628,(R Z7677 u64 64),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨Z1501,Z5407,Z1501,Z1501⟩,⟨(R u43 Z2222 43),(R (R Z6242 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3246,Z7197,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z1039,Z4868,(R Z7816 u64 64),Z1039⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R (R Z5582 u62 62) u87 87) u120 120) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z6765 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z308,Z3831,(R (R Z7452 u28 28) u64 64),Z308⟩,⟨Z1160,Z5042,Z1160,Z1160⟩,⟨Z1888,Z5755,Z1888,Z1888⟩,⟨(R Z2677 u120 120),(R (R (R Z6921 u16 16) u70 70) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4364 u62 62) u126 126),Z7602,(R u43 Z522 43)⟩,⟨(R Z1384 u28 28),(R Z5288 u120 120),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2062,(R (R (R Z5858 u62 62) u120 120) u126 126),Z2062,Z2062⟩,⟨(R u113 Z2934 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4696 u120 120),Z7700,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1547,(R Z5461 u124 124),Z1547,Z1547⟩,⟨(R u107 Z2240 107),Z6314,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3321,(R (R Z7256 u28 28) u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z162,Z3653,(R (R Z7379 u16 16) u80 80),Z162⟩,⟨Z1095,(R (R Z4898 u120 120) u124 124),Z7844,Z1095⟩,⟨Z1776,(R (R Z5670 u62 62) u126 126),Z1776,Z1776⟩,⟨(R u113 Z2521 113),Z6784,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3883,Z7484,(R Z349 u87 87)⟩,⟨Z1208,(R (R Z5206 u62 62) u126 126),Z1208,Z1208⟩,⟨Z1959,(R (R Z5777 u62 62) u126 126),Z1959,Z1959⟩,⟨Z2731,(R Z6940 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4470,Z7636,(R (R Z588 u16 16) u28 28)⟩,⟨Z1409,(R Z5324 u124 124),Z1409,Z1409⟩,⟨Z2090,Z5996,Z2090,Z2090⟩,⟨(R u43 Z3015 43),(R (R Z7066 u16 16) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z934 u90 90),Z4734,(R Z7738 u28 28),(R Z934 u90 90)⟩,⟨Z1583,(R (R Z5501 u62 62) u126 126),Z1583,Z1583⟩,⟨(R u107 Z2273 107),Z6460,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3380,(R (R Z7299 u16 16) u80 80),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,(R (R Z7328 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z999,(R (R Z4797 u62 62) u126 126),(R (R Z7768 u28 28) u64 64),Z999⟩,⟨(R Z1619 u87 87),(R (R Z5539 u87 87) u124 124),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2324 109),(R (R Z6568 u28 28) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z187,Z3722,Z7406,Z187⟩,⟨Z1115,(R Z4978 u87 87),Z1115,Z1115⟩,⟨Z1847,Z5712,Z1847,Z1847⟩,⟨Z2574,(R Z6843 u28 28),Z2574,Z2574⟩⟩,⟨⟨Z389,(R Z4112 u124 124),Z7532,Z389⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5255 u124 124),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2018,(R (R Z5809 u62 62) u126 126),Z2018,Z2018⟩,⟨Z2807,(R Z6978 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4581 u62 62) u126 126),Z7664,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1475,(R (R Z5380 u62 62) u126 126),Z1475,Z1475⟩,⟨Z2196,(R Z6074 u70 70),Z2196,Z2196⟩,⟨(R Z3153 u126 126),(R (R Z7175 u16 16) u80 80),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,(R (R Z7344 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1027,(R Z4845 u120 120),(R Z7796 u64 64),Z1027⟩,⟨Z1658,(R (R Z5568 u87 87) u120 120),Z1658,Z1658⟩,⟨Z2435,(R Z6710 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R Z244 u70 70),Z3794,Z7430,(R Z244 u70 70)⟩,⟨(R Z1146 u70 70),Z5021,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1875,(R (R Z5741 u62 62) u126 126),Z1875,Z1875⟩,⟨Z2640,(R (R (R Z6885 u16 16) u70 70) u80 80),Z2640,Z2640⟩⟩,⟨⟨Z463,Z4252,Z7584,Z463⟩,⟨(R u26 Z1325 26),Z5272,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2050,(R Z5839 u120 120),Z2050,Z2050⟩,⟨Z2853,(R Z7006 u70 70),Z2853,Z2853⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4642 u62 62) u126 126),Z7683,(R Z746 u16 16)⟩,⟨Z1510,(R (R Z5412 u120 120) u124 124),Z1510,Z1510⟩,⟨(R u107 Z2226 107),(R (R (R Z6253 u16 16) u28 28) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3261,(R Z7226 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R (R Z7365 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1044,(R Z4873 u124 124),Z7824,Z1044⟩,⟨Z1742,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2508 113),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z320,Z3859,Z7458,Z320⟩,⟨Z1164,(R Z5047 u120 120),Z1164,Z1164⟩,⟨(R u45 Z1905 45),(R (R Z5759 u62 62) u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2682 49),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4380 u87 87),(R Z7611 u64 64),(R u107 Z545 107)⟩,⟨Z1389,(R Z5295 u124 124),Z1389,Z1389⟩,⟨Z2066,(R (R (R Z5864 u62 62) u120 120) u126 126),Z2066,Z2066⟩,⟨(R u26 Z2962 26),(R (R Z7035 u64 64) u70 70),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4703 u62 62) u126 126),Z7707,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5478 u124 124),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 Z2244 43),Z6342,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3335,Z7285,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z167,Z3675,(R (R Z7384 u16 16) u80 80),Z167⟩,⟨Z1099,(R (R Z4903 u62 62) u126 126),Z7849,Z1099⟩,⟨Z1781,(R (R Z5685 u62 62) u126 126),Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z6794,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z353,Z3984,Z7490,Z353⟩,⟨Z1212,(R (R Z5220 u62 62) u126 126),Z1212,Z1212⟩,⟨Z1964,(R (R Z5781 u62 62) u126 126),Z1964,Z1964⟩,⟨Z2757,(R Z6944 u70 70),Z2757,Z2757⟩⟩,⟨⟨Z593,(R Z4498 u120 120),(R Z7643 u28 28),Z593⟩,⟨Z1444,(R Z5331 u87 87),Z1444,Z1444⟩,⟨(R Z2099 u120 120),(R Z6034 u70 70),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u107 Z3042 107),Z7109,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z959,Z4743,(R Z7744 u28 28),Z959⟩,⟨Z1587,(R (R (R Z5506 u62 62) u124 124) u126 126),Z1587,Z1587⟩,⟨(R u45 Z2297 45),Z6506,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3392,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3403,(R (R Z7314 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z983 u87 87),(R (R Z4749 u62 62) u126 126),(R Z7754 u28 28),(R Z983 u87 87)⟩,⟨Z1592,(R Z5523 u87 87),Z1592,Z1592⟩,⟨(R u45 Z2306 45),(R Z6530 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z176,Z3684,(R (R Z7389 u16 16) u80 80),Z176⟩,⟨Z1104,Z4936,Z1104,Z1104⟩,⟨Z1807,(R Z5698 u120 120),Z1807,Z1807⟩,⟨(R u49 Z2532 49),Z6818,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z360,Z4032,Z7510,Z360⟩,⟨Z1217,(R Z5227 u87 87),Z1217,Z1217⟩,⟨Z1970,(R (R Z5788 u62 62) u126 126),Z1970,Z1970⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6961 u28 28) u70 70),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z607,(R Z4540 u120 120),(R Z7649 u28 28),Z607⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5339 u87 87),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6046 u70 70),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7138,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R (R (R Z7333 u16 16) u28 28) u80 80),(R u65 Z34 65)⟩,⟨(R Z1015 u28 28),(R Z4814 u87 87),(R Z7775 u64 64),(R Z1015 u28 28)⟩,⟨Z1625,(R (R Z5547 u87 87) u120 120),Z1625,Z1625⟩,⟨(R u45 Z2330 45),(R Z6628 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z192,Z3758,Z7417,Z192⟩,⟨Z1126,(R Z4999 u124 124),Z1126,Z1126⟩,⟨Z1858,Z5719,Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z6849,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4208,(R Z7560 u64 64),(R (R Z403 u70 70) u80 80)⟩,⟨(R Z1302 u90 90),Z5260,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2026,(R (R Z5816 u62 62) u126 126),Z2026,Z2026⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z6991 u64 64) u70 70),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u109 Z659 109),Z4596,Z7669,(R u109 Z659 109)⟩,⟨Z1490,Z5389,Z1490,Z1490⟩,⟨(R Z2204 u110 110),(R Z6166 u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3236 u64 64),(R (R Z7180 u16 16) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3569,(R (R (R Z7353 u16 16) u28 28) u80 80),(R Z87 u70 70)⟩,⟨Z1032,(R Z4856 u124 124),Z7808,Z1032⟩,⟨Z1669,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1669,Z1669⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6730 u64 64) u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),Z3816,Z7442,(R Z269 u14 14)⟩,⟨Z1152,(R (R Z5027 u62 62) u126 126),Z1152,Z1152⟩,⟨Z1881,(R (R (R Z5748 u62 62) u120 120) u126 126),Z1881,Z1881⟩,⟨Z2650,(R (R Z6907 u28 28) u70 70),Z2650,Z2650⟩⟩,⟨⟨(R u78 Z496 78),(R Z4300 u120 120),(R Z7593 u28 28),(R u78 Z496 78)⟩,⟨(R (R u26 Z1331 26) u28 28),Z5277,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨Z2055,(R (R Z5847 u120 120) u124 124),Z2055,Z2055⟩,⟨(R Z2864 u64 64),(R (R Z7021 u64 64) u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z764,Z4676,(R Z7689 u28 28),Z764⟩,⟨Z1517,(R (R Z5417 u62 62) u126 126),Z1517,Z1517⟩,⟨(R u107 Z2232 107),(R (R Z6266 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z7238 u28 28),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R (R Z7372 u16 16) u80 80),Z141⟩,⟨Z1067,(R (R Z4881 u62 62) u126 126),(R Z7832 u64 64),Z1067⟩,⟨Z1768,Z5658,Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R (R Z6774 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z331,Z3864,Z7475,Z331⟩,⟨Z1172,(R Z5055 u124 124),Z1172,Z1172⟩,⟨(R u109 Z1931 109),(R (R Z5766 u62 62) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),(R (R (R Z6930 u16 16) u70 70) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4408 u87 87) u120 120),(R Z7626 u64 64),(R u107 Z556 107)⟩,⟨Z1394,(R (R Z5305 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2077,(R (R Z5870 u120 120) u124 124),Z2077,Z2077⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R (R Z7058 u16 16) u28 28) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z906,(R (R (R Z4716 u62 62) u120 120) u126 126),(R Z7726 u64 64),Z906⟩,⟨Z1576,(R (R Z5486 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u43 Z2249 43),Z6404,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3353,(R Z7291 u64 64),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,(R (R Z7321 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z988 u87 87),Z4773,(R Z7760 u28 28),(R Z988 u87 87)⟩,⟨Z1604,(R Z5527 u87 87),Z1604,Z1604⟩,⟨(R u45 Z2311 45),(R Z6538 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z180,Z3708,(R (R Z7393 u16 16) u80 80),Z180⟩,⟨Z1108,Z4958,Z1108,Z1108⟩,⟨(R u107 Z1827 107),(R (R Z5702 u120 120) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),Z6823,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z369,(R (R Z4044 u62 62) u126 126),Z7514,Z369⟩,⟨Z1221,(R Z5234 u87 87),Z1221,Z1221⟩,⟨(R Z1990 u110 110),(R (R Z5794 u62 62) u126 126),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6967 u70 70),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z614 u80 80),Z4554,Z7653,(R Z614 u80 80)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5364,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6058 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7150,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R (R Z7337 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1020,(R Z4820 u87 87),(R Z7781 u64 64),Z1020⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5552 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6652 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3762,Z7421,(R u1 Z200 1)⟩,⟨Z1134,Z5007,Z1134,Z1134⟩,⟨Z1863,(R (R Z5723 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R Z6862 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4240 u120 120),Z7569,(R u65 Z434 65)⟩,⟨(R u26 Z1312 26),(R Z5265 u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2034,(R (R Z5826 u62 62) u126 126),Z2034,Z2034⟩,⟨Z2841,(R (R Z6999 u28 28) u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4616 u62 62) u126 126),Z7674,(R u78 Z703 78)⟩,⟨Z1497,Z5403,Z1497,Z1497⟩,⟨(R u43 Z2213 43),Z6227,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3241,Z7191,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R (R (R Z7357 u16 16) u28 28) u80 80),(R u1 Z92 1)⟩,⟨Z1036,(R Z4865 u124 124),Z7812,Z1036⟩,⟨Z1678,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1678,Z1678⟩,⟨(R (R Z2484 u80 80) u110 110),Z6752,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨(R Z273 u14 14),Z3828,(R Z7449 u28 28),(R Z273 u14 14)⟩,⟨Z1156,(R (R Z5034 u62 62) u126 126),Z1156,Z1156⟩,⟨Z1885,(R (R Z5752 u62 62) u126 126),Z1885,Z1885⟩,⟨Z2670,(R (R (R Z6918 u16 16) u70 70) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4361 u62 62) u126 126),Z7599,(R Z509 u90 90)⟩,⟨(R Z1381 u28 28),(R (R Z5283 u62 62) u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2059,(R Z5853 u120 120),Z2059,Z2059⟩,⟨(R u113 Z2921 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4688 u62 62) u126 126),(R (R Z7696 u28 28) u64 64),(R Z775 u80 80)⟩,⟨Z1521,(R (R Z5452 u62 62) u126 126),Z1521,Z1521⟩,⟨(R u107 Z2237 107),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7248 u28 28),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z159,Z3641,(R (R (R Z7376 u16 16) u64 64) u80 80),Z159⟩,⟨(R Z1091 u87 87),(R (R Z4892 u62 62) u126 126),(R Z7839 u64 64),(R Z1091 u87 87)⟩,⟨Z1772,Z5662,Z1772,Z1772⟩,⟨(R u113 Z2517 113),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z344,Z3880,Z7481,Z344⟩,⟨Z1204,Z5197,Z1204,Z1204⟩,⟨Z1950,Z5773,Z1950,Z1950⟩,⟨(R u113 Z2720 113),(R (R Z6936 u28 28) u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z565,(R (R (R Z4416 u62 62) u87 87) u126 126),(R Z7633 u28 28),Z565⟩,⟨Z1403,(R (R (R Z5310 u62 62) u124 124) u126 126),Z1403,Z1403⟩,⟨Z2084,(R Z5956 u70 70),Z2084,Z2084⟩,⟨(R u43 Z3005 43),(R (R Z7063 u16 16) u80 80),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4728 u124 124),(R Z7732 u64 64),(R Z931 u90 90)⟩,⟨Z1580,Z5494,Z1580,Z1580⟩,⟨(R u107 Z2269 107),(R Z6454 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3373,(R (R Z7296 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R (R Z7325 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z993,(R (R Z4782 u62 62) u126 126),(R Z7764 u28 28),Z993⟩,⟨Z1611,(R Z5531 u87 87),Z1611,Z1611⟩,⟨(R u109 Z2321 109),(R Z6556 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z184,Z3716,Z7399,Z184⟩,⟨Z1112,(R Z4970 u87 87),Z1112,Z1112⟩,⟨Z1837,(R Z5706 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z6830,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4092,(R Z7527 u28 28),(R Z379 u16 16)⟩,⟨Z1244,Z5252,Z1244,Z1244⟩,⟨Z1996,(R Z5803 u120 120),Z1996,Z1996⟩,⟨Z2795,(R Z6973 u70 70),Z2795,Z2795⟩⟩,⟨⟨Z618,(R Z4574 u120 120),(R Z7659 u64 64),Z618⟩,⟨Z1471,Z5372,Z1471,Z1471⟩,⟨Z2177,(R Z6068 u70 70),Z2177,Z2177⟩,⟨(R u109 Z3145 109),Z7160,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R (R Z7341 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1024,(R Z4825 u87 87),Z7791,Z1024⟩,⟨Z1653,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1653,Z1653⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6698 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z7426,(R u65 Z233 65)⟩,⟨Z1143,Z5014,Z1143,Z1143⟩,⟨Z1869,Z5738,Z1869,Z1869⟩,⟨Z2628,(R Z6877 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4247 u62 62) u126 126),(R Z7577 u64 64),(R u65 Z449 65)⟩,⟨(R u26 Z1316 26),Z5269,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2044,(R (R (R Z5833 u62 62) u120 120) u126 126),Z2044,Z2044⟩,⟨Z2847,(R Z7003 u70 70),Z2847,Z2847⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z4632,Z7680,(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1506,(R Z5408 u120 120),Z1506,Z1506⟩,⟨(R u43 Z2223 43),(R (R Z6244 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3252,Z7200,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R (R Z7362 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1040,Z4869,(R Z7817 u64 64),Z1040⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5583 u87 87) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6766 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z309,Z3832,Z7455,Z309⟩,⟨Z1161,(R Z5044 u124 124),Z1161,Z1161⟩,⟨Z1889,Z5756,Z1889,Z1889⟩,⟨(R Z2678 u124 124),(R (R (R (R Z6922 u16 16) u28 28) u70 70) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4374 u87 87),(R Z7604 u64 64),(R u43 Z530 43)⟩,⟨(R Z1385 u28 28),(R (R Z5290 u62 62) u126 126),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2063,(R Z5859 u120 120),Z2063,Z2063⟩,⟨(R u113 Z2937 113),(R Z7031 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4700 u124 124),Z7701,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u78 Z1548 78),(R (R Z5462 u62 62) u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2241 107),Z6330,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3322,Z7260,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z164,Z3654,(R (R Z7381 u16 16) u80 80),Z164⟩,⟨Z1096,(R (R (R Z4899 u62 62) u120 120) u126 126),(R Z7845 u64 64),Z1096⟩,⟨Z1778,Z5671,Z1778,Z1778⟩,⟨Z2522,Z6786,Z2522,Z2522⟩⟩,⟨⟨(R Z350 u87 87),Z3884,(R Z7485 u64 64),(R Z350 u87 87)⟩,⟨Z1209,Z5207,Z1209,Z1209⟩,⟨Z1960,Z5778,Z1960,Z1960⟩,⟨Z2734,(R Z6941 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R Z589 u28 28),Z4472,Z7638,(R Z589 u28 28)⟩,⟨Z1410,(R (R Z5325 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2093,Z6014,Z2093,Z2093⟩,⟨(R u43 Z3018 43),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z941,(R Z4737 u87 87),(R Z7739 u28 28),Z941⟩,⟨Z1584,(R (R Z5503 u120 120) u124 124),Z1584,Z1584⟩,⟨(R u107 Z2275 107),(R Z6490 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3382,(R (R Z7301 u16 16) u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,(R (R Z7329 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z1001,Z4798,Z7769,Z1001⟩,⟨(R Z1620 u87 87),(R (R (R Z5540 u62 62) u87 87) u126 126),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2325 109),Z6574,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z188,Z3733,(R Z7410 u64 64),Z188⟩,⟨Z1121,Z4991,Z1121,Z1121⟩,⟨Z1849,(R Z5713 u120 120),Z1849,Z1849⟩,⟨(R u49 Z2576 49),(R Z6844 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z398,(R (R Z4114 u62 62) u126 126),(R Z7538 u64 64),Z398⟩,⟨(R Z1253 u120 120),(R (R Z5256 u62 62) u126 126),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2020,(R (R Z5811 u120 120) u124 124),Z2020,Z2020⟩,⟨Z2827,(R Z6979 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4582 u62 62) u126 126),Z7665,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1477,Z5382,Z1477,Z1477⟩,⟨Z2197,(R Z6082 u70 70),Z2197,Z2197⟩,⟨Z3211,(R (R Z7176 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,(R (R Z7345 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1028,(R Z4846 u124 124),Z7798,Z1028⟩,⟨Z1660,(R (R Z5569 u87 87) u124 124),Z1660,Z1660⟩,⟨(R Z2456 u64 64),(R Z6712 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z251,Z3799,Z7432,Z251⟩,⟨(R Z1147 u70 70),Z5022,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1876,Z5742,Z1876,Z1876⟩,⟨Z2645,(R Z6892 u70 70),Z2645,Z2645⟩⟩,⟨⟨(R u26 Z473 26),(R Z4258 u87 87),(R Z7587 u64 64),(R u26 Z473 26)⟩,⟨(R u26 Z1326 26),(R Z5273 u120 120),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2051,(R (R Z5841 u62 62) u126 126),Z2051,Z2051⟩,⟨Z2856,(R (R Z7008 u64 64) u70 70),Z2856,Z2856⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4644 u62 62) u126 126),(R Z7684 u64 64),(R Z747 u16 16)⟩,⟨Z1513,(R (R (R Z5413 u62 62) u120 120) u126 126),Z1513,Z1513⟩,⟨(R u107 Z2227 107),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3262,(R Z7228 u28 28),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R (R Z7366 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1045,(R (R Z4874 u62 62) u126 126),(R Z7826 u64 64),Z1045⟩,⟨Z1746,Z5653,Z1746,Z1746⟩,⟨(R u113 Z2509 113),(R (R Z6770 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z322,Z3860,Z7459,Z322⟩,⟨Z1165,(R Z5048 u124 124),Z1165,Z1165⟩,⟨(R u109 Z1918 109),Z5762,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4384 u87 87),(R Z7617 u64 64),(R u107 Z547 107)⟩,⟨Z1390,(R (R Z5296 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2067,(R (R (R Z5866 u62 62) u124 124) u126 126),Z2067,Z2067⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7036 u64 64) u70 70),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4704 u62 62) u126 126),Z7708,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1572,(R (R Z5479 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u43 Z2245 43),(R Z6346 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3337,(R Z7286 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z172,Z3677,(R (R Z7385 u16 16) u80 80),Z172⟩,⟨Z1100,Z4925,(R Z7850 u64 64),Z1100⟩,⟨Z1782,(R (R Z5691 u62 62) u126 126),Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z6801,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z354,(R Z3996 u87 87),(R Z7500 u64 64),Z354⟩,⟨Z1213,Z5221,Z1213,Z1213⟩,⟨Z1965,(R (R Z5783 u120 120) u124 124),Z1965,Z1965⟩,⟨(R Z2759 u62 62),(R (R Z6945 u64 64) u70 70),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z594,(R Z4500 u120 120),(R Z7644 u28 28),Z594⟩,⟨Z1445,(R Z5333 u87 87),Z1445,Z1445⟩,⟨(R Z2100 u120 120),(R (R (R Z6038 u16 16) u70 70) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u107 Z3044 107),Z7114,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z960,Z4744,(R Z7746 u28 28),Z960⟩,⟨Z1588,(R Z5507 u124 124),Z1588,Z1588⟩,⟨(R u45 Z2299 45),Z6514,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3394,(R (R Z7307 u16 16) u80 80),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3432,(R (R Z7317 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z984 u87 87),Z4769,(R Z7755 u28 28),(R Z984 u87 87)⟩,⟨Z1599,(R Z5524 u87 87),Z1599,Z1599⟩,⟨(R u45 Z2307 45),(R Z6532 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z177,Z3686,(R (R Z7390 u16 16) u80 80),Z177⟩,⟨Z1105,(R Z4938 u87 87),Z1105,Z1105⟩,⟨(R u107 Z1815 107),(R Z5699 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),(R Z6819 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z363,(R Z4036 u120 120),(R Z7511 u64 64),Z363⟩,⟨Z1218,(R (R Z5231 u87 87) u120 120),Z1218,Z1218⟩,⟨Z1972,Z5789,Z1972,Z1972⟩,⟨(R Z2783 u120 120),(R Z6962 u70 70),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z611,(R (R Z4546 u62 62) u126 126),(R Z7650 u28 28),Z611⟩,⟨(R (R Z1462 u90 90) u124 124),Z5352,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6052 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7140,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R (R Z7334 u16 16) u80 80),Z35⟩,⟨Z1016,(R Z4815 u87 87),Z7776,Z1016⟩,⟨Z1627,(R (R Z5548 u87 87) u124 124),Z1627,Z1627⟩,⟨(R u45 Z2331 45),Z6638,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z193,Z3759,Z7418,Z193⟩,⟨Z1128,(R (R Z5000 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1859,Z5720,Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z6850,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4220,(R Z7563 u64 64),(R (R Z405 u70 70) u80 80)⟩,⟨(R Z1304 u90 90),Z5262,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2028,Z5818,Z2028,Z2028⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z6993 u28 28) u70 70),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4608 u120 120),Z7671,(R u109 Z660 109)⟩,⟨Z1493,(R Z5393 u120 120),Z1493,Z1493⟩,⟨(R Z2206 u110 110),(R Z6194 u28 28),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3237,(R (R Z7182 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z88,Z3570,(R (R (R Z7354 u16 16) u28 28) u80 80),Z88⟩,⟨Z1033,(R (R Z4857 u62 62) u126 126),Z7809,Z1033⟩,⟨(R Z1672 u80 80),(R Z5576 u87 87),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2478,(R (R Z6732 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z270,Z3817,(R Z7443 u64 64),Z270⟩,⟨Z1153,Z5028,Z1153,Z1153⟩,⟨Z1882,(R Z5749 u120 120),Z1882,Z1882⟩,⟨Z2651,(R Z6913 u70 70),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z498 78),(R Z4304 u124 124),(R Z7595 u28 28),(R u78 Z498 78)⟩,⟨(R (R u26 Z1333 26) u28 28),Z5278,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨Z2056,(R (R (R Z5848 u62 62) u120 120) u126 126),Z2056,Z2056⟩,⟨(R Z2865 u64 64),(R Z7022 u70 70),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4680 u120 120),(R Z7693 u28 28),(R Z772 u80 80)⟩,⟨Z1518,(R Z5426 u87 87),Z1518,Z1518⟩,⟨(R u107 Z2233 107),(R (R Z6278 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7239,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z146,Z3633,(R (R Z7373 u16 16) u80 80),Z146⟩,⟨Z1076,(R Z4885 u120 120),Z7833,Z1076⟩,⟨Z1769,(R Z5659 u120 120),Z1769,Z1769⟩,⟨(R u113 Z2514 113),(R (R Z6775 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z333,Z3866,Z7476,Z333⟩,⟨Z1173,(R (R Z5056 u62 62) u126 126),Z1173,Z1173⟩,⟨Z1939,Z5769,Z1939,Z1939⟩,⟨(R u113 Z2714 113),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4410 u87 87) u124 124),Z7628,(R u107 Z557 107)⟩,⟨Z1395,Z5306,Z1395,Z1395⟩,⟨Z2079,(R (R (R Z5871 u62 62) u120 120) u126 126),Z2079,Z2079⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7059 u16 16) u80 80),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z921,(R Z4720 u120 120),(R Z7729 u64 64),Z921⟩,⟨Z1577,Z5487,Z1577,Z1577⟩,⟨(R u43 Z2250 43),Z6416,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3357,(R Z7292 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R (R (R Z7322 u16 16) u28 28) u80 80),(R u65 Z22 65)⟩,⟨Z989,Z4774,(R Z7761 u28 28),Z989⟩,⟨Z1605,(R (R Z5528 u87 87) u120 120),Z1605,Z1605⟩,⟨(R u45 Z2312 45),(R Z6542 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z181,Z3712,(R (R (R Z7394 u16 16) u64 64) u80 80),Z181⟩,⟨Z1109,(R (R Z4964 u62 62) u126 126),Z1109,Z1109⟩,⟨(R u107 Z1828 107),(R (R (R Z5703 u62 62) u120 120) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),Z6824,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z372,Z4048,(R Z7522 u28 28),Z372⟩,⟨Z1238,Z5247,Z1238,Z1238⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z5798 u120 120),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2787,(R Z6968 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z615,Z4556,Z7654,Z615⟩,⟨Z1466,Z5368,Z1466,Z1466⟩,⟨Z2155,(R (R Z6062 u28 28) u70 70),Z2155,Z2155⟩,⟨Z3105,(R Z7151 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3512,(R (R Z7338 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1021,(R (R Z4822 u87 87) u120 120),Z7782,Z1021⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5555 u87 87) u120 120),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6674,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3763,(R Z7422 u64 64),(R u1 Z206 1)⟩,⟨Z1136,(R Z5009 u124 124),Z1136,Z1136⟩,⟨Z1864,(R (R Z5730 u62 62) u126 126),Z1864,Z1864⟩,⟨(R u113 Z2616 113),Z6865,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4244 u124 124),Z7573,(R u65 Z437 65)⟩,⟨(R u26 Z1313 26),(R (R Z5266 u62 62) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2038,(R Z5828 u120 120),Z2038,Z2038⟩,⟨Z2843,(R (R (R Z7000 u28 28) u64 64) u70 70),Z2843,Z2843⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),Z4620,Z7675,(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨Z1498,(R Z5404 u120 120),Z1498,Z1498⟩,⟨(R u43 Z2214 43),(R Z6232 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3242,(R Z7192 u28 28),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R (R (R Z7358 u16 16) u28 28) u80 80),(R u1 Z100 1)⟩,⟨Z1037,(R (R Z4866 u62 62) u126 126),Z7813,Z1037⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5580 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6763 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z300,Z3829,(R Z7450 u28 28),Z300⟩,⟨Z1158,(R Z5038 u120 120),Z1158,Z1158⟩,⟨Z1886,Z5753,Z1886,Z1886⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z6919 u16 16) u70 70) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z512,(R (R Z4362 u62 62) u126 126),Z7600,Z512⟩,⟨(R Z1382 u28 28),Z5285,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2060,(R Z5854 u124 124),Z2060,Z2060⟩,⟨(R u113 Z2924 113),(R Z7027 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z776,Z4690,Z7697,Z776⟩,⟨(R u26 Z1524 26),Z5456,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2238 107),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3317,(R Z7253 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z160,Z3649,(R (R Z7377 u16 16) u80 80),Z160⟩,⟨Z1093,(R Z4894 u120 120),(R Z7841 u64 64),Z1093⟩,⟨Z1774,(R Z5668 u120 120),Z1774,Z1774⟩,⟨(R u113 Z2518 113),Z6779,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3881,(R Z7482 u64 64),(R Z347 u87 87)⟩,⟨Z1205,Z5198,Z1205,Z1205⟩,⟨Z1955,(R Z5775 u120 120),Z1955,Z1955⟩,⟨(R u113 Z2725 113),(R Z6937 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4418 u87 87),Z7634,(R (R Z586 u16 16) u28 28)⟩,⟨Z1407,(R Z5311 u124 124),Z1407,Z1407⟩,⟨Z2086,(R Z5990 u28 28),Z2086,Z2086⟩,⟨(R u43 Z3007 43),(R (R Z7064 u16 16) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z932,(R (R Z4730 u62 62) u126 126),(R Z7733 u28 28),Z932⟩,⟨Z1581,(R (R Z5497 u62 62) u126 126),Z1581,Z1581⟩,⟨(R u107 Z2270 107),(R Z6456 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3375,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R (R Z7326 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z995,Z4783,(R (R Z7765 u28 28) u64 64),Z995⟩,⟨Z1614,(R Z5532 u87 87),Z1614,Z1614⟩,⟨(R u109 Z2322 109),(R Z6562 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z185,Z3719,(R Z7401 u28 28),Z185⟩,⟨Z1113,(R (R Z4976 u87 87) u124 124),Z1113,Z1113⟩,⟨Z1840,(R (R Z5707 u62 62) u126 126),Z1840,Z1840⟩,⟨(R u113 Z2557 113),Z6837,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z385,Z4104,(R Z7529 u28 28),Z385⟩,⟨(R (R Z1249 u87 87) u120 120),Z5253,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2006,(R (R Z5805 u62 62) u126 126),Z2006,Z2006⟩,⟨Z2796,(R Z6976 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u45 Z633 45),(R Z4576 u120 120),Z7662,(R u45 Z633 45)⟩,⟨Z1472,Z5373,Z1472,Z1472⟩,⟨Z2178,(R Z6070 u70 70),Z2178,Z2178⟩,⟨(R u109 Z3147 109),(R Z7172 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R (R (R Z7342 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨Z1025,Z4838,Z7792,Z1025⟩,⟨Z1655,(R Z5566 u87 87),Z1655,Z1655⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6702,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3773,Z7427,(R u65 Z237 65)⟩,⟨(R Z1144 u70 70),(R Z5018 u124 124),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1870,(R Z5739 u120 120),Z1870,Z1870⟩,⟨Z2633,(R Z6880 u64 64),Z2633,Z2633⟩⟩,⟨⟨Z459,(R (R Z4248 u62 62) u126 126),(R Z7578 u28 28),Z459⟩,⟨(R u26 Z1317 26),Z5270,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2048,(R (R (R Z5835 u62 62) u124 124) u126 126),Z2048,Z2048⟩,⟨Z2850,(R Z7004 u70 70),Z2850,Z2850⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R Z4636 u120 120),(R Z7681 u64 64),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨Z1507,(R (R Z5410 u62 62) u126 126),Z1507,Z1507⟩,⟨(R u43 Z2224 43),(R (R Z6246 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3258,(R Z7201 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R (R Z7363 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1041,Z4871,Z7818,Z1041⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R (R Z5584 u62 62) u87 87) u124 124) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6767 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z310,Z3854,Z7456,Z310⟩,⟨Z1162,(R (R Z5045 u62 62) u126 126),Z1162,Z1162⟩,⟨Z1890,(R Z5757 u120 120),Z1890,Z1890⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R (R Z6923 u16 16) u70 70) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4376 u87 87),Z7608,(R u43 Z531 43)⟩,⟨Z1387,Z5293,Z1387,Z1387⟩,⟨Z2064,(R (R (R Z5860 u62 62) u124 124) u126 126),Z2064,Z2064⟩,⟨Z2946,(R Z7032 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4701 u62 62) u126 126),Z7703,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u78 Z1553 78),(R (R Z5471 u62 62) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2242,Z6334,Z2242,Z2242⟩,⟨Z3325,Z7263,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z165,Z3656,(R (R (R Z7382 u16 16) u64 64) u80 80),Z165⟩,⟨Z1097,(R Z4900 u120 120),(R Z7847 u64 64),Z1097⟩,⟨Z1779,(R Z5676 u120 120),Z1779,Z1779⟩,⟨(R u49 Z2523 49),Z6788,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3885,(R Z7487 u64 64),(R Z351 u87 87)⟩,⟨Z1210,Z5215,Z1210,Z1210⟩,⟨Z1961,(R Z5779 u120 120),Z1961,Z1961⟩,⟨Z2750,(R Z6942 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4480,Z7641,(R (R Z590 u16 16) u28 28)⟩,⟨Z1411,(R Z5328 u87 87),Z1411,Z1411⟩,⟨(R Z2096 u120 120),(R Z6026 u64 64),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u107 Z3037 107),Z7086,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z957,Z4741,(R (R Z7740 u28 28) u64 64),Z957⟩,⟨Z1585,(R (R (R Z5504 u62 62) u120 120) u126 126),Z1585,Z1585⟩,⟨(R u107 Z2277 107),(R Z6492 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3384,(R (R Z7303 u16 16) u80 80),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3488,(R (R Z7330 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z1002,Z4805,Z7771,Z1002⟩,⟨Z1621,(R Z5541 u87 87),Z1621,Z1621⟩,⟨(R u109 Z2326 109),Z6576,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z189,Z3735,Z7411,Z189⟩,⟨Z1122,Z4993,Z1122,Z1122⟩,⟨Z1850,(R Z5714 u124 124),Z1850,Z1850⟩,⟨(R u49 Z2579 49),(R Z6846 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z4116 u62 62) u126 126),Z7544,(R (R Z400 u70 70) u80 80)⟩,⟨(R u26 Z1255 26),Z5257,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2021,(R (R (R Z5812 u62 62) u120 120) u126 126),Z2021,Z2021⟩,⟨Z2830,(R Z6980 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4583 u62 62) u126 126),(R Z7666 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1487,Z5384,Z1487,Z1487⟩,⟨Z2201,(R Z6094 u70 70),Z2201,Z2201⟩,⟨(R Z3232 u64 64),(R (R Z7177 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3543,(R (R Z7347 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1029,(R (R Z4847 u62 62) u126 126),Z7799,Z1029⟩,⟨Z1662,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1662,Z1662⟩,⟨(R Z2457 u16 16),(R (R (R Z6715 u16 16) u70 70) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z260,Z3800,(R Z7433 u64 64),Z260⟩,⟨Z1149,Z5023,Z1149,Z1149⟩,⟨Z1877,(R (R Z5745 u62 62) u126 126),Z1877,Z1877⟩,⟨Z2646,(R (R Z6900 u64 64) u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u26 Z475 26),(R Z4260 u87 87),(R Z7588 u28 28),(R u26 Z475 26)⟩,⟨(R u26 Z1327 26),(R Z5274 u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2052,Z5842,Z2052,Z2052⟩,⟨Z2859,(R Z7011 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R Z748 u16 16),(R Z4658 u120 120),(R Z7686 u64 64),(R Z748 u16 16)⟩,⟨Z1514,(R Z5414 u120 120),Z1514,Z1514⟩,⟨(R u107 Z2228 107),(R (R (R Z6255 u16 16) u28 28) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3263,Z7234,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R (R Z7368 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1056,Z4876,Z7827,Z1056⟩,⟨Z1754,Z5654,Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R (R Z6771 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z323,Z3861,(R Z7460 u64 64),Z323⟩,⟨Z1166,(R (R Z5049 u62 62) u126 126),Z1166,Z1166⟩,⟨(R u109 Z1924 109),Z5763,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2694 49),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4402 u87 87),(R Z7622 u64 64),(R u107 Z548 107)⟩,⟨Z1391,(R Z5299 u120 120),Z1391,Z1391⟩,⟨Z2068,(R Z5867 u124 124),Z2068,Z2068⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7053 u16 16) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4708,(R Z7711 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1573,Z5481,Z1573,Z1573⟩,⟨(R u43 Z2246 43),(R Z6348 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3339,Z7287,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z173,Z3680,(R (R Z7386 u16 16) u80 80),Z173⟩,⟨Z1101,Z4928,(R Z7851 u64 64),Z1101⟩,⟨Z1784,Z5693,Z1784,Z1784⟩,⟨(R u49 Z2527 49),(R Z6805 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z356,Z4004,(R Z7502 u28 28),Z356⟩,⟨Z1214,(R Z5223 u87 87),Z1214,Z1214⟩,⟨Z1966,(R (R (R Z5784 u62 62) u120 120) u126 126),Z1966,Z1966⟩,⟨Z2770,(R Z6950 u70 70),Z2770,Z2770⟩⟩,⟨⟨Z599,(R (R Z4506 u62 62) u126 126),(R Z7646 u28 28),Z599⟩,⟨Z1447,(R Z5335 u87 87),Z1447,Z1447⟩,⟨(R Z2101 u120 120),(R (R (R Z6040 u16 16) u70 70) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u107 Z3045 107),Z7115,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z970,Z4746,(R Z7749 u28 28),Z970⟩,⟨Z1589,(R (R Z5508 u62 62) u126 126),Z1589,Z1589⟩,⟨(R u45 Z2300 45),Z6518,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3395,(R (R Z7308 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37160 ok37160)
