import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s37969 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 134153036365940) (lf 57349)) (node (lf 1044931881915957384) (lf 1080950780444147742) (lf 1153051260133146692) (lf 1044931881915957384)) (node (lf 128107132035209) (lf 1080987064193646688) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 17181179916) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885804043) (lf 1080953531370700830) (lf 8560145024297365651492) (lf 2885804043)) (node (lf 1071953479747289230) (lf 819749698637578284) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843434569) (lf 1062965521542905892) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943823) (lf 130854501072908) (lf 16040943823) (lf 16040943823))) (node (node (lf 1499287) (lf 900827140743299136) (lf 8707800044979138199594) (lf 1499287)) (node (lf 3825655849) (lf 7822338321638029361206) (lf 3825655849) (lf 3825655849)) (node (lf 1827015) (lf 801715503818178568) (lf 1827015) (lf 1827015)) (node (lf 16577880247) (lf 87970862792724) (lf 16577880247) (lf 16577880247))) (node (node (lf 417827) (lf 8264898036627138740254) (lf 8707800049377184710706) (lf 417827)) (node (lf 141300197744817) (lf 8855355995265201438784) (lf 141300197744817) (lf 141300197744817)) (node (lf 843877) (lf 8707664918298619166728) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 1153035863748902932) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335443) (lf 3178861) (lf 747687701855387684) (lf 1335443)) (node (lf 1417261) (lf 7527091329569755938856) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 116009482878988) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255299691) (lf 792724797103849484) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671480971) (lf 819749701120606252) (lf 7010555472807673069606) (lf 10671480971)) (node (lf 12953460909) (lf 7527172396562072010796) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573325) (lf 950367284923760682) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488242360368) (lf 8707529813608332689422) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3959676955) (lf 107215269642304) (lf 882802288551723056) (lf 3959676955)) (node (lf 138001394393267) (lf 1008906380545622070) (lf 138001394393267) (lf 138001394393267)) (node (lf 614427) (lf 6272559592575707807752) (lf 614427) (lf 614427)) (node (lf 8523833403) (lf 1153011674492731412) (lf 8523833403) (lf 8523833403))) (node (node (lf 10846928731713944436742) (lf 7379517371482252951582) (lf 17181409336) (lf 10846928731713944436742)) (node (lf 1630403) (lf 1080969472141819968) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 140750105935880) (lf 1990819) (lf 1990819)) (node (lf 3309867) (lf 1062939682751217700) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 6567833613938326896676) (lf 13221568645)) (node (lf 130304812884139) (lf 7822284270745919422504) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306960662733) (lf 950352989795991572) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129722466349) (lf 801737494051029004) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5436219405) (lf 837769597188259894) (lf 1153025969352065062) (lf 5436219405)) (node (lf 1089971177395601554) (lf 927836089694666796) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1745107) (lf 1004407182454145074) (lf 1745107) (lf 1745107)) (node (lf 141303419347121) (lf 8707601871202370748430) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14832607381) (lf 112163273293900) (lf 8707718983484380266544) (lf 14832607381)) (node (lf 1564735) (lf 900822188511789114) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 846766899026231304) (lf 2056347) (lf 2056347)) (node (lf 17248952545) (lf 8560081965106489327636) (lf 17248952545) (lf 17248952545))) (node (node (lf 22542605918217) (lf 7379562407478526738462) (lf 140753863868472) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 1008916276150272072) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 103363622584332) (lf 15638241445) (lf 15638241445)) (node (lf 3506497) (lf 1098971778305130538) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 123158389325859) (lf 103365099323428) (lf 13355835527)) (node (lf 11879637135) (lf 8265096200508301541416) (lf 11879637135) (lf 11879637135)) (node (lf 131405666967755) (lf 134155385176180) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080994217999302828) (lf 1098976173398310924) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 5704425491) (lf 100066497904694) (lf 103365501976618) (lf 5704425491)) (node (lf 31339772796967) (lf 8855274924974350483510) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 129756533588076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 882808890587643918) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140627843104918) (lf 123156242088032) (lf 1153052358302613552) (lf 8191210140627843104918)) (node (lf 12953575583) (lf 8855446063959214129210) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 765686707202113544) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 936830091722686484) (lf 3326217) (lf 3326217))) (node (node (lf 57727649128457) (lf 8265060166213724373022) (lf 1098992670905106512) (lf 57727649128457)) (node (lf 57729796874309) (lf 112158642765900) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 1098959680723648524) (lf 16577847527) (lf 16577847527)) (node (lf 3359055) (lf 936846589766008882) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1062957274937262148) (lf 1106053)) (node (lf 10994736881380184383522) (lf 7084324435803647606824) (lf 8781713142954398154832) (lf 10994736881380184383522)) (node (lf 1044949476249747592) (lf 1004384089891045384) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638241481) (lf 801730896981164044) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624270987) (lf 89620801896478) (lf 9002947946860493013028) (lf 13624270987)) (node (lf 1450033) (lf 8264979109117012951084) (lf 1450033) (lf 1450033)) (node (lf 7583965263) (lf 140751649669156) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946281) (lf 1062953972912341004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282224791) (lf 927848738507571264) (lf 1153055656434892842) (lf 12282224791)) (node (lf 34638576115755) (lf 918834387998048310) (lf 34638576115755) (lf 34638576115755)) (node (lf 1630359) (lf 882780298318807048) (lf 1630359) (lf 1630359)) (node (lf 17249001705) (lf 1098966279941685268) (lf 17249001705) (lf 17249001705))) (node (node (lf 1466531) (lf 6862963501421172195358) (lf 8781695112063214223410) (lf 1466531)) (node (lf 141300197728417) (lf 8265069192104676802624) (lf 141300197728417) (lf 141300197728417)) (node (lf 1925349) (lf 936823494652919816) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 9003074038853966594068) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3342701) (lf 8781397866791225835556) (lf 872488965)) (node (lf 24741897609229) (lf 8855256902879259574312) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 116010288283660) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 792726996127137804) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124955783) (lf 918828887084204067) (lf 103365233541158) (lf 113810124955783)) (node (lf 16174817457) (lf 900814491796176940) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353743) (lf 140752455024682) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107217) (lf 792721504877281294) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1532059) (lf 1080973874818842696) (lf 1071953475719856176) (lf 1532059)) (node (lf 138001260109995) (lf 7379562422871689527354) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810643) (lf 7674512142180183867400) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347548) (lf 846770198366470164) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10847144912192639614982) (lf 8264961087021922041886) (lf 140750239547448) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 8855355999663247949896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 7674728314962298044424) (lf 7315726437) (lf 7315726437)) (node (lf 3391797) (lf 765703206855852070) (lf 3391797) (lf 3391797)))) (node (node (node (lf 882795696851320965) (lf 3416479) (lf 7674638258362913259556) (lf 882795696851320965)) (node (lf 130304812884133) (lf 864783495888109608) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697860) (lf 140751649538068) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057873101) (lf 882802288551657484) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1225023082331226120) (lf 900827140072210486) (lf 846773498377797674) (lf 1225023082331226120)) (node (lf 3825623061) (lf 954857687458938924) (lf 3825623061) (lf 3825623061)) (node (lf 1744981) (lf 1099000916571226162) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 765690005736996878) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120958896832666) (lf 113262784905294) (lf 8707746005082144538672) (lf 120958896832666)) (node (lf 35738356211743) (lf 8855355991966666555450) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321741) (lf 8560027915313891016712) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 1153018271562596372) (lf 3162371) (lf 3162371))) (node (node (lf 57727649128487) (lf 8265006123018195828766) (lf 1062953978281427006) (lf 57727649128487)) (node (lf 1630279) (lf 8265069198701746569292) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 140747017928716) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 103365905481776) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 819744752982736926) (lf 1062939679261130788) (lf 1122313)) (node (lf 16040468623) (lf 1008898683964227624) (lf 16040468623) (lf 16040468623)) (node (lf 113813078204559) (lf 950356289404665892) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574799) (lf 107756703383564) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295408787) (lf 900827140340645946) (lf 1098971775351849002) (lf 14295408787)) (node (lf 34638307680295) (lf 7527136373262611120182) (lf 34638307680295) (lf 34638307680295)) (node (lf 729111) (lf 17181409375) (lf 729111) (lf 729111)) (node (lf 7852679253) (lf 140750105985038) (lf 7852679253) (lf 7852679253))) (node (node (lf 1319071) (lf 131952335110256) (lf 936846584397103154) (lf 1319071)) (node (lf 12819292319) (lf 1080966173606936634) (lf 12819292319) (lf 12819292319)) (node (lf 1827023) (lf 792708304966385672) (lf 1827023) (lf 1827023)) (node (lf 3326221) (lf 855787293226024980) (lf 3326221) (lf 3326221))) (node (node (lf 128104447402149) (lf 8265069173412979130398) (lf 1099005865044639848) (lf 128104447402149)) (node (lf 99135164195684672269221896) (lf 8855446074954330406990) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 93469226123276) (lf 15503777959) (lf 15503777959)) (node (lf 3539279) (lf 12617777208) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1062977066146562152) (lf 1597573)) (node (lf 12550774955) (lf 7822194198753371848744) (lf 8781713156148537688168) (lf 12550774955)) (node (lf 5302214667) (lf 1004399483054063624) (lf 5302214667) (lf 5302214667)) (node (lf 16175145129) (lf 882795691481792524) (lf 16175145129) (lf 16175145129))) (node (node (lf 3020005387) (lf 819747494782369827) (lf 9003074047650059616292) (lf 3020005387)) (node (lf 62126769446957) (lf 7379562415175108132908) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 1004399485067329574) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 1062963868517138444) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805764233) (lf 1008913531800387648) (lf 7674647272159237783600) (lf 10805764233)) (node (lf 11585104751532957843482) (lf 927841587118587958) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5973385289) (lf 720654014831771656) (lf 5973385289) (lf 5973385289)) (node (lf 16510779624) (lf 6567779561946705330196) (lf 16510779624) (lf 16510779624))) (node (node (lf 125905692598437) (lf 7600833264370896437278) (lf 1153055656971763762) (lf 125905692598437)) (node (lf 1153027620231151776) (lf 8265096213702441074752) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925351) (lf 140746615619592) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 765702107344224292) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 765702100364902436) (lf 1409392645)) (node (lf 59926672416805) (lf 7600896320263237877800) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947140) (lf 14161510412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 855777391849848844) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739465) (lf 954870334929666092) (lf 1071947978161717286) (lf 1006739465)) (node (lf 1080969475564863656) (lf 8265060173910305767468) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 132506252353737) (lf 116011094638640) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074417) (lf 936836692953399310) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12550627475) (lf 109964250038344) (lf 936852088397889584) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 8265006138411358617658) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827019) (lf 87970057486344) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347548) (lf 8707628896098669903892) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282290311) (lf 7084387480700872769566) (lf 1098992666072973368) (lf 12282290311)) (node (lf 125907840344261) (lf 927851482723237960) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 9002947931467330224136) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 1071947981517602854) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 1153018272636338212) (lf 2617368583)) (node (lf 1062952877965025450) (lf 900812292772921384) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1695823) (lf 116010289201200) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 1098975073886666764) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3422724115) (lf 954863187500105782) (lf 8707655929791062081578) (lf 3422724115)) (node (lf 7852154901) (lf 1080958476891324460) (lf 7852154901) (lf 7852154901)) (node (lf 102762974726248130400632852) (lf 122608297689144) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8892402629997261095088) (lf 846773496498749454) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10551960965571011592206) (lf 116559172304980) (lf 9002947953457562779696) (lf 10551960965571011592206)) (node (lf 69823216705591) (lf 8265069188806141919290) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369933) (lf 747672308692598792) (lf 8389369933) (lf 8389369933)) (node (lf 3252619) (lf 7231925398996240449556) (lf 3252619) (lf 3252619))) (node (node (lf 31339370061861) (lf 7527172388865490616350) (lf 1044942878306795588) (lf 31339370061861)) (node (lf 15503794375) (lf 8265096220299510841420) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 792714901499052044) (lf 1892455) (lf 1892455)) (node (lf 3375433) (lf 1044931881311469616) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13490004103) (lf 864780749256523806) (lf 855787294299766820) (lf 13490004103)) (node (lf 12819193999) (lf 7084369473998944649260) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125265038) (lf 116009483042852) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584177088541573198) (lf 130849266139148) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 14295408773) (lf 1008908582051905594) (lf 936852087995236394) (lf 14295408773)) (node (lf 135802505322675) (lf 8855301946572114755638) (lf 135802505322675) (lf 135802505322675)) (node (lf 778263) (lf 140752455336016) (lf 778263) (lf 778263)) (node (lf 134706416615636) (lf 8707800029585975410702) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 15100813471) (lf 6346436652957855711262) (lf 855787295239290930) (lf 15100813471)) (node (lf 1441187619047669808) (lf 7822320312737077985344) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 7674638242969750470664) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375377) (lf 1062952876085444628) (lf 3375377) (lf 3375377))) (node (node (lf 97318121808009) (lf 8265096195010743402526) (lf 140753327587436) (lf 97318121808009)) (node (lf 114912455614661) (lf 1080977168723214414) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960349040712) (lf 12617777164) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473749) (lf 129753110380600) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 140753327358060) (lf 1597575)) (node (lf 12550758539) (lf 774711503340535848) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 122608164077576) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 1071946878649925644) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 1008913530189774888) (lf 765703199876530214) (lf 1171471)) (node (lf 7583703081) (lf 8265006130714777223212) (lf 7583703081) (lf 7583703081)) (node (lf 6510223433) (lf 950357389318963242) (lf 6510223433) (lf 6510223433)) (node (lf 62129722499121) (lf 140753326931980) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10067542152) (lf 107215269625920) (lf 9002812845468741419056) (lf 10067542152)) (node (lf 105016045559963) (lf 954863184882860086) (lf 105016045559963) (lf 105016045559963)) (node (lf 761883) (lf 7010402333927667777544) (lf 761883) (lf 761883)) (node (lf 8523849851) (lf 7231862348601457147924) (lf 8523849851) (lf 8523849851))) (node (node (lf 8412490009117514285188) (lf 774706005648179230) (lf 127555966140472) (lf 8412490009117514285188)) (node (lf 1597507) (lf 8855446067257749012544) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 1044938476770623496) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 103365100175396) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 8707628904894762926116) (lf 4630683653)) (node (lf 103915728511147) (lf 837761898123837480) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323595) (lf 17181696012) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 1062942977795899404) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435940873) (lf 94568939749420) (lf 1044938478783889446) (lf 5435940873)) (node (lf 133603213631667) (lf 7822347323339725979692) (lf 133603213631667) (lf 133603213631667)) (node (lf 1080987069898670284) (lf 1062965522348212272) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 141303419347177) (lf 6493992582353198022670) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12684845205) (lf 1080976073842098252) (lf 1098981674983522352) (lf 12684845205)) (node (lf 12953559227) (lf 7600959380553625829434) (lf 12953559227) (lf 12953559227)) (node (lf 2056403) (lf 1062937482117349384) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902398014) (lf 792714902036152340) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8486322021408760414342) (lf 8264979101420431556638) (lf 140753058463800) (lf 8486322021408760414342)) (node (lf 125907571875973) (lf 954873080487510088) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 738668406630367244) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 103365502828586) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 7674647265562168016932) (lf 11208302727)) (node (lf 12819243179) (lf 8265060171711282511912) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929465358) (lf 116011228725310) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152620) (lf 882803388063301644) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013723795) (lf 1080963977066709046) (lf 801734195918815274) (lf 12013723795)) (node (lf 7852040213) (lf 7527109351664846848054) (lf 7852040213) (lf 7852040213)) (node (lf 1098999269653364932) (lf 129757338239032) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852679219) (lf 8707664921597154050062) (lf 7852679219) (lf 7852679219))) (node (node (lf 86441664369572064459407374) (lf 1080987066810892384) (lf 1153049059767681072) (lf 86441664369572064459407374)) (node (lf 12953575611) (lf 8265096210403906191418) (lf 12953575611) (lf 12953575611)) (node (lf 14832804045) (lf 8781397851398063046664) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 9002812830075578630164) (lf 3514795) (lf 3514795))) (node (node (lf 57728185999397) (lf 8855337962174994251806) (lf 140750643232836) (lf 57728185999397)) (node (lf 15503777927) (lf 8855446073854818779212) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 855765297221763084) (lf 16040927463) (lf 16040927463)) (node (lf 3391821) (lf 140749300826160) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900812293645844612) (lf 927848736225869854) (lf 1062952877159186468) (lf 900812293645844612)) (node (lf 16040386703) (lf 7822239236948668891180) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412365) (lf 1004407181514620964) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194347) (lf 107764756545548) (lf 16175194347) (lf 16175194347))) (node (node (lf 3691241495) (lf 107214866972730) (lf 1098981674580869162) (lf 3691241495)) (node (lf 1107986125593821334) (lf 8265042165009354391606) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 103367511432038938879508502) (lf 666607512983797768) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800631) (lf 738678309751390228) (lf 8523800631) (lf 8523800631))) (node (node (lf 15101075617) (lf 7379454321087469649950) (lf 1062952878098710578) (lf 15101075617)) (node (lf 175926222979120) (lf 900825487046672448) (lf 175926222979120) (lf 175926222979120)) (node (lf 141302345375905) (lf 846774595607740424) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178773) (lf 1153025968144105492) (lf 3178773) (lf 3178773))) (node (node (lf 792726454291169416) (lf 8855446048566051340318) (lf 1153035866567475262) (lf 792726454291169416)) (node (lf 128106595147913) (lf 1008922873220038740) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960348811304) (lf 127554087092236) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3473751) (lf 104466222415934) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 17181409440) (lf 90117)) (node (lf 1044931881915941000) (lf 86869875327006) (lf 8707908152260916215888) (lf 1044931881915941000)) (node (lf 1044949476249747652) (lf 1080987064327864416) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257833) (lf 747687700647411724) (lf 15638257833) (lf 15638257833))) (node (node (lf 5033517067) (lf 1080971123556745246) (lf 8707718976887310499876) (lf 5033517067)) (node (lf 1071961176731369614) (lf 7084387488397454164012) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 5436465225) (lf 1062972118612672548) (lf 5436465225) (lf 5436465225)) (node (lf 16040911055) (lf 134153036005388) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671546515) (lf 918839888039215168) (lf 8781713122063677227050) (lf 10671546515)) (node (lf 35737953558569) (lf 8265060179407863906358) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023647) (lf 74770548883464) (lf 2023647) (lf 2023647)) (node (lf 16577781943) (lf 103364831641620) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351843) (lf 756691607138664478) (lf 8781587025672157134898) (lf 1351843)) (node (lf 141300197744801) (lf 918839885421969472) (lf 141300197744801) (lf 141300197744801)) (node (lf 876647) (lf 8781451894593591590920) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 8707908119275567382548) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3195245) (lf 846768000416923684) (lf 1597587)) (node (lf 26941055131685) (lf 7600878305864728363048) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 122606552645644) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 91263223513100) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955787) (lf 878301994438541356) (lf 7674638259462424887334) (lf 113810124955787)) (node (lf 16174686381) (lf 7600959372857044434988) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595533) (lf 1044951123436044330) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312604388730732592) (lf 9002677718788222386190) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1302683) (lf 918844288233209928) (lf 936845484885475376) (lf 1302683)) (node (lf 103916399583387) (lf 1080963974449463350) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007643) (lf 6493920521460625080328) (lf 1007643) (lf 1007643)) (node (lf 16846315707) (lf 6494019607249497178132) (lf 16846315707) (lf 16846315707))) (node (node (lf 10847144912192706764834) (lf 7527091324072197799966) (lf 936853181466918968) (lf 10847144912192706764834)) (node (lf 1663171) (lf 105561572999232) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 7674701293364533772296) (lf 1597603) (lf 1597603)) (node (lf 3326251) (lf 1071946882005975076) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 792723698129174564) (lf 11074183301)) (node (lf 103915728511141) (lf 8265006128515753967656) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960629957) (lf 1004410478975811604) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792429645) (lf 96760781733900) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5436219401) (lf 878304194132918326) (lf 1153049059096592422) (lf 5436219401)) (node (lf 1089973376418857106) (lf 8265096202707324796972) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728707) (lf 1004417078058942514) (lf 1728707) (lf 1728707)) (node (lf 132507057660081) (lf 9002749776382260445198) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 103364831690900) (lf 954876381639639118) (lf 1153025970023153712) (lf 103364831690900)) (node (lf 35738356244535) (lf 7600977394952135344186) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956932425629850) (lf 7010501413119470108680) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248952513) (lf 8707655917696434176020) (lf 17248952513) (lf 17248952513))) (node (node (lf 57727112241189) (lf 7527136360068471586846) (lf 882809993186279486) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 1080973870054113352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 855761998686830604) (lf 16443613413) (lf 16443613413)) (node (lf 3522881) (lf 140748898172970) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 13087244323) (lf 855774093315080228) (lf 11208417415)) (node (lf 16040468647) (lf 954855488435683368) (lf 16040468647) (lf 16040468647)) (node (lf 114912858300559) (lf 1004393987374891044) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 140749434142732) (lf 1957999) (lf 1957999))) (node (node (lf 1243039678052057092) (lf 107214598553654) (lf 882798990016839722) (lf 1243039678052057092)) (node (lf 31339772796951) (lf 837769594571014198) (lf 31339772796951) (lf 31339772796951)) (node (lf 729171) (lf 129757338894444) (lf 729171) (lf 729171)) (node (lf 16846315699) (lf 936852086116188174) (lf 16846315699) (lf 16846315699))) (node (node (lf 8191210140627843104910) (lf 123158389571680) (lf 1153055656837546032) (lf 8191210140627843104910)) (node (lf 12819325111) (lf 1008908579434659898) (lf 12819325111) (lf 12819325111)) (node (lf 1040479) (lf 846770197561163784) (lf 1040479) (lf 1040479)) (node (lf 3178765) (lf 1062930883168108564) (lf 3178765) (lf 3178765))) (node (node (lf 57728185999369) (lf 8855355976573503766558) (lf 140751448539216) (lf 57728185999369)) (node (lf 44535120437257) (lf 8855392031758801862734) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 140747420631052) (lf 16040911047) (lf 16040911047)) (node (lf 3408207) (lf 1062947379332612146) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1062963872007028816) (lf 1138821)) (node (lf 10994736873683535806474) (lf 7379472340983537303592) (lf 1153051260938453072) (lf 10994736873683535806474)) (node (lf 1044949476249731208) (lf 1004392885984198664) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638241449) (lf 90163711868940) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476885643) (lf 107212987940894) (lf 1153035864822644772) (lf 11476885643)) (node (lf 35737416605737) (lf 8855274919476792344620) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750395977) (lf 140752454975524) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 140750239547404) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282159239) (lf 954868685058244672) (lf 801737494453698608) (lf 12282159239)) (node (lf 11584834533905444192282) (lf 7822347328837284118582) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2023575) (lf 936823494652559368) (lf 2023575) (lf 2023575)) (node (lf 17248985321) (lf 140748226986004) (lf 17248985321) (lf 17248985321))) (node (node (lf 3020234789) (lf 7084324430306089467934) (lf 8781713126461723738162) (lf 3020234789)) (node (lf 141300197630113) (lf 8855365002464456196160) (lf 141300197630113) (lf 141300197630113)) (node (lf 1990885) (lf 1044909887320424456) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 1153051256911921172) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3162479) (lf 1153012775078117412) (lf 1409359877)) (node (lf 59926403964965) (lf 819747499480105000) (lf 59926403964965) (lf 59926403964965)) (node (lf 59929625501773) (lf 122607358050316) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906726091) (lf 801734195516096524) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892706439) (lf 918828892922937388) (lf 936839987327336486) (lf 13892706439)) (node (lf 106114751766697) (lf 900814491930394668) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085556937) (lf 1004400585250062384) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107185) (lf 801728704132038670) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671579283) (lf 109962102538312) (lf 1098975073886732336) (lf 10671579283)) (node (lf 7010609527555859234970) (lf 7527136375461634375738) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810635) (lf 8707529810309797806088) (lf 1810635) (lf 1810635)) (node (lf 1711436586065756268) (lf 7231889370199221420052) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12282306727) (lf 8855256897381701435422) (lf 1062957271447273528) (lf 12282306727)) (node (lf 97926681115941660810297348) (lf 918844283602698312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 8560226073697495678984) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 801732003874881574) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3441021) (lf 8560081973902582349860) (lf 1105927)) (node (lf 846773498580123812) (lf 7527172394363048755240) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1062970472298815690) (lf 140752454844436) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057873069) (lf 936845484885409804) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1225023082331209736) (lf 918841538581725238) (lf 7010555475006696325162) (lf 1225023082331209736)) (node (lf 7852204083) (lf 8855446056262632734764) (lf 7852204083) (lf 7852204083)) (node (lf 64327135043605) (lf 140752455090226) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419117745) (lf 846770197963816974) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 120958896783508) (lf 113262784921678) (lf 8560226095687728234544) (lf 120958896783508)) (node (lf 69823350956087) (lf 918836586887086138) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389402717) (lf 8781388844198808289288) (lf 8389402717) (lf 8389402717)) (node (lf 3187075) (lf 801722101290909716) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174537) (lf 8855301933377975222302) (lf 1098982775300456510) (lf 31338833174537)) (node (lf 5302198343) (lf 8855365009061525962828) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 87970862497804) (lf 16443547813) (lf 16443547813)) (node (lf 3227973) (lf 855780696961564720) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899282953) (lf 878301993499017246) (lf 1071946878650089508) (lf 4899282953)) (node (lf 12819194023) (lf 1080956278002286632) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125297862) (lf 1004399484933111844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291535) (lf 114354578456588) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220741) (lf 918841538850160698) (lf 140748897321002) (lf 1220741)) (node (lf 93696104730989123407855638) (lf 7600923349557583544374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680007) (lf 17181696188) (lf 680007) (lf 680007)) (node (lf 8389566549) (lf 7674701296663068655630) (lf 8389566549) (lf 8389566549))) (node (node (lf 12953329823) (lf 131954482593904) (lf 1062947375842525234) (lf 12953329823)) (node (lf 864796144299327646) (lf 102263038115898) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1826975) (lf 846773496096096264) (lf 1826975) (lf 1826975)) (node (lf 3211535) (lf 882808890990297108) (lf 3211535) (lf 3211535))) (node (node (lf 97318121824393) (lf 8855364983772758523934) (lf 140753059151976) (lf 97318121824393)) (node (lf 99135754491495030974873608) (lf 1008919574550937678) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 9076870068535266164902) (lf 96767761055756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375445) (lf 104464342564920) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1071984265401319528) (lf 1138823)) (node (lf 11611234443) (lf 8264916056523206393896) (lf 1153052362060709992) (lf 11611234443)) (node (lf 99740291179273090748661770) (lf 1004400582565707784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789159081) (lf 936838887815544844) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5167489035) (lf 819747495654899752) (lf 1153051257985663012) (lf 5167489035)) (node (lf 7583703085) (lf 7527136367765052981292) (lf 7583703085) (lf 7583703085)) (node (lf 6510223437) (lf 122606687027238) (lf 6510223437) (lf 6510223437)) (node (lf 62129856716849) (lf 140751447654412) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805747849) (lf 1080969474624847936) (lf 8560090987698906873904) (lf 10805747849)) (node (lf 94905178124557991190806554) (lf 927841587252805686) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288969) (lf 6493893499862860808200) (lf 6510288969) (lf 6510288969)) (node (lf 17181884648) (lf 738671706507608084) (lf 17181884648) (lf 17181884648))) (node (node (lf 125905424130181) (lf 7822194193255813709854) (lf 104466221613112) (lf 125905424130181)) (node (lf 9445602264933595480224) (lf 8855392024062220468288) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1990887) (lf 855787292420718600) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 792723705108496420) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 846770199440212004) (lf 2483134469)) (node (lf 59926672416781) (lf 7822257249148155150376) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827885064449117683724) (lf 14966816780) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 882798990016725004) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288457229) (lf 1008900885470511148) (lf 140748628885542) (lf 3288457229)) (node (lf 1466419) (lf 8855355984270085161004) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966728) (lf 122608164405296) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419363537) (lf 1062937482520002574) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12550627467) (lf 954875282128011340) (lf 1044938479454978096) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 8855301948771138011194) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056415) (lf 103364831543304) (lf 2056415) (lf 2056415)) (node (lf 1711436585663037532) (lf 9002776801278559600660) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 15503646887) (lf 7379535385880762466334) (lf 140751447654456) (lf 15503646887)) (node (lf 112713432342661) (lf 927851482857455688) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 1153035862943596552) (lf 7315693637) (lf 7315693637)) (node (lf 3391803) (lf 140748629737510) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617434119) (lf 3359103) (lf 801730897383931940) (lf 2617434119)) (node (lf 1062952877763674276) (lf 900812292907139112) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028331806735) (lf 122607358967856) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057627309) (lf 140749299908620) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 954870335600754742) (lf 8781442906086034505770) (lf 10134659219)) (node (lf 3825508373) (lf 1080958477025542188) (lf 3825508373) (lf 3825508373)) (node (lf 102762974726246480931749908) (lf 122609505796152) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445818464106941382832) (lf 7674638246268285353998) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10551960982613777399830) (lf 116561319788628) (lf 1153035865627951152) (lf 10551960982613777399830)) (node (lf 69823216705567) (lf 8855364999165921312826) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305045) (lf 846767998537875464) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 7674647256766074994708) (lf 3293443) (lf 3293443))) (node (node (lf 26940786647049) (lf 7600959365160463040542) (lf 1062957276816310340) (lf 26940786647049)) (node (lf 13490512007) (lf 8855392030659290234956) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 801722100888010764) (lf 7449944167) (lf 7449944167)) (node (lf 3424585) (lf 1062946279820984368) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11342520453) (lf 878307491057238046) (lf 882808892064038948) (lf 11342520453)) (node (lf 16040583339) (lf 7379517379178834346028) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092016033906830) (lf 122606552809508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584177088541540430) (lf 134148203675660) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1237015) (lf 1008913531397734458) (lf 1044938479052324906) (lf 1237015)) (node (lf 855784546461073558) (lf 864791192335286326) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974919) (lf 140753462091886) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 8781587005880947834894) (lf 2023543) (lf 2023543))) (node (node (lf 1581217) (lf 6715371534432717832222) (lf 882808893003563058) (lf 1581217)) (node (lf 175926223028280) (lf 8265042170506912530496) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348696) (lf 8560081958509419560968) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457297) (lf 1098981673104474132) (lf 3457297) (lf 3457297))) (node (node (lf 128104984289445) (lf 8855392005370522796062) (lf 140753461805166) (lf 128104984289445)) (node (lf 128106595147973) (lf 113258154393678) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040680) (lf 104464342564876) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490133) (lf 130852622024760) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 140753864228980) (lf 1204363)) (node (lf 15772115115) (lf 6863008542915004121128) (lf 15772115115) (lf 15772115115)) (node (lf 15772278987) (lf 950373879711924232) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 1098968476816801804) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080497675) (lf 107213659013160) (lf 846770199574429734) (lf 2080497675)) (node (lf 7583834161) (lf 8855301941074556616748) (lf 7583834161) (lf 7583834161)) (node (lf 7583965257) (lf 116009885696042) (lf 7583965257) (lf 7583965257)) (node (lf 62129454063665) (lf 140753461166092) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10738647176) (lf 105561572507683) (lf 1153019372953288752) (lf 10738647176)) (node (lf 138001528627387) (lf 954863185017077814) (lf 138001528627387) (lf 138001528627387)) (node (lf 1007699) (lf 7674485120582419595272) (lf 1007699) (lf 1007699)) (node (lf 8389615675) (lf 7674584206371291693076) (lf 8389615675) (lf 8389615675))) (node (node (lf 1026913085091496068) (lf 774706005782396958) (lf 129754989428792) (lf 1026913085091496068)) (node (lf 565315) (lf 1008911877969543232) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1062952875280138248) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 855774099891798052) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3506545) (lf 8781415881189735350308) (lf 4630814725)) (node (lf 130304007577771) (lf 7379562412976084877352) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 87970460360718) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1071950177184858124) (lf 1941613) (lf 1941613))) (node (node (lf 5436219407) (lf 107213927448620) (lf 1062952877293404198) (lf 5436219407)) (node (lf 133602945163411) (lf 8265069181109560524844) (lf 133602945163411) (lf 133602945163411)) (node (lf 1080987069898670280) (lf 140751649767472) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057856721) (lf 738668407972724750) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12684894357) (lf 112161125793868) (lf 140750106263600) (lf 12684894357)) (node (lf 12685107373) (lf 7822320309438543102010) (lf 12685107373) (lf 12685107373)) (node (lf 1728667) (lf 6125057697579801018376) (lf 1728667) (lf 1728667)) (node (lf 14093884496544365527102) (lf 846773496901402644) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1384489) (lf 8855274911780210950174) (lf 1071986461069115448) (lf 1384489)) (node (lf 125908377247941) (lf 954873080621727816) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 765690004797243404) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 882798996190953514) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 8707664933691781955620) (lf 13355786375)) (node (lf 11879669903) (lf 918826691416653864) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929432590) (lf 122608298491966) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855504637150434525356) (lf 936846584397053964) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013756563) (lf 1080971125167358006) (lf 846774597889441834) (lf 12013756563)) (node (lf 1387172460663029796) (lf 7600896327959819272246) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 990909030104334484) (lf 130856849883192) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896691) (lf 855761998687174670) (lf 16577896691) (lf 16577896691))) (node (node (lf 88521357582479) (lf 1080987068958376032) (lf 8781713125362212110384) (lf 88521357582479)) (node (lf 106115691405471) (lf 8855392020763685584954) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810645) (lf 1153012773199069192) (lf 1810645) (lf 1810645)) (node (lf 3178761) (lf 1153019371074240532) (lf 3178761) (lf 3178761))) (node (node (lf 57727112224777) (lf 900806795214782494) (lf 1044949475376562256) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 1008918475039309900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 882786895388639244) (lf 16577798375) (lf 16577798375)) (node (lf 3457357) (lf 97867272749106) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1138699) (lf 954870333990141982) (lf 1071960076413943844) (lf 1138699)) (node (lf 16040583311) (lf 8264961094718503436332) (lf 16040583311) (lf 16040583311)) (node (lf 62127843434573) (lf 950373881590972452) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058063) (lf 114361826410508) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237139) (lf 102265521160250) (lf 140750106214442) (lf 1237139)) (node (lf 1107989974220062870) (lf 8855337975369133785142) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728711) (lf 87970057125896) (lf 1728711) (lf 1728711)) (node (lf 2023667) (lf 765699907515662356) (lf 2023667) (lf 2023667))) (node (node (lf 303139) (lf 7527028273677414498334) (lf 1098981675117740082) (lf 303139)) (node (lf 106115691421873) (lf 7600977398250670227520) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214564942032) (lf 7231925392399170682888) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359007) (lf 8707745989688981749780) (lf 3359007) (lf 3359007))) (node (node (lf 1044931881915957412) (lf 1008893186271871006) (lf 1153049060707205182) (lf 1044931881915957412)) (node (lf 128107132035269) (lf 1080980467123880020) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960214593576) (lf 129753110380556) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3359067) (lf 107764757299268) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 1062953976402378814) (lf 90119)) (node (lf 1400875) (lf 6715389554328785485864) (lf 8781695128555888640080) (lf 1400875)) (node (lf 936859236700815496) (lf 123153759043680) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175145189) (lf 765702099425329164) (lf 16175145189) (lf 16175145189))) (node (node (lf 10403045515) (lf 89620801880094) (lf 1153025969217847332) (lf 10403045515)) (node (lf 1071961176731336846) (lf 7600896322462261133356) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192783) (lf 1098994318561935396) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796814) (lf 17181409292) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12282159251) (lf 918841539252813888) (lf 9003074050948594499626) (lf 12282159251)) (node (lf 4362543145) (lf 8855355989767643299894) (lf 4362543145) (lf 4362543145)) (node (lf 1826967) (lf 103363219914760) (lf 1826967) (lf 1826967)) (node (lf 17249001717) (lf 855771900063236116) (lf 17249001717) (lf 17249001717))) (node (node (lf 1368227) (lf 756691607272882206) (lf 9002947954557074407474) (lf 1368227)) (node (lf 106115557105825) (lf 918839885556187200) (lf 106115557105825) (lf 106115557105825)) (node (lf 106994141370981130044981282) (lf 103363220275208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 8781695095570539806740) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 7674593222366639472676) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 7822239234749645635624) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551710789) (lf 116009885581324) (lf 59928551710789) (lf 59928551710789)) (node (lf 7181262891) (lf 103365233393676) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 900814494413422636) (lf 8560081975002093977638) (lf 13892706443)) (node (lf 12953460905) (lf 7822320301741961707564) (lf 12953460905) (lf 12953460905)) (node (lf 123709085573321) (lf 1062972119015325738) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107241) (lf 738678309348737038) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269907) (lf 954873083104755784) (lf 1044931877552980016) (lf 1269907)) (node (lf 138001394393259) (lf 1080963974583681078) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608356753915930) (lf 846758102933078024) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16846250171) (lf 6567806583544469602324) (lf 16846250171) (lf 16846250171))) (node (node (lf 10847144904496058220550) (lf 7600878300367170224158) (lf 1062953972912341048) (lf 10847144904496058220550)) (node (lf 1613893) (lf 7600977402648716738632) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 8560145008904202862600) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178801) (lf 1098968479770247204) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 846773497975144484) (lf 13221666949)) (node (lf 130304007577765) (lf 8855301938875533361192) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 1004417076045676564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 103365904564236) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225023080049508360) (lf 864791194952532022) (lf 6567833617236861780010) (lf 1225023080049508360)) (node (lf 8929061901273685835922) (lf 8855392013067104190508) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990867) (lf 1062972119552196658) (lf 1990867) (lf 1990867)) (node (lf 141303419314385) (lf 846767998940528654) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 120957017735316) (lf 954876383787122766) (lf 7674728336952530599984) (lf 120957017735316)) (node (lf 35738356244511) (lf 7822338323837052616762) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810525) (lf 7231862342004387381256) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 8781442893991406600212) (lf 17248821441) (lf 17248821441))) (node (node (lf 31339370061863) (lf 7600923336363444011038) (lf 936853188714823742) (lf 31339370061863)) (node (lf 8412670170696942895236) (lf 1080973870188331080) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 936826793187459084) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 801737501433020464) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 878294296917508126) (lf 936838887815708708) (lf 13356032135)) (node (lf 12819243151) (lf 8855446054063609479208) (lf 12819243151) (lf 12819243151)) (node (lf 114912858267791) (lf 950352990869733412) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574827) (lf 12616925196) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1220755) (lf 864793393975787578) (lf 1044928579018096682) (lf 1220755)) (node (lf 34638441930791) (lf 837769594705231926) (lf 34638441930791) (lf 34638441930791)) (node (lf 729159) (lf 17181409363) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 1044938477173276686) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191210140627843072142) (lf 131952335093872) (lf 103366038847538) (lf 8191210140627843072142)) (node (lf 105015911309471) (lf 1008908579568877626) (lf 105015911309471) (lf 105015911309471)) (node (lf 778271) (lf 7674611221371986198536) (lf 778271) (lf 778271)) (node (lf 3244301) (lf 1098959680723943444) (lf 3244301) (lf 3244301))) (node (node (lf 97318121824421) (lf 918821193724297246) (lf 1062977068025610344) (lf 97318121824421)) (node (lf 57729259970569) (lf 954876379022393422) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 90170691190796) (lf 16040911015) (lf 16040911015)) (node (lf 3457359) (lf 1098976176351641650) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1071971071261786192) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 7527046293573482151976) (lf 1153052360450097232) (lf 90068884532266470469812234)) (node (lf 1663051) (lf 1004393985495842824) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 103365099159564) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624500363) (lf 774711505823563816) (lf 1153049058962374692) (lf 13624500363)) (node (lf 3288703017) (lf 837764097012875308) (lf 3288703017) (lf 3288703017)) (node (lf 62127843418185) (lf 950352991003951142) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 1062957271447273484) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10805764245) (lf 954870336271843392) (lf 846774598292095024) (lf 10805764245)) (node (lf 11585104751532957909034) (lf 8265069186607118663734) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1108007568218308758) (lf 1062924286097981448) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 140753999134952) (lf 6272631656766815633428) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 88255274378863047984037892) (lf 7379472335485979164702) (lf 9003074055346641010738) (lf 88255274378863047984037892)) (node (lf 869299194305052832) (lf 927847084676726848) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1876163) (lf 1062924286098341896) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 1153055654958497812) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3211631) (lf 6494019616045590200356) (lf 2483101701)) (node (lf 59926403964941) (lf 819747499614322728) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 14160429068) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 93462246801420) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892837519) (lf 918841537910636588) (lf 1044926379994841126) (lf 13892837519)) (node (lf 132503030833321) (lf 7600977387255553949740) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579145) (lf 116010288349232) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363561) (lf 87970460139534) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671579275) (lf 109964250021960) (lf 140749299974192) (lf 10671579275)) (node (lf 9224227824150620029098) (lf 7600923351756606799930) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056413) (lf 765699906710355976) (lf 2056413) (lf 2056413)) (node (lf 1711436586065756252) (lf 7674611227969055965204) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 11342766215) (lf 819742001921966110) (lf 1044949469739221048) (lf 11342766215)) (node (lf 97926681115943859833552900) (lf 8265069196502723313736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 8707800026287440527368) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 91270202982438) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3473789) (lf 8707655926492527198244) (lf 1006706695)) (node (lf 8707709976289488486564) (lf 7822320299542938452008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472097464516) (lf 122606553661476) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307900154029) (lf 1062946276330831884) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1204243) (lf 927841589735833654) (lf 7231916403891613597738) (lf 1204243)) (node (lf 3422855189) (lf 1008900882853265452) (lf 3422855189) (lf 3422855189)) (node (lf 102762974726248130400632900) (lf 14161510456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107210014928) (lf 8707628892800135020558) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 120958896832660) (lf 1008922877850550356) (lf 8707800048277673082928) (lf 120958896832660)) (node (lf 69823350956063) (lf 918836587021303866) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 1153011673687425032) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 846774596413046804) (lf 3195139) (lf 3195139))) (node (node (lf 57728185999399) (lf 864777998195752990) (lf 140750240579646) (lf 57728185999399)) (node (lf 6912811079) (lf 927853681746493516) (lf 6912811079) (lf 6912811079)) (node (lf 15369543845) (lf 738671705165299724) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 882802294725836848) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205152082650513412) (lf 837759151492251678) (lf 1098968476816965668) (lf 9740205152082650513412)) (node (lf 11476983951) (lf 92367433465896) (lf 11476983951) (lf 11476983951)) (node (lf 8191291231262545068174) (lf 950357388916310052) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584177088541573222) (lf 127550328602636) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1745045) (lf 954865386523361338) (lf 855787294702420010) (lf 1745045)) (node (lf 93696104730989123407757334) (lf 7822284278442500816950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974931) (lf 140751649882174) (lf 974931) (lf 974931)) (node (lf 16443662549) (lf 8781505941087655018510) (lf 16443662549) (lf 16443662549))) (node (node (lf 15100813471) (lf 10939777148) (lf 1098976173398360114) (lf 15100813471)) (node (lf 1581121) (lf 7527172407557188288576) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 7010555456314998652936) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 936852086518841364) (lf 3244303) (lf 3244303))) (node (node (lf 128104984289447) (lf 927828392979054622) (lf 1071986466303623276) (lf 128104984289447)) (node (lf 99135754527527676485877768) (lf 1008919574685155406) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 97867272699916) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 114359947362360) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1071986464424575084) (lf 1204359)) (node (lf 15772000427) (lf 8855211866882985787432) (lf 1153055660864077932) (lf 15772000427)) (node (lf 13893214411) (lf 122604673761288) (lf 13893214411) (lf 13893214411)) (node (lf 15638012073) (lf 1044925280483049484) (lf 15638012073) (lf 15638012073))) (node (node (lf 5167751181) (lf 878301994170105896) (lf 1153055656032239652) (lf 5167751181)) (node (lf 4362477609) (lf 7600923344060025405484) (lf 4362477609) (lf 4362477609)) (node (lf 7583965261) (lf 950356289807319082) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695761) (lf 1071986461069115404) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 87970997764232) (lf 1080971125838446656) (lf 8707664940288851722288) (lf 87970997764232)) (node (lf 105016045559987) (lf 8265096208204882935862) (lf 105016045559987) (lf 105016045559987)) (node (lf 761931) (lf 639585917635510280) (lf 761931) (lf 761931)) (node (lf 17181868264) (lf 846766899831537684) (lf 17181868264) (lf 17181868264))) (node (node (lf 774711505958748292) (lf 8264916051025648255006) (lf 107764756545592) (lf 774711505958748292)) (node (lf 1153027620231053472) (lf 954868682440998976) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1892547) (lf 882808890184990728) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 801730904363253796) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 7010528450110397169700) (lf 4630618117)) (node (lf 59926403915789) (lf 8264979106917989695528) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 129757338238988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 936842186350477324) (lf 16846250155) (lf 16846250155))) (node (node (lf 5435940877) (lf 1008913530458210348) (lf 855787294433984550) (lf 5435940877)) (node (lf 3959873587) (lf 918828890305691692) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322191048) (lf 950363986791481392) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303419363505) (lf 1071944681774759950) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805797013) (lf 954875284275494988) (lf 1062952877964492848) (lf 10805797013)) (node (lf 9224227823600260169882) (lf 864793391358541882) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826971) (lf 855771899257929736) (lf 1826971) (lf 1826971)) (node (lf 69827243663423) (lf 1153014973027663892) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 15503515783) (lf 7527109338470707314718) (lf 1062977062656868408) (lf 15503515783)) (node (lf 125908377215173) (lf 8265096218100487585864) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 1153049057083326472) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 792727003643379754) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 846774597486788644) (lf 9597689991)) (node (lf 1062952877965025444) (lf 7600977385056530694184) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100949364644900102929465414) (lf 14161281080) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307497500845) (lf 97860293378060) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403094675) (lf 1008906383028650038) (lf 9002803834970951778346) (lf 10403094675)) (node (lf 7852204069) (lf 94566456721452) (lf 7852204069) (lf 7852204069)) (node (lf 134705007206549) (lf 127558314950712) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445818463007429755056) (lf 8707655914397899292686) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10551960982613777399822) (lf 116559172321364) (lf 8707908134668730171440) (lf 10551960982613777399822)) (node (lf 69823216672799) (lf 927843786141843514) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305037) (lf 7674593206973476683784) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 8560090972305744085012) (lf 3318163) (lf 3318163))) (node (node (lf 57727649128485) (lf 7822320294045380313118) (lf 1071964476071067716) (lf 57727649128485)) (node (lf 15503843527) (lf 954875279510765644) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 81367618715660) (lf 7047274535) (lf 7047274535)) (node (lf 3342667) (lf 1071953479075741744) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13490004101) (lf 900827138461597726) (lf 936852087592583204) (lf 13490004101)) (node (lf 16040419471) (lf 7527091331768779194412) (lf 16040419471) (lf 16040419471)) (node (lf 1712209) (lf 116011094540324) (lf 1712209) (lf 1712209)) (node (lf 13503584176538450182222) (lf 17180327948) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2080563219) (lf 1080971125435793466) (lf 1062952877561839658) (lf 2080563219)) (node (lf 1107989974220161190) (lf 864791192469504054) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 581655) (lf 140753864745076) (lf 581655) (lf 581655)) (node (lf 8523800691) (lf 1153035863346249742) (lf 8523800691) (lf 8523800691))) (node (node (lf 1843361) (lf 6862945487022662680606) (lf 936852088532107314) (lf 1843361)) (node (lf 175926223028272) (lf 8855337980866691924032) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348688) (lf 8707655911099364409352) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490065) (lf 140750106034196) (lf 3490065) (lf 3490065))) (node (node (lf 128104447385737) (lf 954849990743326750) (lf 140753864458356) (lf 128104447385737)) (node (lf 110514274869385) (lf 8855446078252865290324) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 107762877497356) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359063) (lf 134151156957240) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335435) (lf 3309929) (lf 6272640672762163413028) (lf 1335435)) (node (lf 15771984011) (lf 7084369471799921393704) (lf 15771984011) (lf 15771984011)) (node (lf 13893197963) (lf 1004417075240370184) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 140748494503948) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301854223) (lf 92369916510248) (lf 792724797640802342) (lf 5301854223)) (node (lf 11216124835161333661736) (lf 864785694777147436) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 7584096337) (lf 116011094589482) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510992464) (lf 140753863868428) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10738630792) (lf 105564056043584) (lf 103365904629808) (lf 10738630792)) (node (lf 103916399648939) (lf 8855446061760190873654) (lf 103916399648939) (lf 103916399648939)) (node (lf 679963) (lf 8707502788712033533960) (lf 679963) (lf 679963)) (node (lf 8523833459) (lf 8707601874500905631764) (lf 8523833459) (lf 8523833459))) (node (node (lf 1026915284114751620) (lf 6863008537417445982238) (lf 130854501072952) (lf 1026915284114751620)) (node (lf 614467) (lf 1008911878103760960) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1071960074534895624) (lf 1925283) (lf 1925283)) (node (lf 3195179) (lf 936838893184614436) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 9002776810074652622884) (lf 10000343173)) (node (lf 103915460059301) (lf 7527136365566029725736) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301381) (lf 122606285078542) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930637) (lf 1098971775351734284) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3288440841) (lf 94568939765804) (lf 1071960076548161574) (lf 3288440841)) (node (lf 837769598262853778) (lf 8855364991469339918380) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1080987069898653896) (lf 140752455073840) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856689) (lf 846766899428884494) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14832378005) (lf 112163273277516) (lf 7674701315354766327856) (lf 14832378005)) (node (lf 12953559213) (lf 8265042167208377647162) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 6493992579054663139336) (lf 2056395) (lf 2056395)) (node (lf 14093884494345342271550) (lf 7231916391796985692180) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 26940786663461) (lf 837756400431480862) (lf 1099008059235991608) (lf 26940786663461)) (node (lf 117111747289221) (lf 8855446071655795523656) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 792711602964119564) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 1044928582776586282) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134610055) (lf 3506559) (lf 9002812838871671652388) (lf 10134610055)) (node (lf 16040468651) (lf 8265069178910537269288) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644899552838074382) (lf 122609506451536) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080994218401956012) (lf 1044932977064558604) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7748434236364146507923) (lf 100066497888310) (lf 8707664936990316838954) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7822257256844736544822) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 134154579509304) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846332147) (lf 936826793187803150) (lf 16846332147) (lf 16846332147))) (node (node (lf 105014166282383) (lf 123156242071648) (lf 9003074054247129382960) (lf 105014166282383)) (node (lf 12953575607) (lf 954865383906115642) (lf 12953575607) (lf 12953575607)) (node (lf 1810637) (lf 6494019600652427411464) (lf 1810637) (lf 1810637)) (node (lf 3211529) (lf 103364025581588) (lf 3211529) (lf 3211529))) (node (node (lf 31339370061833) (lf 900806795349000222) (lf 1062963873886077008) (lf 31339370061833)) (node (lf 1646665) (lf 1008918475173527628) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1044916484389896204) (lf 15638257863) (lf 15638257863)) (node (lf 3490125) (lf 103366039699506) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1006739467) (lf 1008895937332641822) (lf 1098981674178215972) (lf 1006739467)) (node (lf 855780697633505422) (lf 8855256905078282829868) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 5436465229) (lf 1004417077119418404) (lf 5436465229) (lf 5436465229)) (node (lf 16175194343) (lf 127555966140428) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302679) (lf 107214866989114) (lf 8707718980185845383210) (lf 1302679)) (node (lf 9076653868811560468630) (lf 900819989354315830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 765686706262343688) (lf 2023635) (lf 2023635)) (node (lf 2023655) (lf 792721505279934484) (lf 2023655) (lf 2023655))) (node (node (lf 319523) (lf 7600815249972386922526) (lf 140750106279986) (lf 319523)) (node (lf 106115691421857) (lf 7822338327135587500096) (lf 106115691421857) (lf 106115691421857)) (node (lf 1013431976714698912) (lf 7674647250169005228040) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408159) (lf 8707800032884510294036) (lf 3408159) (lf 3408159))) (node (node (lf 8560081976655523119240) (lf 1008893186406088734) (lf 1153052359242137662) (lf 8560081976655523119240)) (node (lf 114912455598217) (lf 1080980467258097748) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145191) (lf 130852622024716) (lf 16175145191) (lf 16175145191)) (node (lf 3391835) (lf 114361827065936) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 1071961175657136190) (lf 77978150488493595035746308)) (node (lf 10994520700901422022666) (lf 6862963506918730334248) (lf 1153049061915164752) (lf 10994520700901422022666)) (node (lf 1044945627757707400) (lf 131949852065904) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388489) (lf 792723697592205324) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476787339) (lf 107212987924510) (lf 8707800041680603316260) (lf 11476787339)) (node (lf 1071961176328683662) (lf 7822257251347178405932) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 6510223439) (lf 1099000915631702052) (lf 6510223439) (lf 6510223439)) (node (lf 1974385) (lf 936853181466918924) (lf 1974385) (lf 1974385))) (node (node (lf 10671546503) (lf 927847087293972544) (lf 1153051258388316202) (lf 10671546503)) (node (lf 1531963) (lf 918834387863830582) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 855758700151930888) (lf 2023623) (lf 2023623)) (node (lf 16577896681) (lf 1062937482922655764) (lf 16577896681) (lf 16577896681))) (node (node (lf 1400995) (lf 6715389548831227346974) (lf 8707908135768241799218) (lf 1400995)) (node (lf 141300197728433) (lf 7822347334334842257472) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892581) (lf 855758700152291336) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 8781713109969049321492) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3309933) (lf 8560036937906308562980) (lf 1089541)) (node (lf 59926672416811) (lf 8264961092519480180776) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162629) (lf 122606955347980) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1062940778772611084) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480967) (lf 900827139401121836) (lf 1153018272770555942) (lf 10671480967)) (node (lf 16174686377) (lf 8855337969871575646252) (lf 16174686377) (lf 16174686377)) (node (lf 132505178595529) (lf 1098994318964588586) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363565) (lf 747685508603494414) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1269899) (lf 1008916280780783688) (lf 1062946276330897456) (lf 1269899)) (node (lf 102816351084699) (lf 100064014860342) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827037) (lf 7010429355525432049672) (lf 1827037) (lf 1827037)) (node (lf 138004951548090) (lf 765693304271880212) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 88859811120682653817520134) (lf 7822239229252087496734) (lf 1098982770468175928) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 8265060189303468556360) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1153025967338799112) (lf 1876069) (lf 1876069)) (node (lf 3326257) (lf 140748495519780) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 7010555471708161441828) (lf 13221798021)) (node (lf 130304812916909) (lf 864783495753891880) (lf 130304812916909) (lf 130304812916909)) (node (lf 990906280989769924) (lf 1044957719029415956) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 110016382146554406048989228) (lf 855780690384781324) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1225023082331226124) (lf 878307492667850806) (lf 792726996664057898) (lf 1225023082331226124)) (node (lf 3825623077) (lf 954857687324721196) (lf 3825623077) (lf 3825623077)) (node (lf 1728659) (lf 1098994319501459506) (lf 1728659) (lf 1728659)) (node (lf 141303419314353) (lf 7010510423617259749390) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 990895282853200020) (lf 1008919579315667022) (lf 8560172052492199690288) (lf 990895282853200020)) (node (lf 69823350956091) (lf 8265060181606887161914) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 7674584199774221926408) (lf 6510321749) (lf 6510321749)) (node (lf 141303352131776) (lf 9002803822876323872788) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 26940786663433) (lf 7822284265248361283614) (lf 1044939579771912254) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 109959619510344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 1062927584632881164) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 96767761121328) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7305658333200028598407) (lf 878296495940796446) (lf 1044925280483213348) (lf 7305658333200028598407)) (node (lf 16040583345) (lf 1008898683830009896) (lf 16040583345) (lf 16040583345)) (node (lf 131405666967695) (lf 1004396186398179364) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574823) (lf 104457765847052) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14295408787) (lf 878307492936286266) (lf 1062942977796014122) (lf 14295408787)) (node (lf 34638441930775) (lf 7379562420672666271798) (lf 34638441930775) (lf 34638441930775)) (node (lf 974937) (lf 17181597884) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 1062952875682791438) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 131954482577520) (lf 855781789896474674) (lf 8191210140077751713934)) (node (lf 12819325087) (lf 1080966173472718906) (lf 12819325087) (lf 12819325087)) (node (lf 1843423) (lf 6567833598545164107784) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 140747420925972) (lf 3293453) (lf 3293453))) (node (node (lf 92919941079177) (lf 918821193858514974) (lf 1071984267280367720) (lf 92919941079177)) (node (lf 57729796874249) (lf 954876379156611150) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 91270202834956) (lf 16577781927) (lf 16577781927)) (node (lf 3490127) (lf 140749435043890) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 140751448309840) (lf 1335429)) (node (lf 10994736881380117200906) (lf 7600833269868454576168) (lf 1153055658985029712) (lf 10994736881380117200906)) (node (lf 5302231115) (lf 950352988990685192) (lf 5302231115) (lf 5302231115)) (node (lf 16175145161) (lf 855774093314916364) (lf 16175145161) (lf 16175145161))) (node (node (lf 909820593553129611) (lf 878296496611885096) (lf 8781713118765142343716) (lf 909820593553129611)) (node (lf 4362477613) (lf 837764097147093036) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 950356289538883622) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913489) (lf 140750642249740) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659209) (lf 1008911880586788928) (lf 7231925414389403238448) (lf 10134659209)) (node (lf 11585104751532957909018) (lf 8855364996966898057270) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510288981) (lf 140746615259144) (lf 6510288981) (lf 6510288981)) (node (lf 17181884660) (lf 6493992585651732906004) (lf 17181884660) (lf 17181884660))) (node (node (lf 95119098552453) (lf 7527046288075924013086) (lf 1153051258925187122) (lf 95119098552453)) (node (lf 1153027620231151792) (lf 927847084810944576) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876131) (lf 1071931485487300616) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 747687708834709540) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3244399) (lf 6567806592340562624548) (lf 4630585349)) (node (lf 26941055082509) (lf 7084387486198430908456) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 14965735436) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 103365501861900) (lf 16846282987) (lf 16846282987))) (node (node (lf 927828394254614662) (lf 927848737165393964) (lf 1062940778772758566) (lf 927828394254614662)) (node (lf 132504104607917) (lf 7822338316140471222316) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353741) (lf 122607358115888) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 103364831592462) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12550660251) (lf 109962102554696) (lf 882808892869345328) (lf 12550660251)) (node (lf 9224227824150620029082) (lf 7822284280641524072506) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810587) (lf 792721504474628104) (lf 1810587) (lf 1810587)) (node (lf 1711436586065690716) (lf 8560054943508725055508) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 15503532199) (lf 819742002056183838) (lf 1062963868517138488) (lf 15503532199)) (node (lf 117111747322053) (lf 8855365006862502707272) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 8781587002582412951560) (lf 7047258149) (lf 7047258149)) (node (lf 3506487) (lf 1062940782262845478) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 9002803831672416895012) (lf 2617319431)) (node (lf 1062946280693907620) (lf 8265042157312772997160) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062970472298815684) (lf 116009886548010) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132507057823949) (lf 1071953475719790604) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1543675923) (lf 927848737836482614) (lf 7674638261661448142890) (lf 1543675923)) (node (lf 7852154917) (lf 1008900882987483180) (lf 7852154917) (lf 7852154917)) (node (lf 102762089264516544363790356) (lf 14966816824) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107210014896) (lf 792711603501269006) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1302559) (lf 1080980469741125716) (lf 8781587024572645507120) (lf 1302559)) (node (lf 34638576148511) (lf 7822347331036307374138) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369941) (lf 6494001586253917896712) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 7010564470111323176980) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241161) (lf 864777998329970718) (lf 936856487249707076) (lf 57727112241161)) (node (lf 13893181639) (lf 927853681880711244) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 765693303332175884) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 936845490254381104) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11342520455) (lf 878304192522305566) (lf 140748494667812) (lf 11342520455)) (node (lf 16040419495) (lf 6863008545114027376684) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297806) (lf 1004400584444756004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503521126143666995278) (lf 129749620293644) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14295408773) (lf 954870335869190202) (lf 882808892466692138) (lf 14295408773)) (node (lf 105015642841255) (lf 8265006136212335362102) (lf 105015642841255) (lf 105015642841255)) (node (lf 679959) (lf 140752455188542) (lf 679959) (lf 679959)) (node (lf 16443547861) (lf 1153025967741452302) (lf 16443547861) (lf 16443547861))) (node (node (lf 12953329823) (lf 13087260796) (lf 140749434191922) (lf 12953329823)) (node (lf 35738356228145) (lf 7600959383852160712768) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 7231916385199915925512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293455) (lf 1044938477575929876) (lf 3293455) (lf 3293455))) (node (node (lf 128104447402121) (lf 927828393113272350) (lf 1099008064067895404) (lf 128104447402121)) (node (lf 99135754527527676485861384) (lf 1080977168588996686) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 10737877004) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424597) (lf 127554087092280) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1099008062188847212) (lf 1335431)) (node (lf 129205167038635) (lf 774711503206318120) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772262603) (lf 116011094310920) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 1062939679260966924) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887797121270128132100) (lf 837761900606865448) (lf 6494019617145101828134) (lf 9887797121270128132100)) (node (lf 62126769446953) (lf 7822284272944942678060) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192777) (lf 1004399485335765034) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 1099008059235991564) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10738647188) (lf 105564056027200) (lf 8781451916583824146480) (lf 10738647188)) (node (lf 105016045559979) (lf 8855392018564662329398) (lf 105016045559979) (lf 105016045559979)) (node (lf 1007709) (lf 846754804398145544) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 7010501419716539875348) (lf 2056315) (lf 2056315))) (node (node (lf 1026915284316102818) (lf 8855211861385427648542) (lf 114361826410552) (lf 1026915284316102818)) (node (lf 1153027620096835744) (lf 954868682575216704) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1892515) (lf 936852085713534984) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 90170691354660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 7674611236765148987428) (lf 2483200005)) (node (lf 97318390292645) (lf 837761897989619752) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 17181597708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 1044928579017981964) (lf 15772246187) (lf 15772246187))) (node (node (lf 3288457225) (lf 1080971124496269356) (lf 882808892198256678) (lf 3288457225)) (node (lf 102816619585683) (lf 918828890439909420) (lf 102816619585683) (lf 102816619585683)) (node (lf 1080978823360118984) (lf 1044957720908464176) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507191877809) (lf 140748226936846) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12684894363) (lf 1008918479804039244) (lf 1071960077219250224) (lf 12684894363)) (node (lf 106115557187757) (lf 864793391492759610) (lf 106115557187757) (lf 106115557187757)) (node (lf 1728715) (lf 936836692550746120) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902529118) (lf 6567833605142233874452) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005875298439) (lf 7822257243650597011486) (lf 1071984262045827128) (lf 127005875298439)) (node (lf 117111478853765) (lf 8855392028460266979400) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 87970459795468) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 93469226237994) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 7010564478907416199204) (lf 10134560903)) (node (lf 11879669927) (lf 7822338313941447966760) (lf 11879669927) (lf 11879669927)) (node (lf 100948774286038799349235726) (lf 14966587448) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152652) (lf 103366038798348) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12013707411) (lf 1008913531129298998) (lf 1153018273038991402) (lf 12013707411)) (node (lf 7852204053) (lf 7084387493895012302902) (lf 7852204053) (lf 7852204053)) (node (lf 134704470204565) (lf 129756532932664) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 1153018271159943182) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777367054) (lf 116561319805012) (lf 8781695110963702595632) (lf 10551960982613777367054)) (node (lf 106115691405495) (lf 927843786276061242) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843421) (lf 8560036922513145774088) (lf 1843421) (lf 1843421)) (node (lf 3350935) (lf 8707664924895688933396) (lf 3350935) (lf 3350935))) (node (node (lf 31338833158153) (lf 8265042151815214858270) (lf 1098986073835339844) (lf 31338833158153)) (node (lf 13893165191) (lf 954875279644983372) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 103364025286668) (lf 7449927719) (lf 7449927719)) (node (lf 3375437) (lf 1098975076840013872) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13490266249) (lf 918841536971112478) (lf 1044938478649671716) (lf 13490266249)) (node (lf 12819161231) (lf 7600878308063751618604) (lf 12819161231) (lf 12819161231)) (node (lf 44535523156041) (lf 122608164306980) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090831) (lf 104466221613068) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080563207) (lf 102265521143866) (lf 1071960076816597034) (lf 2080563207)) (node (lf 1107989974220161174) (lf 7822320307239519846454) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 974871) (lf 639585914816921608) (lf 974871) (lf 974871)) (node (lf 8523800679) (lf 1153052356020912142) (lf 8523800679) (lf 8523800679))) (node (node (lf 15101075617) (lf 7084306415907579953182) (lf 1044938479589195826) (lf 15101075617)) (node (lf 1441187619047669808) (lf 900825486912454720) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 1153018270757289992) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522833) (lf 8707718968091217477652) (lf 3522833) (lf 3522833))) (node (node (lf 128104984289417) (lf 954849990877544478) (lf 8781587032269226901566) (lf 128104984289417)) (node (lf 114912455614601) (lf 1008922873085821012) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282128667113555558440) (lf 114359947362316) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424599) (lf 17181179960) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597579) (lf 3342697) (lf 6494001601647080685604) (lf 1597579)) (node (lf 8633913990596238000266) (lf 7379517376979811090472) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772246155) (lf 122605478772748) (lf 15772246155) (lf 15772246155)) (node (lf 7315742763) (lf 765703198936973324) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961593097067773902854) (lf 107213659029544) (lf 846773498109362214) (lf 9961593097067773902854)) (node (lf 11879686313) (lf 864785694911365164) (lf 11879686313) (lf 11879686313)) (node (lf 114912858317001) (lf 122608164356138) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510795824) (lf 6051198666989325418510) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269787) (lf 105561572532288) (lf 855780690384846896) (lf 1269787)) (node (lf 103916399648923) (lf 1008906380411404342) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007691) (lf 1152999579059339272) (lf 1007691) (lf 1007691)) (node (lf 8523833451) (lf 9002749779680795328532) (lf 8523833451) (lf 8523833451))) (node (node (lf 1368103) (lf 7084369466302363254814) (lf 134153036005432) (lf 1368103)) (node (lf 1614019) (lf 1080969472007602240) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1098981672299167752) (lf 1990851) (lf 1990851)) (node (lf 3244331) (lf 1044925284241702948) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 1153014974101405732) (lf 11074084997)) (node (lf 130303739125925) (lf 7600923341861002149928) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 1004392886789505044) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930605) (lf 140748897206284) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435924489) (lf 107213927465004) (lf 140750106181670) (lf 5435924489)) (node (lf 1089973376620322978) (lf 927836089560449068) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 696403) (lf 116010422566962) (lf 696403) (lf 696403)) (node (lf 141303419347153) (lf 7674584203072756809742) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14832607393) (lf 112161125810252) (lf 8560145030894435418160) (lf 14832607393)) (node (lf 105565801365676) (lf 900822188377571386) (lf 105565801365676) (lf 105565801365676)) (node (lf 1663131) (lf 738665109437841416) (lf 1663131) (lf 1663131)) (node (lf 115457101795695841518534718) (lf 7674638249566820237332) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 31338833174565) (lf 837756400565698590) (lf 140753326932024) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 1008916276016054344) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 78069083783180) (lf 15638241477) (lf 15638241477)) (node (lf 3473729) (lf 1062942981286101034) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 1153019372147982372) (lf 11208351879)) (node (lf 12819243175) (lf 927833890671411240) (lf 12819243175) (lf 12819243175)) (node (lf 114912858300615) (lf 127558315409512) (lf 114912858300615) (lf 114912858300615)) (node (lf 1067481769849749676) (lf 1062947375842476044) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 107214598537270) (lf 9002812842170206535722) (lf 1220629)) (node (lf 34638441930803) (lf 8264979114614571089974) (lf 34638441930803) (lf 34638441930803)) (node (lf 1098995421161226388) (lf 17181696056) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662515) (lf 1062927584633225230) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191075032088930599054) (lf 123158389555296) (lf 1153051258790969392) (lf 8191075032088930599054)) (node (lf 106115691372703) (lf 954865384040333370) (lf 106115691372703) (lf 106115691372703)) (node (lf 794719) (lf 6567806576947399835656) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 855765297222058004) (lf 3293449) (lf 3293449))) (node (node (lf 57728186064937) (lf 7822338308443889827870) (lf 1071971073140834384) (lf 57728186064937)) (node (lf 57729259987013) (lf 1080976069211586636) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 1062930883167813644) (lf 15638257831) (lf 15638257831)) (node (lf 3539277) (lf 855781796473192498) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2885787659) (lf 1008913529518686238) (lf 140750106165284) (lf 2885787659)) (node (lf 1071961176731369638) (lf 819749698503360556) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750412361) (lf 1044957720103157796) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194319) (lf 129754989428748) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237127) (lf 900825489529700416) (lf 8707746001783609655338) (lf 1237127)) (node (lf 4362543159) (lf 900819989488533558) (lf 4362543159) (lf 4362543159)) (node (lf 1728663) (lf 792708304429219848) (lf 1728663) (lf 1728663)) (node (lf 2023607) (lf 801728704534691860) (lf 2023607) (lf 2023607))) (node (node (lf 352291) (lf 7822176178857304195102) (lf 1153025970157371442) (lf 352291)) (node (lf 141300197744829) (lf 8265060184905422045248) (lf 141300197744829) (lf 141300197744829)) (node (lf 1153045214564941984) (lf 8560090965708674318344) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440927) (lf 9002947938064399990804) (lf 3440927) (lf 3440927))) (node (node (lf 1044928033423917192) (lf 1080950780309930014) (lf 1153035866970128452) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 116556689277012) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 134151156957196) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490139) (lf 129754989854828) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p37969 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187c1848da3031e18646b892b7034207a46d585a90d2e068e32388210e961e6c10541a19aca187c0dd8d5504161e743a78793034606842eb80511b5e09ec68d47578eae20a23c8c8410f211d9e0bf8d65255e06046be817f254e35922c0d2af0325083630c8d710306160410682212572065a2e8c2331a1508362c08183041a171c9548196841b16040ca8da9030636b43aa8193255e3594106819b004e342c03f842f24fd08362c085d11b62064c9578d650eaa36b42d881951b5218646b885c11b561a5c685807f085e499c10641958306011c2e6819a832736b430c8d71030649cc0cb81951b5217046d58d0b08921a5c2178ab324c6064c13c86d08eab36b430c8d710c36187c6d78d6504ea498a2e8cdad0c32060c2e581970336009c0238d0b1b521d9c3aa861f0ba11d9e9468dac8eab36b42d9842f0c8e209c3aa8767012e01fc2e8d2af1ac9160630c8d71037617446be8d8905920b2c9368c1d1b2e34a46d88d650442063c12488a91a1636b43cd879d0c3e1d2c3a787a510421e4c95b92bb053a191c17f85810b52068c6d581e91aa94aee30c928da51a35c2955c423012d1e5695587908ea31d443ca52b99a16171c1198dac983b060c16482cb1a5230746d852b7884610bc9238da8a4db060c16482cb1b2e34a46d8823d183b010c2e5819c8ba318646b881830ba234a402180d7183a06742c585c10b8e0b0c6d58dad0d2e4adc95c822724d94ae60dd829d0f4a1d2c3cd92b924db49b46b252b98c3e082295bc5d11a52060c0218c1d033a162c06b82c30c3235c46cb83151b460dbc6c452b58cae4ace314862b0a85307660e833b1b2d4a3634b928d1b5522a630c88a91ae130769578d65044217446948d970492342c6d6807f0c3e0834025c79b0f3a1d2c3a787a50f26362406b818305861b8c2cf82bd008606ec30c8d710096306e0f482ef1b56368c34b836f0539012e16e8c1b183a35540d0804b00a2009468d8089010a4ac60a08542836f169401281b70b4a0094381810b05f517462e88d65254e4abe11e8d96a54f060c95385890b16365c18e82c30036087a953c183033a002c006926d0586166410f45d18ba20b7495392ad1b620b5c6c452ad8306172c36f819d001a0b02955c74b102e17ca954c2491b2d17462e892a79b1208840dd86191ae20b5c6cb8db10492342c6d6807f0c3e08343cd874b102e208494781e91b5616a434b8647084610bc6d4929907ba17e2947c201251b1c2c6d945d19b120b5c2e88db09153342c36cc07f044a081a2e8c1bb0c3235c40c185cb0dbe06740068011004e011c1608d0b1b5201fc11282070f361e743a5874f0f2617440d58d548ba3068c2e885d724d216946d7842f0c4e36b230cc183251a36249478d29059222a416b86d91afa35946d881bb03ca07cc36f817f0b9635546d5819d0baa003493c82c11a160c1c16e81a30c324a963c992a390861e7236cd28d24e636a40c181970db2065230cc07f041e1864311861f1b5e36b43558658a5431b0432c529f82520cba94ec18303394a6e9488762a5330e7c02385cd07854a5e1cf80470b9a0f1294ac17d03454a4e0c185c1032d4a46420879aa51f010c9468d89030606742c585c10b9636c41658d7d242e113e37f87108893113c2958448a51b090c6cb528b873e0f1c012855d251310642255287a482052a942c097104e4a0e4008766a503156c26e527f841a49f63cd874b24d149ee3b287cb907a1f2a93cc6df05851b660218d291a16009c006839b0306162c2d385c10b8e172c6d58dad1b6210bc26583ad0f8e1f2c3a587510f2220443b286d91aca49de03f822d012d1b6612e825b04ae36bc68d8d550c36174c028817d0b0a06a436c82dd058235f293ac183032949ce0c180470b9a0662938c8250f1720f43c5526f8c6e023410f526b81ae1b7c18e82c2915322a4694926b1b1149b618e8d96a4d70b2416b8d971afa36c418e88ab8b961b7c161800d033922a6021819d0b16172c6c48db10596365c6be831d01ae0b0a0c9cd550bda0a240e48a0d0baa22a4455800d004e064c685926324d6359413a8daf0d222acc368862d0cbd49ae03f92690e961e443cd81a3040e0b7415a8307057a35f2934c763012d20563a888150b09499e323879b10822082932c2bd057e00342c5819ca4c7342c0598d1a8cc3154c2be465d8cba1624330526182fe01440d2525f90aa1dea3bfc4f90efe20fc3fb525d8312049409482c2a4b7013c2ea81a4a4b313042865257839206f46a452558ace1d042bf52538246057a928c569247540760be817b02fe4072927c3f30a1949363188684a4970ccc924c7250e461692923c39f09ae17241e35245830617340ce46318c6218bc2a152438836150c3178472a48304940938024a47f20142fdc8490fd917e62fd85810bf11f9e42488048eb31d643f344f189ee13c439c523d8ad20f3c20a849f08d948ee1e78470a473105422252379a9e35a40e68d72a46b1ce4919c783101a2172196c3230116087a195c32d0a820caa918c5d30c4619ba917c12f02c148b617f8343056a0baa915c507245301dc203522782d2487a912c3492439488e347868b23c948862af850f0a8e15ca90fc12302c1487607c8152a43716742c492198086067290bc0d7058135160bd818c9a133514019802d1a11351670880291a89) (ReplayFast.packedGroup 6 0x13042b7888d111e05cc96080ed024e049408b84db023a03fc0208024941b2834504931512e24b7450886e7142e4c145098175254d4ca614d8a14a64f4884992c3732647202c990c80d0f8128360b98a0ca5df183c3894a0da5da283450952ed8ace4bb2506d2dd14224bbc09484bf0ade1b9c28793210e86488450a8a17100a1c6442487ed108e134439480df0c7a051c2ae8a0ca64315bc1ac8390a63f1c649109313263b200c98dc85510a54c560b49314a633158c37c834b0e714c5650b92dd14224bbc37393150ad64ada98bc80324414c561b2835b140a4bfc50452dd8ab604a496e856f02914b760b992dca627158c37c83550e714c4610d85a4a5bb285c96e8a130a961bbc37684c10ac615bc373888d111e282495c92ff260a211c502897110921bfc2b583650212201428685730a26282c1e892490b4a150c31b8330a61f0d94084922ea5db05dc97652dd8ade05d4960c0ed028d15be2b792c102ea284a965c5190e594b062b78a1702d205cc965456f942e1b9c2b7856b0a0a159c2818971142628642a58719260a1cb4504884510aa1ec419c8a0702420d4c980830f140a0acc1ae82f68adf285c96e89710aca15bc50492c1140a0bfc1a48a190e321be4986c7392617214c42a93098f760dca960d2c1142215bc19f92dd12e2156c50b86e7143228249828a1324aa2854504834d05620d8c983c29b1f954c161a685652607152c95c92df108e139c42488050ae515be96e89710aca285c373833925da281c509871b0242152c50c83530e5a211c422884910aa1df440288570ff61cec39c866309ee139c27681590ade149404c845308ea10342378a0ea603048438d856501f20ad41a7830f0f6621243be8152a5bb03f496e52ff8df20d2c96f52dd8dce487c96e8a1325da4bf61b3833ea5bb0d0450b855f0a964bf4504833906be281c5028a190e361be496e52fd8682285c1b6833f06ca286450292fb8df24b7a960d2ef25814be607580e500494a9e97785670aae15f42bf8a1714324a9c1a0834b069a28144b88109243d4a9e50c92b9109e20343f988471092215c2b184bf25be4a9c2738a0f099a12942508a0b074e2832977c54f142d4b4e2b385570afd4b0650b92d31092211c37392c0a5a74bbc9698a09097e1b9c40292211426159c2ab8a17067e286409492b9109e20343f992f709a2139c96f8341069a4adc4b852f781be0512977d2ef02d225c297ac3cf08114bce3f3872ca5e3212442352efa5a6053c0ba8a132596285a975c565068a04840a952d382e64bac50b856b0ace25c49698a12a5d7285c19c8a070dce4bb450992eb25a625c2975d2ed1426143c38d854f097e03f408b80df25d54bb62ab87450afd4bae26892e98fe62034427872ca5cf1cb4972c7e724411fbe41f87eea5c712fc28784d125c348fc91052df8ac61c6496ed2b90e724b6e423884910ad4b660a984f70e714b5e0b792d581fa045a3f3c7e7108d4b4e37381730672281c50c871b0a1e12fc2a5856506a61cb4423884f1092203442b87f30e72134437c80df140a4b3e0808116a597152c4b886e725964b3c424884725814b4604e80c8a59f28242b2877d100a15cc2748153069a2862966c3f50a194b2e2a585650a461cb44238849100a48842b985751422144c26080ed14164aa42498a0ca58f0d2496392c985fe0dca963c5650f761ef442a88490ef6211c91285230e594b16373872ca58720343c152c1a572286295fc373257b1dec95dc8550f754ae638c872ca56f03f491746618ace19820c6c03b03194abe2ad84daa55315641d784daa54f1d0450a8a17143219a438c873a8bcf17a42f3850c80cb06142f48064a51f16ec32d528d8b86197a045c08b0a85351e6c48d299b2e34dc0258d4705a634a293fc5990cb149f62858118a4db0e1c19f4d29827634a20d0c1890341499e3119262a4cb017428652638102082a923c6150e2148662ad81489b634a443c34daf83121b7c1604dab83121b8c16047cd90021f326d4c1890b160b026bec5d50bed35961e980249aab01fc04b4d1b8736132c1d54d0b8b7a185a60ec6a50c2d019603281b8907b0114923481b907a206a60dc6270cb104ce0998131004922ae353865891531e7c3a892608e931d24003474d8e9a001a414c5c70cb120462e9879d8d2217ca3cdc39b0b6e132c1d64767830648623aac4430876150a0cdc183033518662c28821108220420cdc5c1033517462e385818306066a1e3c0610a1908361cf83c683470194286419d8c3e05fc0ce41978b96064e0c181968097012c0c181a30336342c0138193044206546d487671b2e08f41248d651b5a1d5403f842f24fa082a0d1cd0b0326088402585c70b02359430c8d710b8236ac6d686970eaa169c0ca8da90ece067603f842f0345064e02586191ae2060c0cb85c71b5a17440c9404b8ece083418381830096362460e8d7d0e9e36c416b819c8e9f060c455419d9a52010c06b819d0b160b0a3a5c18324c9012e6c4804b255236b20d0c0d724f1012e0d08d7d255e35941108767041a0c1c30f8d971a1601fc3a58db105ae34a4025820a8e974abc6b28221034235f4685807f0c3e06ec3b3820d060e18646b881830dbe0afc105879b0e961e9460d928e834336241658db1059234a43b38221255e083415a8d651b2e342c03f82491b5a)) (q (ReplayFast.packedGroup 6 0x5fc93352538ad6494a93cc18924f10efe1cf83be878b0e7c1e246e5898a1b92196c1870659037626380dc8333060c0cc41b9830a06e22bfc5670afd15f62b3857c8af7159c2bd44e18982138226dc4c109b5137e26084de88430e8c21043c1873e0f021e1c39f078511b62b4846c87b70e841ed421f830e087a237c56908dd11ae2b4846a88e315a423844738ad211ca161c18905850b160c482c48583062416042bd83120af215fc189057d485e0c49216a737040408d41658ad6059290fc56b243d057e2b5815e82c315ac0b041638ad6058a1afc16b06bd49be0c3926ea733009497c80fb02294e5e0208446a72b183c38841678ad6059a9c9c3d10a194e462ae8144a71f124431e920aa71b05442908456a717103c2185389882a112a9c3c569079e14329c2c7190e8e1cb430786e70e214e0e08b811d0a1601a438885ed07dd4e0616b82d920c14dfe03483eea6fb0fe428653558ace1554255857c8fa74d543e9537b909e1f7640687dca6f31fcc427532d8ace4cb29bbc5c10c2d4dd608081188ae7157c2b953738a12102295dd2bb06ed4dc63dd8374a6df20fc3e9523b8cfe48ea429c8550ac6214c39c477b8dfe3f3c628877b02354db6390856306a21be439c52c1a5824dae27484e724694da637f8712a47715ac056923a899f12fc267536780d6032a919c56524654d9629b850ca6c720cc350536187960fb29aac83f10694d3e38985dd0a191d4e14c80c8800f001c4008752a43b15941aa921ca69b078c6a647f3901a1fca3bbc7c50eed1f8642a87e0a56f159c0b892b689b3130426c52a989824aa29a3c80f0f860de241bc839106d4286285870e9adb35b485081c1208d48de85281e3246d4cfe2539250a57f159495f52bd86e64af4975532ba5e21ef2994c353246b158c91a530d8ac64c32990c4150a851dee1fb850c85eb157c2a587190ef50bce179850b05e948d691a8152a63b03b496753118a5a14bc197530f8ad64c3a940c63d200948ce0a992bd06ed286695d8374942f49040a247ab82420bac18787ab0f6721243d94a15897e0e9c26647f590aa1fd427c4a1389824a02508c52326251f0e3e287c29413216c3f2c8390fc928162b2835524651dee39c931d0ae515be3bd8a1302ea1dec50992ed141215bc5088a050dfe1c449a68741142a155c2b3857d05620a6c62886ff0202046c967850d080203ac02d8078911f159c0b6888e942328643bd8a1325da28249a68a170e324c6442988550f760d2c3a093288fdb0a6c1ba477b8ef605cc3f64a07a492281a507c55d029125c61ab833907191fb650c856f142e152c99f880310aa214c38c8a0f12e24c4c502880510921fb450892ce941f15bc9a6877b142e4cfc401885510a6286438c8743142a05ac5078a0506bf048c1af4a1181da4c849954a0b898a150a503c363065e0cc415c9310911b177c30b477b941228642b78a11140a1bfc388888d12e20d342f6856d269a158c50b87470e32152c362860f0d8e4cfc5058803100e144c24c8855107e4b043bd88530fa6048439c84f1140e13cc0ab83ed016e0d8c89e488d82d22232508d34f141122364468971141228641a69347140a4b3c06f80ed1422151c9b092e2911f04241b4921e911b15ac446888f01fa045c08d925301ca03ac02a80a100494d369a681730ade4d549ae8a04a6c31bac50b5355a6c225c49a692ed14264d5450c5361a69a048c1af8a050ade223407e870f022e0d6c37d80ed140e485c50882b5142e1bac8c8534da69a284c9afc5670aae05d42bf534d9412285c9a68a050ade4d7637f870ea6b71c64989532d8aaa12bc2bd4a0f8ad6158c37c87390e6e0d041a88669140e283c09780ad02c50d6e2b5835aa4671c64919921ca45f144c24c857086b70d6c917480b8f761f0442a880d0ef6202c99681528f0b1f143c2535986c60bda9abcfe920020b547cc535586aa4d1a3d6c83f0f594d2e37e86fb0b494d1e50c856f268e4d2c98953538aae4d02506c3730e4204843dd885514194cee390933b246748cc989535181e2028405380e900494d3e50b934d943215bc38c931926974c7499f52bfa57e054a423c849108e1cba9a4c7bb0f822154406877b1016054c28c8572a68f28642b1856f0a464874953933ea6170d2c9859318a5774aec42953458932403a913c56b01fa0d9c91353438ad64ade1b392b6a6431bac50852a7a54e1dea3c1c78326420dd226ec4c10ab213729a0c4c109b913661d784d8a67f488450893318982156c998533d882a111a99dc0f925d54ce62a5855f0f76200c42283750aea1a6439753378b76196299ac4c109b14cce406880aa66303b426e532f81ae0af2994d32906e930762ec85bb18394cb62748572a657037c0768a11097e143c26853158252052a981c7170e5915be2b78a18a5cb1c6c39652d9856a45c22b7c56f142d4b062b192d8a54f21544014a0d8ac64b021afc56b06be04240b0456f941a281c2b78a110a9e1b9c39092a70e594b662b9880310aa4b063bd885325b14a9e3738a0d140e15bc50892a714124bb49728a12a54f153c2b1834725724b7c42384f709ce21243be8805254e15cc9758a1302da25c2953c54f2572211c4248805254e4884509456f941a281c2b786e70ab64b04504834725ba284c0ba9255142a0ac414d8fc8a5bb158c98152c18ab6) (q (ReplayFast.packedGroup 6 0x51563a19454a8af203c3bb80c8a8ab0ce4a0054538e864bbaa26c35505e950061548359071d4fc62a38570a54f4a9c91053ab8dd64b923d7c7af0f5a4b0c42c8a10a4d304841a9872125812a7e0d581fa953b15740a54a9b8e9249a254cc6150e252a5e10d8330818b02740624a95813a0542549c4170aba111a548c35d071d2a0e3e7878e931717141e144a9895203b49f8412d825a028c0af47d78cd21c6498d94090e7602641a0816489630f6c28644af81f24eaa254c4a9131603f454e8a97095e2a4c2a6944d1532155c09192530afa026423a814501be1bac25884d3074e2a449fe84a515362a5454f863d28a512c62548a83131512a654e84af15262a5c9f880df0a9a513454c85570afa1bac23a84b1152a12942548a911536144431e84d127821fbc28f884b0e5112c6a268a990aae15f423a86eb0a9a500426984d1074e139454887d7096210bc54d8a9f013a514e38c940928a321143945401881e513454c85570afa11d43f587e1280218f454d84b11522502e04e93d4a8031fbc4258732a7e3513454c855728014efe26693bf086d1f5e2078475153212c454d809d0c7a115c3eb843494e31c6c3dc44afa89a2a649aa8a91152e144454e854f14e2037c257898b0dd61344541c7eb26362a0a97ec12d0142057a257ca71152e2a7454c944d0aaa15f42508a95013a153c9aa8a91095e2a6c288847527e2502c3f54a71952e2a74a268a9926aa2a442aa857d09422a541e585610a2212fc538898b273a048c97e814694e351349678a71153e513e07c935b0df21f5442c544d82ea2a62a25d41302a151261a0938c8f6f0c3c3db8850a88f10642265445a66615caa21c0ff00f1509e3bb8850a84b02747584a99953a509c54f87191532152ca128a910a2615cc40292f1258b03b42ad92c526815096a1380ed25522a4c54c84930a9615d440292f10ab650949a05441879e11aaa1fc06f01fe0452a1ec51f086950ee03780ff023150e6a1994378a16045aa1ac09d02a950ce3088712a77b151c287848b074e4ef2a18c6110e294f0e9e184d0a85f0f142e2844aa85b059ca15c0a1014e0092a14c099278b128c20a93c4a473128c91c5427a84e2a72a12c6e72849509e54c8a972442201497885470dd6509695c8a9e95072a0c9ce46e585721b92a11c5090231508637c93b4a83f182c2d2541d882a11caa0dc5cd04195066285811aa82f1f94404541581fa046aa09c4f508ad50461a7812127414e6607f9398a81f19a4a06c45b08b213d42908150a8172a7ca04d31b0fc21c64334873709e6116aa03c6270cb54fc606f93f0a80b1b8c90b54038aae4952a00c145029a04a419f40a98152494a9ffc55702914f6625393d8a7fb12c49d653fb82464fe6084836902c14fde0849252a7eb4dbc1f453f38dde0ed499a53f18dd613429d5c12127554fbe3f28780a7db010422453eb86d24e329f4c51f0e6d4f9e2918738a7cb0864198521da4be4c6c508ca1124394f8e2d293e1883619dc23553df825e059a9e4c35527924c4a9eec63b0d3d4f6e1d28448a7b30f3c23653d78832111a9eac3cb08ad4f4e2f9858510314f4602083c095070da41b38a9f14e24db454153cf8b861c429e6c5c30cb14f2e20b85429083042c42053c990ba4b0c0ab53c78e8215ea9e2c67f08dd48fe91f84cca78717ec4028572a7830e9c2678431277f1f6c3f853bd899e17ec4028570a777037c9dc47598eb220ea9dcc557142d4ede0818024a76b1c6439c53b38c7a1a7a9d8c5c907854ebe20a846aa75b155c2be53ab8e420d3c91a53a9881e115a9d3c52108ad4e962b8923f09a14e8e08180dca71b06ac17d5349835608023bcc7490ef149160239244a5cf103c22a52e3808a0f0a945c1ab05e549b621c8542a4c710c428f872ea4b70f3c2015257807a010426d5243821648be02d850c90ab0eec99a48498b86171438685070805210e2a9857a9083041401247d78fc21f5a41fc04525151dee080877a907315849c648318a964b9a2afc55f2691202e2af880a9057151c971419d845a0672411c5692485207e2af922e831b16e40c6481382fa498a406c24724d920060e392568f8b073c92d46d982fe1b620aac56502a915de2af8576834b05f40d241a982fa06a2105c17f0415081e0bf8206841305fc104420f82fe083a1d4c39b07510eae1cd83aa875b0e6c1d644578ac2115a268c4bf09a1133625f84cc89a712fc26945758abe15d239cc5630e7105662b2815882a315940a841578aca055a39dc5630e751cde2b187368e7f158c39f445d8ac2117222dc56108b511562b0845488b3158422c47b78f8a1eda292c80d0a491dd640687748b0b210c2c2474d90861d323e4c8430f911e2642187888ff3210c41147db90721f6a3b9c8390ee51f5641f87d48fef21243fb47d990921f623d4c8490f511ee642a87f88f6321543d844138f72104a3ffc7b910611ff63dc881e8f9f1ee43e7476f90021dba3afc8010ebd1d2642087488ff72104415458590261612292c7ff0a491fe63fd85248fef1ff429244f98ff213e23eac7f709f1104e3ea8412a6531c840909328834f05f40d353a181f2054e2b281528ae3157c2b8539f80360b0a26cc55909b14e76091816901fa058239ec5630e7948962b29224a477129c91d532f83124cba957c4c1255d1e6e01c879aa4cf) (ReplayFast.packedGroup 6 0x56662e09598ab3704ec08c559983ea565e01f8198ab0307bcac055958a06159c3a386c70e21564e0fb86c9056156362b386c10e8d55ae10a82132b1a55ac0dc45e584fa179434255218bca06e2608c40f0e325482605d593181631ac0eb8c10981707740e88c0aab2732bc63981d3182956462008078ab1f231c4908919121a244498f8872ab1b16540da8024ab17177c0dc558980b2015414055878ad6239c490835310e5560e04e8c3caadf15acab795832ac65616aaf89ceab0755bc2b5899f15ea324e1a98ad699231e7c2eb80510ea206a2631cc63195e31ac0df8c9098c7560c63181d11925560e0e281bd18e506762d9819cab03177cabfc059037155f630f820a981b30346488c11038231aa606cc0d037a071c6054c0d981a074c631557b8c36191a918c453246155e601e8078895f1be425755778d220a72aacd559196555d62898b70aae7152c934556f8ad655bcab8c34d06960d1c4ce556f8ad655bc5728345135d55be2b58343069226faab6c51329d555ae00c85a4a5831c6496055698426023aab3c353149155961a38984aac70d541a889b0aac3013caa5555f869e2cdaaaec2e52529556e02781a6aab30dbc66755578c46082aaaac5690ace124c23e848f1759554e34885d30be95546028954aaa9f0164012554d869a28e2aa5c5d70349552632685a4aa8f01442ea81a4aa8b15d42bb851509ca115a9f8c50f27e142060d285f51b631ff43cc4da580aa02ba66acdb1041531fe63f8cd5195e07546394cb785a641f263fcc7f196e07646354c7f83a2077c63f4d439a8607640eb8da49a8742040f18d42aa8700b46a252718b6a55049388646a9a3174c2d794d12a8300cc6a2553fa5320f0c0208202aa7b0ff494c553b80fe082aa9cc173028554de1e5847f08ad54d6a988f6120ca0b348b4553385a60b248205531aa623d4c1699058aa630b1c1648f1aaa5f54bc16982c920b554be83482cd22d554b63138656aa573c2c7d382d31fed54a67c0908b05a646ca33dc67b07aa11aa1ddc559082a128c32783bb0889549e3318472a7fb0ffc2df804107894efe0ba93fc818b11f406240d58a224efa042c0d5010a0092a92c51329cd548e2898576aa431214334951f0e6e139c2798571282e1152a8fc85b10ba1f94999845509ca15c2a8ec0ed2a37156c0a255199c8a411411a9134aa2f182c3885515808216fc1ff83c2a02740547ea86972025353e07684da9a93353c8339027039635226a7cd4f037e075c6ab4d4f9b1607048564d3d9a7a07540e481e11a7534f669e81db0386353a817d515227534f68178d3caa2b41fc1178e84aa27415486d82291cad5446a83907eaa1f41d41148e7aaa07543ca818e2f04563832a81c22d2a05543e73f9079045243d2494c22d23b9249e8e490ed045a39da01bc037007600cc6ed4923924e543c49484911245543e24b848b1271249e4ad89270902251a9d2c50f274954368e3830921e5542e3bb880eaa1305bc0b055079d0a08a487d5505a0ea39ec1179130aa0708d48195501844a3952a7fd11b225a0b2c16482c722c63d24a529050a9fb386c8488233209d53ee1678f8ca9f3414470e8233212545b61638fa6a0bb01cc0378024a05f073c80f4f9b9fd60b1c7cd4f5983e249d27a5cf4b1eb208ac1148e5e9eb3416c1168e089e97437481782351c553c467a58f5920ba0b5c7884f5985aa0b4c7ac4f4ba2da3d2c16c9052a9ef53dc70482231c8153de1148225208153d671590c5045e40baa79c5c7032553c628a8570a9df1b5423386cea9db010c02384daa9d7518c2b954e98ab652daa73c54b0ae153960948148a9c7147c22a54e18a5a14bc19854df89764aa425c54dd82460522a02c331280a0caaa6dc55b029b048c0a24143828614bc0a654d985263f4aa6bc729012a50f2a6ad153017a3a4aa69c58b057d4e460919390a9a317d4a67c7fd0f1d53363908852a99704bc0b154c98a12101a953d2a727414f0e375882aa747151c9e14a8395060ea2095c12b2745531e111910c8207040c90f54c58246051aa61c22f046a3d0aa60c75f103952fe23384b8a97b11e49dbc40f08b1041e08393b687270d641c9548b866e522aa5dc63d0e361cbaa5cc1250842150aa34d46902b152de0948339028d4efe2a683a7277d52d6292884ea5d34ba426854b39ca208a486a54b18f161d92a57c6450e5d52a6a5494b1295e4322a58c223045e38baa57c2291c8952a682294a9206552b6111823121e952ae1159134a953089470654a7844608bc71e54a58086528e2e5929ca9430114106549f8a2e15ca2edc5dd0bb61432a4dd49b08d952762a384d0a93709ec235548fa91e4002a4cc6f910a7214c2b85497963227d41aa8bfea92b0e9c2675379a6f24ae2a49c6e1242d524636f9216840f0204103548f9fba0b3c7cc548d8a32145c91a548b86b2522610883309a2336dc68880bd1d51521e1e784a70811521624e8574a9070d2407c855f06e5520603b939aa8ff0edc07892aea8fb1d5c323547ba8222a32a3cc6ff28a5214e4298802a8ef02b491e54758c1e100aa39c2b90de14f0628893c0a8e34bc4396546f810e0092a36c7a3041551ae0568ab8905318b44145469a7de116aa33d411151d51969109463a43a200aa30c4a308dd517e90b814aa8bb0e8c2a1545b80d60322a2cc3a5088d)))) (q (q (ReplayFast.packedGroup 6 0x27420785510aca04841a2871b02aa58c43be84ef0fed5b7623e8456a817123c207940a98ab31542a14d6587423592b6dd2f10e555b6614883788ee31dc406456d79de615e475a56d5812a3a62b69c77301915b4624a80950c8210d2b18c565081e027423e963102a213ac3fb877cad9f088c83f56cd8e321c6c59b56cb81f25b1ab04c40f2c115b261a6834916415ade29696b6ad8f154432296c586e64afcb61c7bd0a46211ab60c53f02955afe1ec85eaad7b0d8c14256bb824e150ab5cd6b916620d345b256b9868a0d4c5ce56b78a82052ab5ad06122ca0b347ae56b38f6e4b92b58c5e7037159ee2c3967aabbf167c2cd83a32bbd5abe1d1841d25f1490e093853b0202584cb0d924325f15ab623986b308d95aae08082faad5308ec32e56a7ad4e03940d582fb05e61c0416156a7820250dc9c656a59916312c1668ccaad4703b46a78173023a01dc0209148a837011ca0d56a1878201140a1569f87820efc94c80410b7e080ab4ec0430b015a6e2e195c487af0f5c01243138f5e0d54175418182fe060418956998086597ab4bc5890b161c9ab4ac0d705855a4e9a993b12b815a461fe925707855a3e14980951c995a369378542ad1718b410f56898306061c1254437867a1972219c4330a2a10dab43d68706a60d3c590568796ca0d5456f552faa5e3d8aafad5f510995a162e68766ad0717143158656ad030a941c6567f867a197480b567d8c5a195ab3dc5910cad59e636e8726acef06b40fe5675813a115ab39c1ad040159c6a96827eacdf091432e566d83620beab35d127236a1a448dd56698e361c645b45667aa5e3d8c78e82c71ead514638d8a7128a1599638d871916c913862e185c509c1598e2c585990cad5986154839694e31594538565f8b8e4a72b2ec1292c7214b4a45565b8b961602b2cc3d708e5595e2ad8542acab084414156538ad20f3c92c5651842209fab27c0ab00495936422931b26b5592e3f392e4abff129caff43d187a217aab24c64b0b49591e32280950869581e2539606ac8b236446d8024ac871714a50564180b201e291fc48b074e48fc2b8563f88de11cc1e784bcac7b191439554d7a5e21f642a8864529ad58ee3739330ac7304a419d8148abf70d241a28ae4aae355c4afd89beac6f0dc4995872aac6b4cac1ba51c59ff215e48e25633852a0a3c2b7482d8b0a20b2b18c40f013a05449f78456ac5f58a48af562d852e0a442b7562b851e0de2986c34d257e148c98656299fa615e48a651afa35e3fc2a1ec517287903c607480f10049589e7e4913b0af244c28d7d1bf0af246bab12c6410c8a2d9ab11c99b013a2b02a44c12906765222b10c1270291587e8e490f5061245e2b0ec21f0b124a72b0dc3a109861432a5cc01b098e52e28a4cd4f27624cc287fc25904ae0bea866d0cd0466089487f50cda29208b486640dd81f60372b0cc0ff00cd585e093841d011d58566ef8dcd04623742b09c189030a0be2b08c4fd098a0b0c17c560fa25e44e42658f3aabf70d14afd560d9a9e03b41fe8114ac17215c3d9830eac1312fc2a687f6ac0f19fca204a71824229c2b02c86910d60092b01c885110e0092b00c0ff00e20452a65c367299557fe33f9250abfb12942be54958a9a52522cbc597030a061c2ce868504fd57ee1a18347135d49c611a9270a9771544a5d53c981f24f22424c5bb109120c63758830ab8b18b4ae255638696558aa9dc2252a754e962a393a4996f0b5c65b54ab844652aa209c39d08250c362e4830cabf31c6498c550981fa54227acc03f1eb14f5e2ae93d6831b05ec0c6526b831249aa1adc0fd06b5538e33494e30e75575618787b50f664b0c42b95d4abef1e0c0aa55f5906e1a8a1adc16f06b557ce23f83cb08a91ee692f85650e364bac09084ef0f714b560b492d4abe3103ca9b55ef8e860e5aaf6d19b23de0b5483c55eba3360b2c8f755e9915a22ec49e864112cd4ba615a8f10916f1bac97448ad915a18f432288b6915b24e431f88acabcf4bc43944d4f8ab6353aaf2d2f12571578e2a99334915f22bc45f8669116d578604a80d4abbf1c9c2a155dd873e0e8c226520580ee576a901d20322961a349024f65a2f241e4163919a9e3f3c447b282c71e3d57260f881989a7b151c42948019a7a5724400902703a6355aaedc39f0742101aaecd4c90235575ea8790f095230a8454855d58242574e1a995d18e72573e27b8152ab9b123c06a54c7a98e4152914c39f0742184c914543586a650d2ae5ce431cde089c71655c99a7a35cc82581c1214951d61cf83a128e9571e26183a10dfe040428655c58476196aae1c2b51fb90aae94e82ab0b011f4e24093610fa61a8a9d9c4952765496e253925aab83154c26d55bf83560d8c17d430d89ae0f12185c30d0a460c2aa0fc603283d18be2ec862f0b491cce14995be8e571cac28b8732ab7f18fc34f55bd84de07eaaddc35506a629baadcca4912ee0d5450e55b7891e2dcaadac67d0cf21692ad9c1ab05f156c6a32890cab5f02745f655ad8312061c19947c582fa1f12ad5c187043e166c0124ca58a9249a261acca5184e08ac61a4ca5845208d465255a99846319c1168c82ab4f32a41148c38ab4b32bc1198cd8ab47140c2b387470d721c42ad0c27106650826311820898ef30cc63b822f1965567e65e8c39044a32a2acec6110e8d) (ReplayFast.packedGroup 6 0x609cc0f57eb88a260c2bf4c54b025215749988d4f01da1b9c1cf98252fd24c1496388e107762c4abf4c1290aba60d4bf4854b0252157490e88452fd560d646283bb15d55f960b997e5306960a6c148b86b06b152c094855d2e22609cc18981f306a2c4c5f386eb258d60d638c980f10622c2ac0fd83530724884375981eb0732c6c564828f090e0d24c1bd83306e960d638c980f069a20c453c84872e2e60cebe787bab063152cc168803100a4bc4c1786eb303e4ae45c7582f972e4874576582da4425ea42ba582b96262b041a49716b0534c7c575556d95da55b45b858278ca60844151833b04a15f966a7839f26621b9cb8980ed0a9605cc094855d2e226094bf2884f26665c042898b6f2fb62ecabf2c4c92fd64b1cbf258258a96607cc11c4870ae9608617f930cb03f152c401880525e25df439657118cfe5c42495c92b125a0eea41cc487013a144c40f83cb1006115c3f08838b03b207c57f581b85fe520ac0cd2bf06e651c629194710f79605e92f931b0e761cf429195ceb02b4c14373834d05ea1bcc38758138dbe60462e586f0a93f0d343dd87c10abe4c6c999949f09e1603e38c930b85fe4c2ac06d2210dd65fe2c05c2510ba2092ac04c2331c19601e9999484b00b1bac3c158038a96143c45b580186aa5ffe04e848727925f3c28b97fd900615d2bfdc64f0de15fe6af28804afef00442d257f58b821d9abf9c1af04015fc618a82faafdf170c37857158b1a166c1d19714afdb1c6439757eb89ba1b9c95c97e9923a0eec5c757e79b8a02f476957e596262c2c26e97e38dce4ae2bf0c4c7098a0b02befc30306ed538e39e84f329c55f76373882aafb71374becc6e726094d263089348afaf08640475767882a5962bafd7672ebe2dd2bb3c4972ecd5f5637c9234a70b4e1497753dd85324f72be9c5c908895f4639286772e215f3e3f0925f013a4e9e0ab815509ea4e9ab88c569082a128cb8893aeaf971274be557cd80ee5f1abe5d3230aed181e9348ad68bff181c2ff57c9966e504457a57c7a9920462be2c0b11b4d2a6e06380c900522a6a2ffc5ff0b4910d63228434af8712745ad57c18832023aa2ec4c328b95efe2a5872eaf7b044c10057bb96825b9451c57b9893a15dabdbc49d17855ed69208542af67121c5b757b1972a1264bd7cd4f075e2ddabd6c499093a2dd2bd5c49d173d5ea62438b86af4f1134224841509755e9681f9093045a3872bd1c1012b655e860379374af3f152c95c579d8b92113215bc2b701b95e6e31d872eaf3306ac5235797882a11bab76c1292dd95d56b80975515f95e5638d854b2e021f9c39757938a8e1332bc8d33115d95e3e38d978d8c7e1cbabc5c29b051e29f2bc4c4150946112abc3c099013a4f145885785922e2ddc1dd847f17195e0e0d9827eaf0312b4368577f8132518620a9460877713042b48415094619ec1dd53218ad24c82bbec487013a512e3f0925f0a46147ca25577b8ad21054251867b2472193c3248a0aaef312b4205540f813a503abbbd2a903421362b27c0a52c9d5dd62ae853f08995dce2838066a8b3157406f9459099d5dc63e48818a81b0274a0653dd882a127ca78844b0cc64f72bb7c55d0caa09542e6844ca72f4e5c0a554f1882a127ca2044578f02497c3f2880329e2115abb6c5690cf6282ab6fc4870a9215c4401925f0fc25da21ddc3bb2dbd4f8625184150cf615a41e793e11416193c1d89238941716949248a0aaed714642b85769881e0274a2556c1ad82111abafc4972ebd5d9e2428b6eaecb14fc0a243d587aa1432bb1c18b20dd5d86076811ca7cb04cc9f2802483f306ac0fc575f88fe2e2abaec5c5041956b609495acaabf324caaf8af4a87f50fc26d83bd00495af60d596bcaeb70114186575985220dd2babc2351fa55d5624b8576aea7200ca9157518ffe1e62ba7c10106d555361a2954cae9b136c9d89340acab0d8cb2a5445a88a1f02ba5c04324e95d2607c834902ad5d1e9919220abf70d34afd4b3bac762ceaba2c345069a2d02ba1c1c72ac158b6b16828b14c95d061b78fc8ae7f497c975573d81e2284ab9dc09924795ce60c4818706555cde021965aae6b017c0dc57338b8a170c99a57318fd21e140a8572f8b8a1962b96c5910cb15cae316832cae53153c45b53978aba14fc9cb9240ae4f14fc0a457258b3a1962b91c63b2b9608b411990c6a4cb018493257218d821972a17d42f088d5c7e1a4923381f248cab8ec58d00495b6eb6d8804ae371f0c1ba57198c8a18f453e5435824250d2b8bc28f06e957de14d809d068a57dab8ac39f0cb21132024c3bd00911e0e31f872a8093495ca76804882a71e0c0a95713875e353ab88c4fb0a855c3e2a792e4ae1b1c6cb1a872cae131554b84570b85360274afb5709894215f2b83c11b022e0bec0d89578a7eb4fd44035705867e5c0e329844aae03152c2b947598d421d6422d56ff869a0bd2b7ec645012a50f4a5752638aa2498ab7dc83710994ea623c93a8adf3353c8a480ed00820472649c35519255bde19d8146adeb0e9c58a56f38ab603b40a54ed79ca635dc0588ed6ade30a5453256efa4ae0462b76c33b02955bae2ad80ed2292495c9ba56e9a6560dc2b73c36329115b960808077023152be2a894aeadc7154497256e189ee055ab6ec40f013a5b7231bc63708415b7e9248542ac63)) (q (ReplayFast.packedGroup 6 0x60145404bb7a44252145fe4a5f8a9604a42ae84c1266203b4b8986e7306a297c963981c94bf201440792f10f861cb4c15871726410ec61d8854b090e60b42ba834910065df4c18492b8a962e8424e8575100a4bc449586ff0e1e1b9c3c184a9306a037c07693c3172d24ae2a5849d0aea2014978812912562e3c52f8b970dd64f0c3c180df306a12a252fc55d09824cc499086e7260525462b6874712a22edc52f867b246a0d349ee921d0f76200c9108bfb05364fd617f8376a7bb0d345918b190536143ca4f8374a46b04a42ae84c101da5c4cc1a93dd26421c5c1a693f528ae03e437c92350a3215d440f97b6a8af2c8c57e85132ea94fd61a68803101e48743e1978b06e94f7658894631761297e2ae8b9f171a5eac52f88031012487441b8af302021bfc9b4870f0b7a0d8cadf82fb148e06cc9ee861694bf488452f971317292ede2b687470cf65234a2b871910621c642a593f52ada521440f8b17176e5cec9e4556d869a1c64401931b0e72139cc0a53f58a962f8c9fa8b0aa91b52342a5980d172660bc24e97fca91b1c642a580ed2e2660d4bd684a90aea200c402921d25e25e34578548385365214a2cd71b101d515ebec9330a7eb127491cd21d2ff925462b6874712a219eca2b948310065c4c52f834d2471297ebd5952316ed25464a8856d0e8e19ee9b486ff0e1e16f408097e50cf525462a5983f12570ec4bf544578796115a186ca5f061a05cc49597e502021bfc4a89368a6b3194c2264a5faada040418686ff26d25f944a8c70f0c0a19eea39935887634cc43739824861b05cc094855d076224ac08086ff2c260c344b78ba312a219ec5f949518202121c4a88bff0a8e4884c16880f06821f0c17d81ab304e29b4c238ad492a3353c0769713074a04645e380690a260f2c9fa9522861b1bfc080961302e604a42ae97e512a2297c1a6948d061a0464a2c880f24422f949f094292ef50c362ae812901be03acba9830d0c1e4f8438897dd17c95d4ebbd8be510561b9cc1e430d861a0f143028710a8b3040437f9458a91b586c2b48948a8b31f0cc1a95bf2c660dd2a14d3fd00820f142e4871094bf246433d8b8c92a305ccbf2895124422e54243834d0aee15d427484e729192546bf286ff1006297c4078777100a17ec40181012c2605cc48c8b950a1e151c04e848714c60d0417d98272f3206c4254828d019201a4035811916ee4be4256841928b124ae094855d125625445d18bff164e151c91080f90692200cc16925f17e650a40ab4951a9065d4c401922112a2254c5f293e12e222ee2ba9d25f263648745799787069a525e0aa81570a4613c2a41c14f28ae200c9108b19292e5ffaa2bd21d15e6297e243834d2f9d24ae094855d1a9e5c4c1cf945714be520c90e880317625c444954bb197625c4624c9522a90723741dd8b10a8af2e8c5e38b27270b0bfc289948294bf297c1a68a63100648e6c168517013a121c9e4952315f9298e24397ce94bf2bcc5bb9785243a5d4a1d8c1290aba55b408086ff2c265f94531923907624e14910880f0f865e6c08098350dfe04a42ae83632b7e0bdc0a583212e22297cc238ac0a70b255c33d8be6876348e4ab68a632fca1bfc2a583b101be61241a68719270a5c0427484e70a261ce442e885f25861f0c0ab8099304e60a420a9838a70b609c9c243b18dfe040409482b702325fa41d85385869a1c64401880f24be4c6c3e184f10e7660a40ab86632efd48e60b9956d14c65f9437f81012c26152c094855d270a143c91088050bf64bc4bcd9457171e1bac266872b074a18ec91c579b81be4f0aa2bc7190202046409482b70dfe15741d8807500825e6c91c981ea70b24345c3867b8ad2105425197d10cf6282c302864f2fa61c42531d7e50dfe04042a593853082515c06f8a633093143c91093a3100a1b9c2fd8711099e1b1435c93da94c7152c2438575101e1f0cadf982714c6610eb199844a8af1bfc080854b306a046403494572442203c3bb95bf3085611e1459845860a0de2c21c09d090e58cc06443b18dfe0d8c17d805905ee584cb7f84ad0c1e51d4388802528e60ec49eb5457890e2b2404e8575051e515ac20c54b307f0d34c16c4870aea5f3c40157e9a60a1b9c38886c50d724fb29c2c45102e65f942a5982d100620149789385172e5df4375872ca70b05cc2a58451305a203c3bb880525e217ec37f81012fd2143c9c280df2746133c37383a5307b1c44c1dc6c50d7211229c2c7190dfe04042a5856d02324e14228854b303f15741b196ff05f6002402081b307b65e6c22685370a621432bf4c4510dfe152c2b697a9013a56fcc138a4109520a34064806b270a2dc2bf2c6ff2edb04046a780ed2e260ef408c96ff86c656fc17d81b100f155b60b981290aba5f9438b853d0e4a5fa4c0f956d2dfe20c4bb643d787420f5abb6c1290aba25544ab976d17cd5bfe2a5855d069a5bfc98f94eb243a4f2428987bb100602642ba84752e0660e6c1493d92e2e2a92c14d71715715bfe1a698290a1e4884a4f96ff100613dc92f931b02ae1cec04c866328c2609cb8b8a76b05304a42ae88d311a25db4585556daada2e3c490891d2edb128cbb6556d8a9660a4c1c931f121624349f0956cb073128c46288c72edb5db4327844ab03f05ccbf4981eb06b04a419d8a9cb06320c458d581fafd6) (q (ReplayFast.packedGroup 6 0xe528acd77f22b21a3c8a9577f8d261a44903576d8dbe0afabb5c12101f20d3c0ac57038aba10542519702aeab16b43e2975387525d163e487929257121cb41483b925620eab9dc1c52ab945ee8bd907d058e467a8bac2b522e95cbe08e811b01d613fc28280ff2f692ebe2438bae8557060cbfb82aaac0f15ac091945cabf703aca9c55198dfe56faa4bc7e126361162a46c173263952162ab857aa8db136c378545b847a0c749b582c3003658727f7c03f03353c660ea9540806f00dc78c8dcd0072384278cc031006a3c627cfd04320ce07248104f8d9f263e5c0ef8f9e9e273c4c168906c82c7048c0b1492b925654641178e7e925708d41188e44907741e4c0495188fab1f540ea81d11fdd1f567e881d91f8d179e2f384b085db1be41764779854656d436740e38ef2038a3bfc6dd2d2e1bc239fc549092615d222ac83310761f8499985750aee145427284548cf73e348e082d32129147626084c50de1116622d845909e64fa228dc51b0e72216442e87d5258614740ac451b8a46146c3bf815888bb121ca068803125619ea0abc15702aa13d427b85210a461174504873e82a3200c0a8545981fa05c40b2521f82da487aa24c00d00120b042c981b8a6ff0e6c3c987c90e9a024c1d4536b801a002c18e823d043e16641615359805216a4217934787ca0ea25f2c23f2cbd2ce6bd68b7309362e6254dc34b12a32864afc491b85364d1ca4247538dd6187645b84e725bd159606f94b68abf19a475a449f82420d140aa4279869a246a064c27902e60c34b889221093e157c934854b24425ec4064455f96f25c4c5cb449f96525c4c5974413918a104608086ff2c2509e6401925f082604840b9880f0eee201c9b7880525e2026c186855d176e5f2408086ff04f22de424c8513082215b45d1854b0e8e1c3c37392e4882309e45bc8415094619fc9d7846f07920264208815528922922209c30d02e62cdc403936f100a4bc4401809b0aba487456b84131666127424f4279a47a53c413c827b05f5127e37f8101082a15b42ae8b350e8e152cb6693690e1e17b437387290c76112c226849f074a5d6c59481190a264dfa209c6ff082a128c33f9607275e11bc59483c901321264289973b0c225e8c1538a9f0e221b44329874e81370c3404d8487093218743a98951084648842af8345024215942a5871b2e02202c27484e32e2e4bac3be87b30fee0c440418625082529c6b898be692a3121c5f2971324422d3a3a9c09b090e126430e8753068a200c92f812102aa02eca2c4753861a026c24387528c3b05cc1868b2d16de5c4cbd48951262d13be14a984481934fc42ba97110a965ebc5ca409b82e60c3406484ef01364fc430e891f17ce5c4c5f9948d1765247e090872126d615da30ecb4f2e265c4459c409b861a05cc06484ef1006201440792f10f86247c4a8925f176e04840aa809b08465c5c5f981210f62152c38d87b90e5e0c4430e8413882651b24a8cbb7171d247e18680c90ea72d5c3a98b5492374c6c92f94968ea70c340b98b2d0e321d4c4188b4e8ea703b4bed44ef89de0d4c1a28b8e89df2cb41a68b5688234d640358753174103260b9830d01924fc4208895106a60d141a78b972e5e2bd2208c0c927e205cc186841112a25cbc5af834d165d10460b9830d2bf625420a8c15702aa13a4bb540c9813a05cc186842310062014403880f24be5f3c978936f0eee0d04a06866328b60484a089435068a054457a8ba31236247c07984e909de13d407a80f70dfe5cbc2a58a7105ee0bec2068411035629240648ba12f1e0a6454d40c98aba03249ac8b78a8b7200cbe7834102e60c34afd81010dfe0bdcb97945b2e634da438785bd2605516e186817310065f3cafd972f0dfe0d0408082fb05ee5034331880f0eee02742b6855d0e8e06aca2d80c92e6150363f0925f2819516e40197cf0fc202741e585132a6e1034a2d40c9895a183c38886df0342046403480c905125fec368545b901e1ddcb9d954d052a516ab9dc80f0eee201c9b79359145d5cc6ba28b28ae5f1bfc1a0810105f60bdc6a793312e2603b41de86ed0586046400a81ab00f157eeafd8c93166d19ee2ba85770a2a19eab41c54b0ae94d6603580c907d20a341d293590951592e1a695d3890e55c6be7880312a121563778854a93b57ecab842b78a1e5272098c131056d568628797928dcb1c04372556b88765a0aa4ac5112929314e0c2956a8ef7314c3bd544f8ac6513a5d7c49d09322ebaab6d72f088d52362a5881ea8c71b4c21f86ce88af144c22b545789e61cfa22bc499013a115a9f7c4170c714f762a5964b2e014e162a592e4a6071b7c37852358a324ae25f2c48709322ce25dbc1212636497c39095d2976303e4bea4a5f86920d3458d4951813a121cc1685770a321454272815527de59d2197d5a1065d19ee274867a925714642ba467b813a5cc422c455f97625c4c5f243b1860a15ba186c173025215742b6830d0e8e25441d88ba3180e0a6c2af8b2702021bfc9b4870f0b7a5db45ff94730de2488417b84c50e46200c1a0932114c62fca2afc0f9069219ec5ff850f0abe4fd233dd713270a2f1a1d8c173061a25442b687470cf605cc49583b114be152c5db8805101e4bc43e19235306a037c98183490fda4f0c5fe5303a7862c6a91ad23506924b2291acb251636) (ReplayFast.packedGroup 6 0x8947e9570f9bd637ec1138de8adef0a54bef44dfa4e6137a9c6c6ff27195a8e08095beac8f0d34c0b55f3a2920f029d3c175275911663c2885f0f021f9404e866908b113c642b877d0e4213c497547e38fc61df49d355d5a45e55e2a5ac1070a19342e37f93691a161c3a9f4c34d176e4dc29efc0ed02314e9604a864508654d9e1e5848308b54b6e3978f05a5b61cea592c40f2c8d2c8e0b4855701fa494c09180a901463c1258ec1230ad6130cb03831b2bbd2c5e0b480fd015a494a587d3e92be52bee04c8afa960b18542044afb86ce4f7a578c47d2ed12b86146936690a712644294a7d81fa6214132939c935703f4c4280eb01ca50aa46ccb2311b21594578816902ea26ac58e94b5260a2c9245bc54f0a2222da46cca7d11b24d0c5704a7d91b22b842b28af113562c142ae963914fa5e2c57d8b1d0afa2c9423a84a1069a60dc5874afb8aca2bc457d880f0f864e94b8b4b058aca23645708b05162e2c7457d8493100a1f6497896fd14fa0cec3a39002962f26ac2b28af10aae2c941a68719160a154446c8ae1296a198439692df162e214427388b70f86037cb8b96f714f952d637386eb31194e961a68b2495f7152c910873f103e2c5c582971315f534de38d84bf296a4eaa46cc71b1a6e26ac46c8b1d10622c5c9c2c0ed25a9236e1a0939c91b334dc4d5816d0aae048c46c88db01fa621405080a71e0b4be40a247758eea1f0269bc56515e21c6c183814f02420d1469b8b1d02ea2c941b58bb72baa1eec422837305960b24b878f0501da2c5a69bc56515e21c6c2a58831162e4cc43738a29a5ca2114427925f26664bac27497008aef161c2ec86f10e191596c478565160a124c2bb8b171452037c9d286eb164528a60b98143164615945828173067a10dc53e9719142f02546fd45778aca2c140b988d911b603b42ad96a31452623c2b684930aee51fcb008a168aef2bec25e97ff00d634da2b2d2ed163a1594b898afb26621b9ca748ae10a2612642bb880525e24e14591456596462c5c2ae817325da2c742879701100a4bc42a793ab27861594570589381f6045ac48d3990235623e9768b1cb11b4cc458b56398aba58e2c45c55d2e4e1132042c0fd01096226a7094e487f314341fc811ab10f06240c282f2a68f16b49a351f78bae188c8fb48138f224a44930858310251406280850909f6176c0fb83f90c2d62160b492528f2b1e540d24d09805e3422c41c5bb0cad62062ac83af088961fe387959d0e215cc637f9730afc35f8490b86e30a8561f603b811a815303fc054587ba4de18b4045821eb0db1444c365879858e4632c3bc03330eb187c03f809730e74a6c105537b898a0b0a21ad63d012a4dec21a582583ee0472931c34f30491fc62a88511074e13343f887ef0fb6212c931570782025c1ac38c0592af161be20c92f8b0db037cb94586b82421bacc125869ac6612a4522c28d05262912b7bc1292ded3f167e382cb1f89619e7eb8fc5059e3e4ac32cdeb016234bac31c5512c8d49ee93d8096b0c317bc7e8585f824621cc4389240a45f03fc917585bb0b63e4ac2ec22d20595cb62c3972cb0b73ed41148deaa95b18c42308420a44752b491191db0d124772a56d1df23ce1a548f654abb0b652b4a5590c8b0b7411483c82272065467e8d0907f037e42fa7aecf5d2702467ac2cd85905960b5482a5859a0c20b3c8b2585783e64a4ac2ac0d7242e0d5c16158538cee5102a34c3cb09060274a34540d89125032c28d7710bed613e1218f58b09b16d411a9540a76719a42448719276620ccc25c7e126364b9c2798736b0931bfc17b584582020bda4b8c17312e161062488574a8e71bfc1ab810105ee4d749b485bd28e560fe3788710b0730d840b5838cb0631c8409083532ba9582e3908351056a582c9b65445a88a0dd222fc1012f46520403782c30b261314371850d0a86117c1ed5459a7961692042c171010a5162c17c16d261d60b63a09828b05707bc03c58298aae15fe0b6857e810b02140b056b38e365acac12c71b056a5acaa4fc26504f61b4a9f3c7bb293e202c98d84e727cd607e1b2939cb03b042490f416786d2059ac0ac3612739603607f80710235247e48f8bb71005001e00387a0a4670bfc91958098c9e1692bffd2572e995a4e2a992572d255ff62dd8714ae833fe4ba08fe8aff70d6410f48a99152204abfbc059080255e408b81012b015fae781900105ae3fa2bf4c5bf07895f9621383e307515f76110865a98b7316c62c850c9e173c2c7d357db8b22185a031c5df00ca06e4031850cafab2dcc2418b88afa7004c0058078afa302d46f557c98d1a55eabdbc68b2af55ed602a939d015d5ec63cc87a323ef0694002820aa00f47dc803857923f910166b2802500e21012bd7c3470e75059e08480ad0246059a0bcc1790afd510e08b9443023919869988d4f0b9203b42ad8175023a5a4433054718a3251c2bd5c369273953a6076817329d10c4e37c8312af535ea416982cd22dd5ea67b382c71eb5429e0e081d3214d3c2e78582cd1fcd5e6683f8f75059a45f2bc9cda107ca4762bc7c03b0f121f240c6864107515e1e15e932f01b20452a85c42f24e13e363349496818f124c04a873f2a16031a3eac7d51f1917462e8825124e95e16427933327e1021608d811700aa00f4042571d83065c742c0577f86c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f443f58ab508b21984563854d0a220e9ca4a84cd01be1b9c9c146678aae49545688ad50cce05de0bb83471519199e14d868702da4fecc148a7f15aa199c3dd93f48ccf1d14568931b0ef62afc4c8899902da02b4a6593f70ccd264656884a9053648745db8a7f151a0ec41b186ff2d460ac488f477ba6361f84334848929c505de56a81770e8a12a41a6834b133260bc53f417795aa4b4cc148999069a05dc25443b1820254641d84667951a4db453f445988b24d542ab95fd0ef64bb42548991156e2b0454786672c622b52333c5570cce266a4c8c45925da12a43bd85572bfa4efc9aa8aa3155a26443338996932312a42ab95fd0cce26444cc829b27652ab62548ab3155a263c14d866901fa4e74929826504f63f52551d3a708ea2a8c5598aa715592a8e9d3847515462a2c55e963115a12a8e14d8aa727d22a12452cf9b1fbd1dee2ab93a708ea57f49df877b25da2b4c55e88a509520d34be787bb15a2603c1ba88d9290258ca3bdc77b14e74bb4254477b94e64e9c23a85572bfa4efc9aa836d05362a8ca4082b10ef52a8e14d847515464d0c55389992766263a553c34d02ad2a8e53b980f157d29ce9d384750aae57f49df935f26aa2adc97684a905364d0cb11865d15aa18f4b148eb3056209941309481200a3ebc7f882e5150122969a1899688f711ec31e87192fda19a4c2588448ccf048c19f81488ccb03f4c4241578cd2055a22cd35f25da4e9c5558741095211d4553866509422a8c3348667131a0d340abc459013a055a333caa915564bb425493a708ea4d7c3a08aa70cca128455186670f760a6c9ce834106e20bfc9fd8a728ccf4c6ca0495f9013a29cc9fd898c8ccb4bb4254935f0e822a9c14d93a708ea2aac55488a5114e2a8432e84b70c7a2c8c4c6834d200a58a4158826704ca097c12c81bb1d6640547df8faf0cce199445458a594321ceac4bd80f15a54fae08486ff27d505e62aa8178b11b53b4a5145e7830a060c0fd41a38346179a003c007041561461ac83949f77153c7dd445786ba0e520a8c09d08ae298c0a850a38dfa17f43895025a04a448c85581bd20c940968519049038a4092851c1bf03a2428abbfc50b245601dc41e8118ae1f0aa4bbf541185860bda9a3c02f268d4b6685681d521393eee28884d09f4717ec15b43c1808a0f020a6c16902990eee2ac83ba9bfb4b0ca08439385520e4a6fac34325b11eae15a87aa9a5b16ec3528658911b16b41f0868f1a360ea232dc6270d56196a068c88d01a237f23cac5d5039a1e52068c0d11a5a08b46f48df49dfb00ac0364df98ba617d4c4b881681a322346fe80d11a5a08b46fc8d2d045a18ec11098572e1d37f6696822d1bc9379e3fd866e81a33eec696822d044e223406883e51bca37acc278cfa9b9750dc38945f185ae3e92068cd2d045a089c6f58d2d1f763bf47d185b3045a18ec11080d124ea613c6ff804319f6372c01c87c70f9a1e4440e87c51bce098c6fe86890ba617c27d1cd2d045a22346f24d1b8f9a346a3aec1cf0eb93bf6696822d111a3bf40178de51f4608b40f88cfa9f4708b41138dea9dfb34b411682271bd63bf42ea8d2d045a62344468efd0baa174c7d14efd9a5a08b41138deb30a234b41168efd311b07946f34efd911a3bf4c288ea504c23e3a77ec1bb311a16cc696822d111a4984c5288190f920ea42118efd1bce07946f24efd9a5a089c77e58a5837616cc2fb4fa39f1e098c7d1588d8b661e4cc548798b0a306ec3ae8d2d045a089c4468cfb1bd607c46f25719903a17da3aec5d507ca00bc2d9875c9f7718ecc464f91844249d277dc6cb0561346e40e85f0807300e468d4de984424912696c88d1f22088469692451f7534b631d888d1f225c64c528d2d074a03447e08efb30a237a27dbc04f0baa073c0d34efb9f6e3beac52c63b2ed15c6631d97192ed1623e11097b5807e49d2b8cc88d1f22556e1108f58a1030994bda50098386175402890809f7b0ff4af94fa98baa1e560288794911b08ac11a8de88ec307b444647498baa013c3ca40d18442065ca5294a30376009c023803f31565c64c52985703ca1d847df8f072012623c8088faf02fe01fc1cd85d5009e01b43ad87910e92556c06882dd255a3f8a3b0c22d1f763ef47d483e526b2013c3e7876100d962ae0dd82212e1e37ec6fa8cfb30ae07942d98df91bce0f942ea875d809e01b43ae876131531f243fe83a90c8217d2c46d88d1be15e2ebc585f0a51f1af494758a78baa1e52c52cd39045a34b2ae4c03f2b91628eb4a925d02896286020898ab13f16642e1833f0de2156c09492b2b13b1c3437f989b8df60b02c4ccfb904523e62a60c5f7298201b2c28c2210ece169c2e398509b6336c42fb58978f221f12c28c22130ae00a4021927503760794c28822d20224024c478faf0baa17dc40c87c9012a0ea2c28cfbf1f7a3eec7d4935907ca1754c284fb785ae3edac4ac5cb04424a742ad94ecb11f40441f29008b11b3ffc1168fb8b06f171c3b38a129f9b3f346f482231bc93f3611782251f213bf6bb48fb51bd608841148f930b8e1d9c77e80310cba197c7e68fd705ae3f1a7e6c5990d0e065ca5186f10376011c01f861109923f346978fd10b5a0f941d59771aee217e2c0bc5990cbd5f7ea5194ed0de15e2e40d879eaed35c3cb8cd719046608b47da57199f7e) (ReplayFast.packedGroup 6 0x59403c9475095a232c42f87e38a92103c2438561024202743f196df09c61fda0b2c4870022008c00f8019023605bcb0281511192183caed415788b60c1c43c816512b6235c24494cb245a258c43f834102ad059618388790022008c00f80191a6e48b446c889509120a64a09960502de03f4a0a816511c601a404c8669292e1dc2a09d57128230d4c471522d8b3e008c803c1010dfe504269bc34110f20044011801f00320d7446c848919b755c442fc3612c091e067ca877d85a63f6a275c6e728a1116e0aa887925da0c1c42f89190ace571c463809d2ed61e043f2877d02421c6c22d8905081e11f42a884ea88b71c6c2b395c7118e0274bb5932d122a122422d892090c30d84a84485faa7621ca22dc78510be1e043f2866906a6515c22d415599b621840aa85672b8e237a66dc861245a401c257896e90c30554916900710f2218409083450ace571c9af87412e162362430c155245a401c090887926be186450285448c330484afb45b1a53655f22a2c74112d5055691690070a8a21e42b08155081e257c2a88121073e353c69b894c82ab1514430922d200e04841a28879073e0e646a7894d19b602740aa877d24be1e143d992f10f76217c4b1895f0e42153cbf693b506224ae4b8b85b10c3e191c37b86f50c31336e2a2922d200e04841a2830719b6235c07c82ff257d336e34388790b36167c01185952b8e1bfc4b186850cd20b0c66d97a327470c1444c522d8a8a21e49d1856b2c620c1c2618123245a24dc2ae95dea45b58c407e98850ad6571c46b809912c61c84b0d86f3081e11f439c885910b61eb43f294132459592637592feac630c1ca9d53a3868e0d0c9d1553b8ad6130c2ab81232bbd401e43c854510fe24b44418019003e004401185672b8e58141a1836d060e166c2ca93a708ea222c342836b0cd2401a496c74126bd151643c85452a7624b4443562385fe4c9a496c8790a8a54ec4b7834510f21514a9d891f090a24b44b3553b8e36152cb1183450242538e405953b06e613a4b808803100a1ec4a7156238e360e7c0088023003e0064495888b10060d1c96e931b0dce4db4b0295c70a4e4cd4418887aaa77152c38d834502424afc975877d0f66538e978830f18c30b2c97245458a8a152c38d856b01fa586ca718803100a4c6c9788c6126da534c9d58956a9c748842b595c7073e353c469980f12ad15162b583070b36167c4b787272b8e237c9b6885d2666538c2a29606a9c7608c43c492d90f211fc23a9475125913ae2b087f709d659d2996c74126594d261539348a9b71c84334873aa8bb258c4ab92a711c54e8e4b188e302122422630c6f30dfe238c1a38738929702c46d0494982424a9a222c39f074615742224947856a0d0c8b349458ace155c094945c92131bfc63048cf82520daa43cc945119e252c43c8909301e25224a2c945128e4b5e2b395c6928b252c4a4839f1a9e2514836c71910613c7e7888f1f05920b348364c618ace586a43cc879119e534c4a2859f0b1a252437886eb2b8e05cc6304fef83ea3fba43cc87925da251a43cc94b29a6251428789490dd64c7c9d1887901be4b5aa69c39f1a9d532e37f856b0212586aa40c0df259d51ee29c85330a19432ea3d822f0452432aa3dce47044638c2a39c1ab05615026500809d17e1500e7058e2d045639ba339c339065519c633885830ce54fde11a9042a7cb0d145b453bf8486065a2bdc5550af54e0e28184fd027e04dc95953738ca259229b1d2b3266d00e62d583e500714b4e9b9811aa4ab08f418e961ca44b08dcae44fdf8c3e54ea33ac6230ce93f560598ee89f37152cbc293aa99f702cc67d4b239c86382c1118e2c95ab4cccb414ad18dd60ada566d70109ce4ed2563d4d30b012afe9a18a8e956b02b425b4aad8cd24d8a554c349069a2a02546c1bf224929fead693e493331bfc4c848bb8dfe50ca1d8c129061a283a0bbc8bb14fe2aa40bb8acd24422b54401931b26da2a341d89227133122ee1d88999273a0ec41b4899885731c0415c82f691731d0ca3943b1955205dc566922110060ec453f921d15a90ec65548177159a488440285fb117622e40808aad0ad22ad454683b1067205cc4b88357022e1bfc9cd80df01d6039417d8059056e00940f593e50dce5f4c29c83f90e210ec65548177159a488440787c3100612a456a834d04f2591c04c866307620ddc14496bd2c652ad65548177159a151c7ea4aad955205dc5668547155a3f545464aad82ee2b3455f8aa92442200c53184870fc2497c56a940f069a2b44a2a84a8955305dc5668ac7164626647cd8ab50e7e200c7ef8a8d15522afc53194e909520d3456a4aa982ee2b3459189991f362ad439f8803158e2ab455484c115aa487453f81010dfe4e1a7efc177159a2c8c4cc8f9b156a15247ead26915a93e6e5638aad2e262aa2591d385158d2af60b494da955b05dc56697111006497c9c28999155a5234a74947b14fd2ab640787c307ba4e144cc84a902ee2b34076880324be144c551943b155a5bcc19f8abd303629fa55ed31d061a5baa556c8bb1172047c920922500e64dd453f4aa78ab6052a551d8430add1ebe1a496f685db03e43d782ec82ef05d40bb49918e8250ca333c489154d05de97684a902ee500c568417788b20db4343849b275a199c4cc8ad502ee2a9c55f89910942)) (q (ReplayFast.packedGroup 6 0x6400f80af10f2121c17a82ab0e8e4e3c77a809d11050b8e2b684b90032007c0578879090e05542cd859507321a1422a809d10ee220c44582e3110d11562c6859b0cae121c7788ef32bd21154441896b1272259c38c89231dea4f241c5965511b1115634682a11da50e662c6859b0cae23ac47c886f11ea027431e8ef085cf0544173835b08a90b9e0a882e71232054422a82e710f2121c2b6839912de218c49e840f0a9215d44018805101e4c6c3ec87c305561a1ca6588df0df20d2c98c873d2dee1c5c38e871f0cd6226c1b38611054e13e489f828f291205da27cd3d30b5a16a421842ab92de1d1c155896688ab0b9c0aa88f885cf055443c82e708aa23ac47a82e311f911562c6859b05ce195c2b684b910f2121c22a900b115a13e43a3900e89f30cdc7fe445582d611541738879120a2454171892088ab166c173856d097221e4243859506da24ac40287d925e20bd4b7e86850e8e4834457833b23c50bd649c874705562502173d81510f20554173854b090e165400c8575100620143f0931b0fb2532c17a88c7120a2484a108b250e32612c1a084a90cc60844151828304fe02640dc95f10c22481448042f590f20554c0a82e70a96121c2ba88030fc2532c40287d9263613e45928879090e165400c80fd15f657c49db866306ce1154afc88a305ea232227cc9412bf2232a22ac595003222fc49882f584220a8c91481b904fd0b9e4738d3d10064c6c17394cb11850b9eafc88fc85c71524608415182a20b8c186815105ce0b8c43c888b05ea220c334817310f2121c4418455073e0e8c439829b0aba159434f42f59a6e21d40088023003e006417a96050dfe571c08095192dfe05cc432887300d60c1460a42f59a6e21d428986f902e60bd2171c2e710f2121c0a880110046007c00c82e3013a13e4b0286a110ea144c5878883110e152c2b888032636222cafc855f10e52c3e28997b910061f8498d888b0df22c3a350c87905c60274173801902a2121c27c859b0b2a34dc0b7888310ca06e414c888b0d0a19a422a8fb10d4207347f942f590e60d2c17a88868abf0aa43a1985089f300442c686ff2b8e04049cd951906c65c1c62b8c5d0802219462f858103b23132171c019003e0b9c0578879187a571c17184f911c630f4ae384872ae23adc22e834d0cd2231c3a188d889f30b8c00c801f05ce02bc61e95c710f2121c758856d0b2a13e425d816f03723a9cab882e51d5913e675b84870e8655c41aa834912410b8e00c801f05ce02bc61e95c70022167c011960509f23ab417182c11d5513e600c801f015e30ec43c856111161be42af8d3710ea0f2c28984f90fea1f9440195370a2a207a2afc88b10f2166c2ca88830d0a157a173d22702a321e40aa815111ea121c173880311fa1f8492f940f0ef6236c43748ef8cd21be439b42e7ad0623e20a8c15510f234dc4748ec711ce21e40aa8487073e007c00c98151a9e05cc057886f11de560c04e81510a8e571c756883905ce230a763c55d1a6e23a4289848729a623bc2a38ec710de4e74b0394cb11fa0d0438b949911853b1e69e8803013a09e447e4d3d925623e269bc4ad28e92c3e3348b0e89b7156426d492388fa5092486d0931d3208a488347e3844a38023b8d5c1294a578a2b2c63b0899116e1af8564888b143c91f42ab90f2166c2ca86870cd21a1425c920c82cb3c7c78882cb059e3c4a0abd0cb208e40d41128e0e82ab055418380230b3e055c16e82c5073e00442cd858d1a9e059419e929d0de21c9cc0a87e30556217c97442ab860e008c2cf82dd058a140c387837f056a33020b2c15502e605943a1966082cb055c0b2890d060e008c2cf82dd058a0aac7f78cda8557166c2ca815508b6055c0b2890d0d0a05cc18380230b3e0b74162858d282a1f8c15a8cdb055621e400c801f015e00442c6929d0b0207a40b78281097608fc22289230ee244c48c1868d2301336ec2c917a921b0e7c6a7859f0b1a1bc244ac70b2f3105961cf8d4f0b3e16340b2850b307d1f8e1a783511115059600c801f02aa60540578173022e166c2ca815702ca1a141cf8d4f05ba0c1c2cf858d0fc61c9c37887110a06217c1c682a1054a087c0dc828690bf0e8c26187f782724ac23f1c155302a0e7c6a7845b10f20044011801f00321f8c43f960310f6121c7cd47e38682055c1cf8d4f08b6048416e84af28b91dc64ad9571110505961cf8d4f0b3e16343a186f10e2905560ab845b02aa21e41cf8911090e248439086f906a2353c486850f1a79055e22d8155060e21e400f801902ae244446395c729962484ac38873015e1c84ac187e3019224120abc45b02ae0d740b2416f80ee1854aed4165868221e40088023003e006446b848719b5055e0ab845b10f20044011801f0032059446b848702de1d0c91487f711c62324b02835302a105be43c845b02ae059446b84870022166c011801f0b2a006446c94132c0a05bc07e88e30d0a61f433484bb20190596080938c82af0c1c2cf802302ae1d0c0b287f7200e165400c889503721dc23fbc16f2e1d1dc622d88d710f20044011801f003202bcb029411013a121c76d8ec714c6072c0e2877082cb055c3a1845b10f20044011801f00320d041ae88d7090e059428580fd25de58140a888c882cb055c1ae845b11ae0d0443c80110046007c00c88e30e42) (q (ReplayFast.packedGroup 6 0x3ae4acc80bf1a2520be43386c70d5a1a1c41780b51c9d20be110882f016a38841358e290456381cacc80b919fd20be229861b0bae36ec337882f0f9602d40dd822110ea1704acc9273033233fc7248027164921d670381bf1c85219e36386ad0d721b144648687044233f41358d1d1aba08c46e388751b723864701861b08a6219c6dd4dc78d8a56646e38dc5016e012a6e3d5990176030c67b4dbb8bae55446bad7510cdd347636386ad0d721b144648221045e08cc68e8ec1016a421a68ec6c52b321ae405e8d470176347267ec6c70d5a1ae436288c9044238e4acc8cfd0466089488080bb1d9933f667e8d5d044e36ec05c8e349abb3a4405d8dc6919308841388277119238e42e095991aba387c67e8d751a1a1d9c6ef4d0d8442089c3b38dce99fb33f41138d0c9c3f387c1138e269aeb00ac71c82211aea089c71a8e3b2e861e4c3e48b25248a38ca6bac0c31d2135764648233044a030488048c984423574726914d11924134acc80bf1ae935761108eed119208b4869902d212e433c2e095990ece3574791802b044249149498edb21993bb61108e4f1c52392c710822b1c0e1704acc876719fe374401592452526392476dc1bb164a5d14ab04ec7a26a391411690c89d6f5c8cae5822521cd3ad6b9191269c7338e41178233044a40e271cceab1c2e088c71c4eab844e08c47024c81845e08cc6404ea785aa61e2747c6cb0979374e2e1851c9753126424e8ba89b171304b2b4d57996e0c540b24a158a22285269ec495093a2e9a213c4271d1e47fc216920088d315a427d84690a85109e213920b08523a62213c427085e3a4a69bc48f30c532de7ae8cb71e2a0b547b94d2d96ee0e9c5ca4d09af4e12f2649c013003a007c9434c5f8c465584952820a96472c8c62f9043044a40c262fc22f0452431a62ecfcd30b5315e1f283aa989b062c5324c3d8d6e52fa61dc34d27cd30560179754982316e4bc7491f868a247a453c03b114d2c962d997e4961f08bc78c44458a92111249cc4c7127124562dc8914905308fc4144afba6d64952546c6271a592a0e1239720941301a468440a982d202a24b3c41b30a5256e120972a8c6f023431b48558ab221524a2c559287d06dec4381b6927b14d4921431381f20c4a49cc4ff2c2124c62a693c09257153c9d54923869a324a48ac03b0759241639b8a0926cd24061ae958091fb1bf42ef871291f31bf4301871291eb05cc1c648f38536054c1ba84e92f9523ae14d971f06ee1464c0387c091d306cc17d46e58e461b92464c23504524342457cf2304523742456c55d0ab6083226fc19709bd229e2dc8a830319226e2da8d4481b70c7c06d9278910f419c0e79020910708c41198de490f30b341689094809315640244875a09208cc7094867838a219683482331c15218e4318865246e077c0ee8d5690cb218c6a8909d03c242b2431c86310ca071c0e48d8a90cb218c6b481cf2249218e0e281cd039635ca3edc8630fb63e7c0e281cd2095218e43192d903a207648524863a042407c0ef90268fb706f40e18a8c8efb36440e0906e8e3f18b4946471da9f63c82350c5990b121bc2335c19324ea1624005821e8b2b46147bf82c9236115966ea8de10596374a2afc2cd231d15162da95428987404c261868d0d224042261cfd30d123f421ccc2cd0ef90b8e10f80d082ab130caef415182a24bb41cc82e302aa21bc0a888790b3624b42ca86851116221c44188730cd2122414d93b310ee155cb8a833b2c7247cc2bc91de89f35becbf643998732151427c89208a8b0e640a882e310f2166c00f8595003213e42a28741122a1a1433480af013a1224b6b4545a6be054227cd2ed02a10e660a892d702a221e40088023003e00641cc892d2c8a199c471439982a205541cc88f911fa0d242b384c32bf2217496185572bbe047c9d04399873225bc22ac6f901f260821ccc34902a2603c4a28717073e4d7c6a7854512ae153c37582ff0e5a21443e1829b06e10b9e2a7964882a305444b1815105c621fc0aa88f310f2166c00f859500320b9c488839908aa13e44ad86850abe02740578ef71dda0d5446b8489281a3ad4419838b0e66595445a455f82a20b9c488815506b223ca27cc15105ce24440aa945511e511560a882e71222055447988790cd251544ad439982a2257a173c15105c621fc0aa88f307320d34173439991ae603c4af42e78dfe0d8cae396a327463342171c15102aa0b8c91388f285c705b49a1953a855711e42a484e709e615c4a0b92e682a305440aa8879003e006417380af05560b8c3318879090e117443b888711161c6417a42e3890e0b8c44388f912de515448c834d2ae10b8e171888b1282152c24395d32d0620143ec8341164a0e64490834911fa22fc47182a32ca90e66154828311fa084445f42e38a960e64243871905c655c4b4193c906820d3440188050fc21f6422a940b09f20a8c141821111d2230ca3c88e688ab115447544f9a8162c9445388a328f212a222ac4872ae20d34a2a890485c7166c2c6887710de0b8c433865f0c8a02546e34399890e027443b886f110e1524445871905ea198c1718867164a1f6c42694ae85c70a8c17142f58a92103ca8f984b0e6e200c273857085c708440088023003e0064b2a82832c0a0d04a10885d266624aa155c2e30b1a166c32b856d0972) (ReplayFast.packedGroup 6 0x40e611a8e5298db0b2c6364e1d9c3a4144112903e995b08cc656503585a6308a818c3890cf5219643290429ecf08cc834467b8cf63d9c16a82d71e413d9e7b382d920dd3d3e2c4858b273e087a78bd1a71ebe0b648314aa99e2e2aa47a74f17858e0b2478b502da9fe43ac1128e74a04f07a49495021a9aa36ca80fc2bf057a166400d821ea0270a2406180b72fcd404614494f9046208bc74c50078426093a7f9cff307120e1c7e94ff3a0320e148af4fed82520cc27d8cf031f624d5c0d08fd09f633ec4781cfe91fba0b1c16582c920023e64b9b8f029fc3163c2d086f09b570cac6d583309fa33fa47cc82d31e053f367ce8fed058e3f827d8c5812fd649e4006965a8b03010cb4a858b0b013e7e8c990711f3e0b5416991cb03423da27cfd19320e20b1c8b84f73857e5db4370870e9ebb152cbc64f1fa0ba047278cc34b2931393671c904d21a208a47264f1386ea1eec3e08acda6364ccc566494785fe251a744c2c705964252196c32d2d191836306922a9c633a247189035045a383a718c235045638c2744ce89210608a487e4f11a80608b411a90309de73bcc7889119058e413a788c2d50596410277bce4105963942779d12b20860b3c8854eeda222448c16591509db704841a2880b06e53b560848369285918c627e863126953b36344957a9d8316cc01a83a89d73119c25b4e4f8b5e076c6a24e35845231d2719c07f038208a462f4e2781a237ec7df82291f41355e2ac93209a5f1c649e44ca78b8207cc30b4ca18b8e09243b34c9d9b26358c1848d78993757ac8bc4c99996e5a5466d4c8fa39a323c8be4c95830a061c13f4c8f861243ea46ac41111a9323683782c920bd314654290a0955b104446e4aa985a6415a545c00d00f12a162de871294eb0b247ba4a6f944e0ad451a49978e223fbc65b4991aa1a45da0b0c0fd02e20582484c04303351f5e1828295223916aeab6865c88bf131c9bd41b18fae1b9c0bb81b108be040420886ff121202144cd85ab06c62a3c5378997053658cc4c88ad294df05dc2a78ac902ea4c722d5c45f02021bfc17d81ab02ea16aa4cbc3452e1916ae22c83dd2e0d117e0d88a810fae1b9c0bb892d0b562b4c4cd829b069203e41ba947102a506c60ba81b10ade265c22f92ce932f1f5c9d3892d02ea1b9c0bb85ab132e29d45378c9d140a146497f4a7582ee23644c38667155229dc250865d250229d2537ca9b02ed265e0ba845902ee0db41b588a1301e3252450c12902ea155c0a245ab82ea116449687d702ee03f49a1921f25aa1994bb68c9504f602b454241b1925a0db40dd82b130d21f5c450817526be116438581b130c223620d8c17508b20f749af870b259e4e6c0cb9579036216aa450c17706da06ecc34830306964aeca1047d782ea22842b789972c661f5c181817706da24b499882b114de0cfc88e4a6fa686266c1738992932f2284b19856f0fae0c0c0bb836d06920ddc3dd921d02ea24b499882b115921bac7eb47d791421f5c4cb81752c6615bc1b68a6f125a0ac2537c45900d605dc7ec8d2f0e8223645408aa90bde4fa47e58fd1192a29bcacc8d56932f2284b19856706da1bfc3878741056205d422c92cf273631441ee95d48faf2284b19856f06da1f5c08084110dfe2424388870f0e820ac4042899702ea155437f8567259e4e6c9aa857d2b3255e4bfb922f191e32b40df8c68932f1d044cb836d056258cc0bb865d131e18f424a9628810b0da404247d7930e03f40b8934314de2a043eb892d11b11f5e22c81770bde126c5458a750aaa15f42508a770fae2ab2545c63d2bea52ea451d5cf276922865458c99287605d4967811d1142228c64d4a8b991a05dc545829b312d326e03993b8951732649a98177151605d464d4a8b951632841a48ca3a43a4dc2650c177301e266a64ec29b132d32660ba8c9902ee03b4c078c9b95920bfc3758ff4993311640bb845f192b037c540871901da22dc53c445f82021bfc0d596a305f2035c9cd86ff0ace24f42ab845f274d2a2e64680fd02e24fac08d806f01fa045c9a1812302be058413d80a1015a05449978a8511424be2542c36d067e0bfc64a8a85233a2a2c3348a8e992b0bfc15a9164991b1d04a184c65958a2ae43348ac898830ff49e84c258b66303e346861b085e191a3cec1c92a8d16ae0fd87db0add077e2e985ab03be1e72433c5d72529069e0ef95768057219c632802b1fde219c63281a70eb713f438841a7898a1304c08402b984a303c01580bd192900ae4338c65193a219c6328ca7032e389c607886718ca329ca528c41005606ec0f281f3191a326c651804f0baa38cc65083e500da1d6c3c881a705ba0b849568c989c67219c9228c64994f389c4338c65194e38cc71a81bb03ca07cc6468ca30b565a1465185d5181e013c650802f07ca530271ac8672e963192719ce2709fe0462713c86718ca3d644338c65193b090c64e4e1f8b961c426e3c6bf0cad3576020975c9a3b16bc0e185d50be933f62e985f6989f16ec35d8616982b0f9460a486799360b4c4338c9c964b14ec29488c98296044c0a44867988204ec627482f8d8a1ae435686c71192219c4178e4d229a02d476a48758aba112a417c8670d8e1ab435c86c5119208844178ed31c9608d482495990162012a417c8670d8e1ab435c86c5119208844178dbd046a)))) (q (q (ReplayFast.packedGroup 6 0x50b6bda927500860472a12c8fd1a15505e52b8766a07b162cc0b4f9383160a347c948e9a48a40f2381c70311d1504e70b82cf1cbd45e683c82c722f143de87b863f0c822e0a87bcb9f0c8a2e025d8d07b1d0208a487b440580921012480c53108990c7e1aa8bb08633040437f939b22ee5cc4480936885ef0c6418f82f69a3f129c68f9652a8231d0c1c742af855e57baa07cfef1b4150361c0911ca8071bac5c953ef9ad602c476853e78ca65e029f1c2251be1262e4c58254a7a70f1422653d1835e433a17ac47905e911ee2a8847a85db0d5417653cb8bae19ba918c537279524ce37f89329d9b16a47664cc5998a3aae1198eaa9927002c6494c578b5a315a26fd74b09bd393e3479230805b00b47274ec1885e3b02628c50b18a11c7e120871e961f16bc5874967894e259a9bfc02926fd1eae1a787aa886b154421a451b8ac6146a6fcc1cf1bf14f2e29594aca793172cbef50098b5e4022278c35309e134462b393552e12068a67dcd1130ca02dc67d4d1f8a0e1c049f1477185465942229c4531b7519de0598d1e883749143b84405895a1014c4042178cee085c20d43d58ad21c0c1ea440588324aa41d784ad01ce10129e0c29b27d1277e1d083a313bd4ef620c9568826704cc42a48eb869223aa9dbc30514d94eae17f89aca7472c7c9cfc4af16c54e36c0788d8a6f70daca4e91cc809303bc02453718ab24fbc8b7988ca6cf0accbd147ed8f861fb250cca190e714ca614a8a66a64b1b9c96e52f385365bc2974d3250e7d215626088550ab24b9e9249458a5b312d436852d78dfa4d2c92493caa54b11e495294bca57718c492685e30a194ad637f987ea5631304b9992b4a54b505c2ba5255a5661962921c27123911de69b98778a47f0c5c18e82f6a46f1bf437d9372a4670d2c1a689a8a45b0c14527522b8a0e1844557977ea4530bfc1828a26a43f0d2c1a38adea41708d46f852058a6e1132900c6ff307a4d728e2d3bd178d4706307925aa34f1bfcc22519d86964fd28c2c6ff2f45460e37f96a2a303096c87d517ba6f213423b0c5bb0ec145de37f81012e620bda3dfd6d30f7d45be32a9548a2cf47341b791a0a2cb0c1417f89728963005407d84b0911b174c446515fa5e65c028a8c4e92e7d44fe1a49232a2734f0c4de46398da215e4367441b883618e2888c0ff023543fe9808b1a8f6f1edca5d4e939ca6372405d8e929ebb19040bb4f13ac7e12e270fc40d2c7d2f5e38a86fb0de12f56b2692b897a71a3c8994bd1adf61cca482c669120929d68d08f7514ea0b5c93c91f496fb2edc40197b909d2139c9944b458082113256ac52d0a7a111a4abc95712aa0092324c64930112abe25680771609295e2e08e1e93bf11cc0a8499995aa213a1c9c64d042a0942042ca57010a60544ef4085810a2d145eb899917a255cc5ea408594ae02145eb899917a20e4c5e9849d17aa1c64b41880525e23d74b2e8aae87270ce4042874307250216042817316f92c060b9900294af02145be4999810a4bb45be493582d2400a499c10121fd02165eb80851602603c5ea408597aa24cc0428b44926724cc5e892b713be0d341b193a726be05d423a91c5067624b4557865d17a618fc80249338a9624cc4ef834d24d230ec5a286ff06e65a8c8884933810a607c5a24085868e02145e8854b1e2649a414a89df27d6295a042c935126602144ef93e905360a545e9899914ad44461828a569aa3070c6a848478e324c4c4238856a21b0d4ca6d4323864a0c8c880c6370a8505c60b880fd022922ae2ce858f115543f66eb8f71045a3ca2874cda120fe076c8f550df9d0a47c411690faa0d308b46c6506386960bfc7afcf5f20c60b348b34f399e7244ac168910a9e233c448739403045241a286cc52f0665433686690749d4f436482d82311d4d436616382cb29f93a26744916f20be0b548c850d585b2446282dce09208208cc82d4a7594ea45f2744ce8920de0b3c8e050d3a9ee53d2868cb231de60b1c1658cae996744ec65990faa19f431413f50cda1e2088c89850cba1f65b3c89d50c987420e8c2358150a18f5a1c4d489b906a227f250ad5bd0d9d15362a68a14a18b19fc0a895b48ac31584b0450ada2723a0c11290f8a14b447479d82c9221932ce1128e84993f32cc64f822518653b1e76390a5215a089473f50ada1ea429611982271c5d240648082f8a0a70d7415998489fa7442c829823122d53efe0688ff09c730404b534433874e10ca6f5c0d11bf637ac7e94dfb81a23efa6f5c2231f41220e6f588831f4208bc6fd4deb9f265d5c6f54cd99c72336284ec03f2b32528c38a5097844a3cdc7a382cb1e713cce01f81e724e93c9e11990c49e4b3c9479390e905a24362792cf251e660b2486f4f2585ae0b2c7924e3da1aa38f41199104a10f421c112822d1e85421e6e882271bbd420e3b3858b2d29412eb2f8eb49d6f3d3c9b5929c9d6b3adc75a503db11a4cd2726c223045e38fa714d04b20a133667268cc5998a08d4c2e4cc59c0e08ac7144caf9c36089481e4caba10632ac6114c8daf5232347904cab995608c466282c719b132ae65782c71955420ead290831907320c1198c6aa1070b1c11a8cc4a0cf040482ec6ff05f5415e03b86150405413682690571e720b34885505785a60b1c79b504da08654cc787504ba1ae08a47295047a2be) (q (ReplayFast.packedGroup 6 0x44c0888f750a1a1bcc68d80930e7e200c98d80532aa6205c3fe87910ff61e9c43393cb0ce2069c310931880a705f41cd851307be0e9c3fa8053019e038a68dc097000a629a607d2290d0e0f34742842d227641fc81785b915421e3c3fe80c123c61aec35491eb23e607542e985f2954341fc0c681d183a246821e6ce850d6e10b468d91e324520f3489d809f0ada12d47ea803f00aa53bc0fa8078879b48a468d8e85085a1adc034809f04aa47c4217913b04662a84289868723c616cc2b684b501665c442288ee9100e119ca77936f23e617b430d8c0f07da20841e68de6a453346c8f1809f0ada12f245dc5d91175473637581769a373a1421688c9818244ea45dc1f526ed1b3605e913a8d6f10b42a2d13b29ea3a12216c5450d6e62848ec85451d0a22ec35b86c323c610b435e91eb0ede1aac04f803507c216b405a848707523ba45d287cf04b623243b490fb20fe08a404b46b791761a1c2a28e85013e15b48f886cd23c61b2435b84b523d647cc30d88c920fe346c719d1d9008257ca464c1f1007e01e402d805508e614ac29f88c89a373a14a858a4b83b24682366c47514961b3405a82691dd1292e04f81f7085a02d424c8ee9149601541308079007e467a45dc5451d0a027c2b684bd23c610b45d445459d0a22ec2a291f11b421b0c43e45458d0e368404f856d017e478c36486b723e6151422884b48a8b186c8f585d31b42346c8ec929920fe43a411a85451bce1e1a68dc5d30b520f9468d93589523088432e476f80fe01f43b74935817e368245dcda11d0a027c2b684bd10fb02fc8f1442d885a10a48f898a123b11dbe8c08ee88ed710b421791e3091b0ff48ec430384c242fa104c26123e638cc85f41dd84ea3ba204fd35f013d071683f82351d09027e04f92270919027e246809f025233ac0e283632e724da4ae390a30c0a281a0e2d401060604a40e294312866468491596f32d3e476410482ff16065bd457c41c5860644eca0091a1214607149148a42838b07140ee90bf2afe3682339c6f926190c0e0948ce719d60aa4181876b239a5ce4189810112661bfc9b495c70ce51dae343830704ca099c12c825f1dd247cc87d90bf0102188c2eb820f0f461ffc04e866e86070aa4153812919ce33ac43f887d139227f44c0830306c6040449986ff26d219ce198934f0c0a4922181c289135248cc18183710f764c6cafc89fa84132dfc5c883a716e5027e246809f227619cc33a876b041247348c18312841344ec33a81bb091a542410890fb1176114411083070ede3ba413d827723e642fc31182090bae5ec43cf87ff0ea24f2cba1869312691dbe89d8675017602dc49a476b93f20a6c4e44675a5e62e6414c8a428ce75424548950904220d640d4c6730252522c39194e128bd027ea848211117604a415081a9239a5ce4a70809f014a02ac130867520ce0c4a33ac87f25f2052a04fd5090352522429e82110252473415090fb1176114411083071dd258fc040820704c61e8485f876f00a2027c18996f322ed0c4eb648b9d06aa2bba0d4d5090542084487d88bb08a20884094830704ca099c12f8ee923e658fc85f8081040e175c311853d00a21dac3cf87a311520ccc04f87510ffe0acc0d4867506020c4a49ad1e31b4201dc25e476d8e321c845b1448d926a12323b5c6230eda1dac3a892a32a96082c0dd930984420ac290fd79323d53d7690f8b6506862c8245dc4b923c622ec5ec847d17d122ee25c91e3092a53ea246c48d297622ea648d7cf261122ee9af88ba989f4deca568f5c9177551ca8696b90dfe4d749b481011176473430785fd2a92324489d953b14d229645279633091e478c62794d31469324664882a304b2097c35e90fb05f247c43a7822b20fd55263738b7f16622e745db8b9b108a154495c554793922784a8693691176183c4c089d7052a123c89d86c923c554ee18291a0aa67604cad9550da6f652b44e454bb891a0aa40b98396a95b0dacaaf91cc9ebb273c1b5899f2ac64732685c121227d2c0613190be891b2c04a5d8ce719d64d7c4fe89c913f626e44fc89e1295a542438c847b1eba0d1c42289e923e2473498d967b06d61cec39c81010cc61bcc9b493870a1a620c68589d70c5a0a7c0d5848d050211948f154bba6be5ae48e6836b020254241108c91227652ec5cc8c0316c24bccc1882b30dfe56caa84c65d159647c2a7dc4b9179212248f154f78aa25fb2a7ac0bd1b41536e4e1863d1399535614a8a6aa9a71c8409084f10f660c441028250a99743ec1168e84a7cb534ca6593e517415306a608ba2a97b52f45c283451699534e4e58a01068e26eaa65c34d06a62ccaa60c353069a2cd2648c36b04b2099c132825f05ba43ec8f98ee9217e324493354bd869a0d4c59554bb9d0a030405980bd23c63ba46d084bd297e10048f9869123d552b64fd94bb13c13d764fc863d13c12b2e5658c011eba2f6aa4cc27123994a6e94d9556a8b316a4c534acba8b22b2c31e8ab0a92f18fc3228bdea8f326f49b689aca4ff162c93f54758c6a1c9a7e0cfc11fae08946ff501581a24052886c0d11e0d1586390856110ae44327ccc22f1f3151c6732906104524382905cfff24163e62a2ece6520c208d48cd54598c7e19145ec44d589aa4acaa2bc31d29fd5156b999254a8a308cc6f7543f838e40aa7b3c22f1ecd) (ReplayFast.packedGroup 6 0x1e6cba58f74812f47cc01684231d9a209c94188210f22025c3e290be812f05e4016842304ae43ec742807f0052025a233d1f3005a108c766882125221e440bc907f08ce43ec9338ee904c242fc0e191f68a8b00cc6aa4467805a108c76688250f1641fc0e890bf0386613474241dda3e20774a0781791d0a00b4211802908ce07cc11b929283bb47c4016842320fe3a1401981dd08cf61d487d442d8b62025a0eed07f005a05e48f88e850066108c12b825b1dd201f404b87650f16467cc2641d184ae05e6338854503ba074401f809303a207742a2802d1d0a10fc8ec8035088244ec21185b323e61aa418191eb0b5a196c87d807f012e10b43b2876307ba1d44948820b0db2160c18386cd217e07243ce92951dd20b7423384bb0afe05e4627465b8b6647cc7428757227516ce0e881dd005a3a1421f91d9006a44ec21183cd21f608fc32d82711fa90f3603f929b012d07760e8802d087e476489d902f03ba1d943c58aa083bb0f348f981d1005a40bc742843f23b200d489d84230166025c774807f03b90f360e8802d205e41fc742843f23b200d489d842315421e1c3c68791250602cc04b8ee9000a01fc87d826d217e06f4aa541d1a27607442d941dd84ea43ea0e8d1f10d6e47ac2d4913b0d2e07442a2802d08463a1411983cd23e61b5485f81c90baa077487d875784ea3f5236ac05903ce4da4a9043cda3e200b42a281d10d6e3a141e6913b046647ac34b84230c36174c76688210eae1e4494887fb0f4e1b3485f81c90f3a47dc433866d053a3ba487d834b29311b3601f805903ce01e21e6c54522760f3424646b783a23fbc2a245b580aa01e2181c4010605077630f947d2f6107468f8913b20fe00b42118e8504aa077485f81d123d61a5c0ea92710c36187c8f9826f21f50776019913b046216d40168423037a226c3c3878f25221d5c7ef81dc83a3151483f913b046207bc0e8856e83bb02ccbe481dc8d5f5dc49a3465ba276459c1c784a8896b01e402c90bf039a4682181c6af11750826354940682fb1b2420084bc819f124c5d4409f80b260aa029cc110f2500b6742805302fa476406785c5005a0ff48f1809f096a232204fc17d23b200b4a8a91eb00a60ff48f180cf0b8a0f74742907f013e088481782290cb643ec8f9825b0d1e3ba412b9009217d027e0be91d9005a54548f58e8500a60ff48f1809f119216bc74280330ede08243b2878b14963512104c493012d00b67428da10d9a05f48ec802d019e0914922402d9d0a368406786cd20fe3a146d08209017e00b48f14209a0fe08246d040cf82fa476402983dd1d0a47c418183fd2a2a1dac8f180cf119207c40ca43df80fe187c7ba864700624a12067d1eb23e2478c34a8e8520fe08d41ef90bf019e095436a8ab2819f02d406743df83863474a67984c860747c47428da10d9a05f48ec8e8500a60c0c6d083dd013e15b41d591e307f647ac2d483df1dd230f48f986891bf242fc0f2819487bf02c474243ab926a3a12181cda10d9a41fc11a8da107ba027c2b6893523c60fec8f590e901623ba461e91f30d1253420bec0531d0a05f4181803f07be44ec1e691f10126014c0be83dd06060f7c742913b079a47c4338840123d616b404f856d0d6e43ec03f80b31dd20eac8f986910ba65e2caab46b7807e2f92338d13b0b673a1406091e2879b0f743b585b31d8208cc3e680c1085a02cc41391e300fe3ba41e690fa87bf0c0c0be83df23e218862e384b5848a57221efc30302fa014c1ee8e850ed60f7c8f1840123d6556c76087cd104e16cc04f856d085a3b3403e91f3187a3ba21efc3df045a43ec12d8465816a3ba21efcec10f9a209c2d9842d2f6e01fc03e81dda3e6077487d430382fa3a1402983dd013e15b483f85b907be47c4181913b0182478c20091eb161e07543c787fd0166554c77491f307571aa4a5f43039d0a014c0be83df23e241fc181822921f6096c77480b523c61b0cb5443039d0a014c0be83df23e21dbc83f85b907ba027c2b6842d0852478c36183f7080212e48f596a921f611948f985d3075612d40e18302896b188c66a818c875747cc31185b902f63a1401a839b1dd211cc933852b0a7e1e7c0a587cb102a037c1d586e91055119661e82631dd242fc0e188130f0e0632216c03524f60ea21efd07f006a0f743b58ec1046a1f343e788270ed2025c03f807d21f63ba41e691e30182096c89d43cd880209d48f58ecd23e505f67428da10d9a014c0be83cd07be1b0cb3743df848a0f7a1e6c17d1b423a1401a805307ba47c42d9842f1d821f343e7881d0ed20f34110822d21f6095c85f985723d6073c2ea80b10bea3ba4344827523e50f7e1d2985708150f3605880971dd201fc8c0417d9b423a1402983dd20fe05f48f880bf23c600b4104c22921f6096c0d3c0b11dd100b63b7809f0ada069c8f5802d0f0e4a440588ee9187a096c8f9955721f5069e361809f0ada16ecae290fb016212e47748467041105f683f8da1085e08d445381c1217e038e05880cf84c23ba2029c6b71c661adc216913b1d0a0f349148c0f007e014c049c2212cbd014e34380c123c61aec35491eb23e616b40298765103647ac2e9803f01663ba402a8079037617ca029c03f013e15b40598ee900aa01e425a81bb03ce114423290bf234200d42d6809f19ce33946748ceb2006))) (q (ReplayFast.packedGroup 6 0x1fcc2a64d45934a269c3bd8d3d908a24aa699c99d05ce26da541cd332e124f045414d398c7a1fc2541c29b1f96603c541928115b134ce9e08667301e2b6a68fd2f129ed346e3ef874102ea4e6c46c9761282a2d6e1738b5b095e27ca3a9c54f0ea51f7e3ef8b1182ea50524b2c96528551f7e0ba874127364e9c67387df14062c9c1a482ff16220cec0bb829106e21eec3de87d905220d2423a97cf227e2fcc28c852109425b445f04b1182ea4e6c59382ff140603e41a492bd16d51f7e0ba939b1a3604a419d81771a3a10ce58893ab0522328c14884332e361f7a68ec34b069a26b2588c291274e2c444d6834b06e21eec3de931b0ef61f6498c89ed0a2e147c25096d113c92c46148834d06e21eec3de87d9243a10ce9d3847502ea199c58884a509422bf4a8e8b071632025432084329a3705d49cd836d293a0dacbc38cf799d633a417f93c115c533ae4de8947135933a61b987bb176e48745714ce793fe301c22a88d899cb12247c64cd584420cfa653c4152712111c93f972d0b561714973862709f64eba63ad3fb11b10ed61da8d1e98af211491a47538e321d4a627d4af26565c5a61ec55125fd30462a88084981f153c8bd4be58176030467b4ba9817e36f2587cd0320d23582580c0d11a7122a6454822b04523a52559d1031c7608d481d48a9a11e08b470c44678b52119a358c6b111512a8602c9369214606e223bc47716fd229e76582291d79122e4538d0488ef11dc245847916dd00be0178c56949711f42498b8892970b4c8cb493581b20af2454d1db1b2e0f948e748a79ac608a46a0487d914e21f44544929844a39ea467c55d2d812326376870c9177048c46748a7914e3702454ced1016a44c2453ce45017639ea44dc00d057921f606080b31dc5219e2ae9396904f31d4658822f18612086308860f00f120566eb8e7909963a0a409c16b028511de5b9847717111fd60158e3518611f3e2e197fc8f5741dc73e822921e51e3e83890ed045239da3c6d8991be11dbe2498a3c81c7038c8228d6b03b644ca2bbc76f1a6507460e885768f17142cbb946af87ca1aba3c4d0f1125239ea3c3c3dd09791dbe6f880b11d5d1dae01f965a8ed3013ca2c47658e0e4df40d347639a6637c405f8ffc8eaf12ecbb384bc8db3358c6cd822d1a091b5616a91e08d9b126c69e46b78cca0dac143465b860e5db22d9c5b30cb646640df90768d631ac48e883e71b291ac61f083e31b3119c6338905505923c52338c2c705a63d3232dc5b3039a070c83045f38baa16bc2f994cf2a8118867738dc1046a3af22d9d0b92046076485445b1a3ba41d411a8e7a8b0717542f94577a7de39122a2c1110a1912d6376870e891b164c2bb445386a20d544dd442d8ad652d21efc10724a50f1e1688e5683c3210417c41dd808e11320eac0af02f20f1a0e9c0f90f5507460e88d050166345a0e8c0b7017a37020d3d22f00f1063630d845282f3017405740e381c635040f0907681c707540e98d98812f174c2eb90b880770f741e1402d8bae35d4ab0402982f200a401d86211b4200b47428583005a108c0bc8097005200ec12286211b42615c8f5826301c642fa01dc09702f200a4016842320fe06340dd81a71b42098c85f81c323d630741ee83ff23b2074401d85b9075243ec3e787691d0a08a42a241a7a0fe0704580418da0fe00a404b8179005a108c0d38da103a243ec7428033045215143b2878b1a8a06342d791d923d607dc1ff8c1c834f069c8f180bf1d09069e83f8029005a108c21f91d91d0a16e40e890fb04521514a589542805305e4016842323e200a48f585a91d0a077421681bb034e368424691e308921a542e69273244a5a7411083df21f5123604b8179034e36840ee803f085a06ec01691f1005247ac742842304d2097477490fb00fa08b4abe87a1250649dc01a848d096910b60bc809723e200a48f58e8504c642fc2ea8263217e09a4774825d21f6187c11688a8834f3a140d3817904d2025a071cc1523b100a68f8809702f200b435885d91d0a077465380e302f2025c12e90fb045a01fc0168423005210b20eec02d1d0a47c4211907f046a0744c3b90fa83a305e412e809681c7368418183ff0891025e0bc802d0846025c0e886211b4207748f580e3217e3a1460a91d90b0710fc43e40e382f2025c0e886211b42038c74241dd82f2025c0e8824530ad07460bc907f03ba0744774825b2a0d074683f858323d6074485f81c302f6025c8f98179005a108c02895510f261f24742876f0066252c05a91e3200610fc8ec839b122a1d3407081131ee9074683f81dd03a2541a2c1c1dd20fe160ca83457f8b7200ec0e0804f07c65d4caa541dda0fe15fc87d91f30c4605e4016842303b915fe83f857f23d616bc8f9817904b63ba40e890bf038655443c987892a823a122bfd07f23e605e401684230b0615fa0eece850ede07722c1c179012e1af483f85830c5a4cda2c1c09723e605e40168423044208ec2bfce8521f61dbc31181ddb0e6151204bc179012e07741108f590389077604b91f103ba532a233c3e71bf107766d08e8503ba069a0e2c1c523e1077612d8178812f47cc8f8861b02f200b421181dd23d6174c3448ecd1042209494887fb0f96119c04b8da10afe43ec93395570cde3ba403d8451210115fe0f89225046e172c2e691f523b2) (q (ReplayFast.packedGroup 6 0x358646c828f15352866148863f22811bce0ba9355128606c438c812902a2155c2b380551b4a002c00e821901124ee407697e1066a14e463a8d1d1c62055c6b082890de6286268ed2452cbe113263ac34b134223624a7c33b025205d49aa874112ca03540bb843312871bfc08092cf007a5bfa219cd1d0866339a492c099111e50ac4a78943124a234437c8904963b039496a4965a74e11d40ba80d500d225943a0980f0cca02649ce83411b2e31d24b2d2b70cca02642ab939d163a0d049d3847502ea035403487411b2e19945b3872126162364967803d01ca25926cbc29b0f7f1efc1ba4d55a0962c8a3bac291092a02541ba87750195350e24492d09a632e8c588cb351622273262ac3f524b1058638c94af02c124c61599830924738e4b834919ab5633622b0c1210ac1212e62a8b968fdf1544a4a89310fde147c425872e88c734c45bc40d582ea505406a4161afda153c04240d5a5da03543a08161173e272c4918ba082c3118c0b092ed01aa0cec9cd87df06d6365c123900529b624645d18b35162312bc57949198c7a2e1428dcb2b095e2ba2231c0d525da12a40b0874121ee118c5cf8b8113962e8438c94f7108a4c6c9898a7711b1118e976874101aa155c0b0857d0a3657f448c4461856251cc1b1951905e613fc18e83210a8611842318286923312a487b9761023a046c9cd833f01be04e407580ff1232350c48e89211621246607f80eb1232245c5884d438e3231542a788b7138234c64238ae698ab02145768551108e271a588d3992d5e0294beb451b896e197425490f7023a5064a6c82b1248e185441e95d882c34bb42ab816101aa4d54b8481510a36505419d9761023a4e6c0758d970486091c58897e9089a1064c48891d16df104c43884af11c92c461b587df1a860a7c699451ba5da03543a0851b162250544e54b1197422e7c491d7611245146ea0a80d525da12a4b84855726aa046c079939b2ec22c445d18b77172a27345c68af31aaa14441e5809d0df2146a588c11d01d6037c9cd811b2ec20544588891d16f22e5c9cc851108325ca438b972e96231c644778b87116e2dba477c7190e6620cc98d8ce511de2ace04e899e934b3ae4261416196220582491cb932806153c95c884527364c6c9ad88d882c3248c0b08129067603543a092ed0aae159c0ba84a918aa096ca0c811b134a13fc6b0416182ea1d04976816127ca34c47f5492382ea248a454c8a915651fc637587f09bdf4aec13f4de78cd22dec4e28aeb109a2e326dec0bd01863a1a6cbc36b0fbe34d67e58df3017a34d26bac9772ace28ba699c977143a28bc2578a48909b1544423416182c221340b68d319246099462acd311bde02c4756484d82ea21324d2c145282e3c42426c0d525da213419d84a905261d042ab857d02c20c6c0948567134a197421c8c54934b3f1c12c8fbe909b4bb40b08a7706d50586426812302c121360ba884c8fbf1f7cac28af4909b5d847f5874125da155c699857d08ea035419d84a90252248c1448567134a2e8c5cb863f300a213441b86a30bda506408d871109fe46bc2e19254934b11d419d812925da03543a084a90aae159ca0c811b273613fc6aa89a51ac34d8c9e792549aab27341aa8af29a8b153c4234d3381aa4bb469989cf166e29dc57a834f1fd534ce97680d51fd629dc3ef4be789825152491cd311f8e02f46f747df92461f7a4d2c63f235d1f7eab1899e82a718fc14897590fbe054a3f6d6e127691f7e28c96c282e34bc427840d596224e9c23a836d0fbe1d040ba9761273605c44d280d52e1212ac3f6833b2f0e52741b589ef137e251c4d749ef93de153c375829b2e1a0dd4c198b568fdb1fb44cd89f713ba6014375884f0fe63eec06f811c8fdb4e6c27a86eb0fda0bfc08e8a8115fe2c4c06f98050a220274422944b2e511fb63c181b089eb297c5648be709ea5c5a06ac1752736035419d949d0fda279c4d789f70536346e31e82ff194f1bacb1b47ed886a18f44f786eb0e561fb442849efa1fe2d7a21acb4d26022c2206ad3a708ea05d42ab865d194e266c4f389f70c7e0254375843501aa103c4ee95fd13dd329e0ba939b192218f465382ff142e2a02653c1b1194e1bac3c14ca79636297cb654c91956e021458486eb05fe1e0a54ac6eb01a926ae19291008f075b64995878289eb027424487bb0f7a26ac92f944b25e213d468d8a94935702743dd87bd0fc2512c9788d332ce905c64d287df0e8225ac4b48c91140226ac0b84c9182ea4e6c46c82ff274e11d41a48ca717be5c246488bf0994f05d49cd88d901f20d2417f93012d8e2da419d81b0969f04a42ab8567094210549c484470b560e7c2ce8ca6934b2d3c95b89a49a671454bc649a594ee2692399c66909121cca68fc63d29ed29de0ba939a934b2d3c19d87df0e824e340ba976113422a6c14881b093434e9c23a89a5094a128414d89a1069a29da4d0c987134e26844d1863f17a31bacaf04a778e320dd43de92f1036252bcc028084934b0a6c4d2834d14ed26964d28987134e19a45e8980494ef1c641ba98a50f7a19a49788a77300a2c2a68dc5192f192d3e5888d1a95b718f468f885688f72b6c1738b4f08f6021256dcad908f62b6a68dc36d0fbe05d49cd836b293a5e1cbb08d1b0aae2a0c6998947134e351449586eb2bfa5c2442789a11346) (ReplayFast.packedGroup 6 0x159c30c84a5086652741b586f3086a18f47e5880d200910d621a89e68de7280c5b58d0b164d186623a8151096e01dc03a807107fa10041fb8d4f0c3218c4a4e89ef13ce27dc8b2863d194d18c60808411259e49044a2461994062dac30c8bf284fb1d0427a859702ea5c2413e45cf8b2e13d40ba874102c228045b48c072cd24c0446c92cf01be03b45fe892b2e52454442245978b9e165c06a84f5274e1d040b086b7053618c235bcab50cc918c609185570ace05543328055273a0d0407e8175274e01d4b068b1d111e0284a158957127e25b468d88e08b9f165c06a866500aa4e741a080fd09ea05d49d3874102c2155c4b4896b16d2301c318807729aa173a318c0fd096e053409692f88b9f01dcb068a6b17fa0c14b74892a8b2f03543328055273a13d40ba855726aa5c240a885970536053401e80e52af20994a158183111e09dc99781fb0e163bca2cbc12302ea54749aa84f50e8205842ab8bc517fa301c0a2966930d913d63a0833b09ea4adc3a2816101aa165c32e93a708ea05d414d85cf03624e9c23a81750c7e58bc1588f5900ee250c7d08661235e0bfc1698c9115fe1fbc58d45cf85361974034817714062f8432087752c5e0d241588b2700ee250a2cbc741067613d432e817502c2301c5698bdf292e285a27ac33b036203540b08175274e11d43a092b706762d3c9aa85970536173c094951d00d218c427a8d9702a6027407c8943162513d60b081750e824adc9aa8129274e547406a847506762d3c2cb829b0b9e18c4034834912860a6c27a8b13300a509c6a1463193ee2774c0286eb109e1e0c3f982ff1f7652044d745cf80d2280c5f9809d0f7e0d244a18b268b2f01a45698a0128120a3c3df83491286236223dc9ab19b1116631f864513c50c6e39d873d0e321c8437c8ae28473449c9fb8e4282c31d140b0833f04720a7c06a823900de25943a081610ace1d142ab8175063657f4219847b01da116409c81552e120cfc9d38597030608f41248fef25f22694b0b459782ea05844b2856701aa1d142ab8741063657f4219836b08f608e4037813902aa5c2419f859700de03b4379824f030e084c97c45978e12179c97c80a50783084cb0b423982c2155c2b3847b0272055406a874502ea259418d95fd08665c2407683c1021e00f419f836b293a55e4c3885b5002e016c2cb880d309e08e435b8c5b0e121c142e786308b2f03540ba8557063657f423d957900b600f49d385b52fa625943a081610ace1d1421980ed08b25c2409c810f067e0daca4e875b09fa1c2437d859710461c9c12485432462130a3adc05b18b5165e06a81750aae0c6cafe847b2af2016c00b803d274e16d4be981610ace1d14076813902aa5c241e0833f09fa1c2438286fd0df6208c39385a50a86173c91882412b1111ee4b287410636058406a847b309e20342b387450aae05d4afe84332e125a4c22c836b028a049415e949d0b2e2aa454190632a5e18f44d14597a93a165c675447b92ca1d040b0856701aa1d142ab8175063657f421997092d2611641b5847a8de7598c12097ef0e22545cac096708b2f2aa4674447ba93a4c1a22cc59719cd10ce37f810108224b3c46696af027255e4ad9845f0eb505860ba831b2e121d044b281290676547422c81b10866358431f8161108a4c6cafc89a088b30c6c06a81750aae57f44a1431b8e8a1d044b293a702ea03542b38151063612dc03883fd08020fdc6a784591246037c0878139067e2514a4e836b265e1bcc2cb875308f62a0c4a389a6928b1bfc20887110a1a4be40d085371272469c13b956892474e9c06a8741063612dc1fe8d4f080201c403a815102ea50dc3888fe102ea4ee222cd3a701aa1d0418d84b707fa353c03b83dd0e8a25940ba85570ace04a419d865d08b20ac4b1997b519b20c5c18e89ab234e32d463a843286371d044b2831b04f9165e5ad88d884fb05d49aa87450aae03542b3833f0bca00f4087813901da0394450949d06d6248c2cb93bd04f9165e4068239053e55e4c3882870b2e50a4902922e8b2f13f437e924c84fb03b40a8859725f2016413e8285042a1a142c385930dfa1764c1f4923a6aa05442b38da50b6a00741098089053e248ca14844d0caa31640a885671a2237ba491c4fd0dfa1bec2a1916f2d2e4f4a450c10f007a054437f84111246228446693bd0049233602c8939245d228601e8da50b6a09dc04495b312721d6e2a186e32d2917960ba935502a2155c3a280d50ace4b3c0a2836b0a7614fc09381251b4a1d6c2cb85e52662495c4a28705034d1d6e406829f089a0104a2145e58aae051429f935502a203542cb85e5089a01041e293b90b0e162402c868505091796120864d0bca0a0a379d49d19ee339a18dd3a702ea04a4a8e894f06764d540a887450e82155c06a85670362250c6b0829111421bcc18b831b1a3a37cc15881f704ce0994037875b115219a446697c125f1233654d88cc8eb749fc21c97ef0eb6150a6f9cdf319b1347601e81832f6a3474037986e9be710e4650854300562866614822918d11bce3a08151129e1d1419d81b101aa05d49aa894312ca4e9c094951d18ea358445085570ace1bcc50c82b11eb207dc0f5806f1be638c40c3821925f137ceb96927f08725fbc38884fd0a864934192828694330a4450c8cb5087232842a1832502ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcf45028d0d82e60aba502cce5054228142a5833d02e60e341a08ce71a1a49a498f97c324713436686930116bd34362a58949254e48845b48b4d0a46201431e86eb2bcd28162a5833d06da15740648a0f071a047c29f8341140a4e84953925f1006207c2ba8475093a111c5fe83af17891ede38d82b502421eda685c61530fa415c03b941b299112fe76b84bf016e02f46e44cf7a166356c0eb902a99d30cf46744ceba15646b40e78d8899d30a84c1c4ce7867a03b4a9c4ce582e6597237ec5930c061bf4c1f4cb999b64cbc65b4bd797ae1c4a65ac06f22211de625a86ef0ef132be37c851310a5329e60293a313f532460df8d4c98eb42348dc81d71b69316e2a485470109316619e95fa959b03b4a3f8acc988327e45b084af18052b36b009240958f124c566489b91362b1a0e9c7210df2074a612c53f0a5e111a0dec1bd184a429ca1f4c3ba286369c05e8e8a837b30946a681bd1ab530966bb90a720a1304621f8254866f5bb4c058043049506a61ac8337042206a25efd4210dd63e8c42b4bd18c7a21325adc2c119b525964b28d1e969f068493c8b339516046258ecf9505923e5a588c5130cc12a2e00a8a8a959b12744f14ab580ee4b4a49fc93f23412a5e16a8ef8883b2a6491594308147183ca43807500e20094051841d27b12a5637380df132e0462541c4992f6529ae2438b8a948b45b47f34a179fee3f9c1708fb293df00fcb8e49a58d12453a4d1c6fd272526862608d5693170f3c9b293d892d74a644c54965892226624a7c3452e2d17ce0e185f2928b01047de43cd844a0f324a1c2212c5923fe11988fe8e4b5a4462042178e4a085a49fc37f281924961198c2491931bec46444b58df612d22c8c59126e1248e27e92d692270884816490585123a9a258c4c7096123fe6868eaa91df1bf49a748cd9ba6627a450c5492549212e06a96269067529c6574823815a0544a15480d8e4a2a5a35bc34d0d6d1a7e1a6869e8fe351d42a146ab89465e5c35597888fdf60c415997a32c651f7e2438b7a8fa70e1c62e47d1a9f2404481c8ff28f7f404482394f88eeb38a47268e1c8eb7099413d86d08eb32114566884e8e6738fc11a903e8de708bc6e746b786ea1a7e3dd8c3b24be4c6c28c85172ba119de18784e905964f72334c50f2ae919862a5915e8c631cfc3f3873f092620143ec96fc8c330a3ca2245ef8932124c5b645e5a6622d622e7d3311721165e7e183871f69158606890188a3739d48968233237d13e63dc884482e305c495c44c385ce2362255c551095512fe33b8d0e896f070c6ad44ab874e14443759379099911ee08997fe88c71bfc08082f888c31bfc080918306c6509417d40d581aa4d7a219c0b301823bd213ed49d0fbd058674591f90182450a06ac27d0cc24e9c23a817504fa05842ab874501aa159c230874108f612dc35b84330fbe130c2558b11086a12fc27a863d10961fc423144bf9382271c4e586eb1a7111ee3a0846102ea4e9c13e81610aae1d1406a856700ee01d403895fd08020fdc0a8847b067e18c469987df097e130e5d18b9715ea273c59b843530d512fe25587df097e5b3426184f50c7a347c6f38f0489eb2ccc25788d8898727144e58299276512fe59a8b9f172a2e342b089cc89572e1428d89c288f70544332939d163a09ec132942b0b1e167448986570985118606a93a704fa31040ba81610aae1d142b3833b0e8211ec25284f5067612a487b8475268612fc27c84350956197404a846108c62a544254461867604a4230968e89f310d45c28b6d010a1c6442388b729022ba227ac4a921ee19745ca8b7717060e9c04a8e8c897f270c4e089c717a22732255d0f7173e2e045ba8b932806578223dc1610e8a0cec254827d0e8243dc32e8129274e155c06a8567096e01dc52282b12f6a32e423d427d8e821d1413e814f09564e9c0ba80ed2a3a128409485e5067d12ae13e814f0e8205842ab874501aa4e9c0ba84ab094212fc27a833f0b9e037c09c80e50bde13e42cb87190c3222dc59784af15d9186657384af165117be25084ab0ace22822e7c74509ea0cfc3a0827d274e12840a785e48b2f2cd45bb8b8d29821c84090809d0cd2241427b946889eb1d140b0874104fa05d49d384ab094212fc0a880d500d20cec25485cf09ea2e8c48e8b79172e2e3c31f82930a22153c37598050fa6213c2f787f314921344039806f277513d69d384a10b2e13d22e7d3a7095605d44a180d48b2f18fc0a788ef170e351457544f5a74e12840a884ab08ea05d42ab8069122e2e545bb8b8d0526144404e866907961d6467285ef0fa220cc52383e90d3e01cc03783a50c764ee4a2392f8897f2e7c5d08b7517262e2c38c8511116e12fc1e580df289e4b3c46c427d82c2155c3a280d50ace05d413e84c12662495ca8e8705245e617a13ec74502c24e9c25084ab0e8209f419f84f5139a27044e396cd116e037c2f244f5a74e12ac0b085570e8a053406f84f509f32e8c5bc8b972d9a22da27ac74502c24e9c25584a10cca03542ab814d007a039427a96cd01be05443a0942b124a22dc47f44f582a2245ca15427d8e8a05843a093a709420cec25492b704fa273221ac54f182109f64e589cf138e271431f854f09f21cca0f0d6132a9e07820b0c5cf053609f43a2874109ea0cfc2e7859702ea4e9c0b0855701aa) (ReplayFast.packedGroup 6 0x2adc2a483a52836133c9c084cc917b1e042ad933101da1b9c0bb96e3262a2a3a459c78113360ac455b88b3155622f443d851e917b13241d396a11ff522ce3c088bd117e281428f88b302850ac64c4880324be06c44c6851f0a8e0ac44c7c78103620c34064809b151e0d1424f948301324f1456942b18362263428f855d1312200c92f82b10f024b3c0a38a810252519a4c6c55d0f0206c499880ed2e261b9c555851302ee4f745478129061a051a4c4c7810362488439f97110a3e2adcb898aaa917304a455347819172147cb1d89891172147ca4687811172147c2ad88e9131a03b47e8478193121e040d8833902ee56ec96e498989521e0445c851f03624cc4373930502ed261e34f834d06e51e0645c851f0ab629cc47480ed2662263437692cf02ee261cc0784a929d2262415f82b50f023bfa4c6ca73132a22e428f81b126621b9c0bb8719140e198442785132666263439f9713131d26560bb899502e612a24cac1b10a9622e428f834d0eb22652539c8b9270a147a503c1b10a9622e428f8995afc64cc24b8c3630e06281a45cc1b120da05da45ac547290522ce0d882b181be473441541b1856206c453947ed8aae0354a7241638206208c0b141b183620ac2215c0f905fe4af2158cacf05622a243f68a7b085612a43f7c72126151fb63f787ed27f626523f7c7ed02d226523f6cacf085612a41588a890dfe1fbc9f4442b82e60ac4544842b132a4e141af851f14f62b3c9b6885725e224ac0bb442b85622a2421580df01da147c0bb871b12565ca442284e726362b3c1a993b48d570484931442b95124b3c53d84af159d0ac6158842b14f60d641ad899529d2147c0b98339025205dc2a78acf0722211c3a18a0f159510ae158835712e205cc19c893331110ac625482b114f622e456742b1950e1aac55884a902021bfcadf8363159e15bcb19830506ee46a488f87bd05621b0436586c725e246948d1871102ee10acbf146ab954a2aec2b48acf150e15742549227132a04a445988b502ee603c53d810106c6469c8c18703057215bcb198855060a1fb4b98911f01321aac3a34aa5959e2a1c2549227132a02740bb980f0fda29ec8c196328fdb0dd43dd925f26361fb2543d227132a12a41a68ace94ff0e341528fb094f3316c93448b18a963b6a28fc51f158606c4458499382da155c06a94dc9163147c5398ac28a3f22c44c98665273a03f40b48099068229fc254851f154a29e455c8487150e0dd4c3e9632950f1eec3e087e12666551253cc8b1162e264a28fc8b113261994a358a7f09525c4440187e10932144c45889930cca02649ce95370a3e14545648f1906d229e253fc8b1302a264a458cac9116229e453f84af150d29fe56488b114f229fc254817302ee152c19c81292472124c507808494ff2b244588a791173603c0bb48b1959215b40bb854b116212a434f834d0eb212a40bb86ff25720dcc373830526ba1c44ace856e9163040456686ff116222e40b9939b022e0d5c19c8971158a00f407282fb03d6098c02c8a7f0a7251ecb83938707ee1274632900c959b05dc5649573150d2a5e1448a970d31160e0e68582934b0d6453f46959b6a0704861468fa2b24584909869b24191a2e347914b22aa1a2c8ab468f934a1a54347915a934b26948a64699a4061a4c34c9210952f1a4434d920893a3274405980bb1cd5274676e80c11b7d11de5418476933330d4ad44949ab4e322a47aca971e01230e7028e2d03b238da20bc41708951f8e3f18fc290df0b3c7cb486985aa406a3eac7d30f190fe61fc87d490bb097412d89de8f6f3e9c80c82351c011dee4cc979e81df03bcb7746cd8e321982301d777169d158e5f091c517fd149629597268a2f1bb437244f7a92a2d1a276c6032fe50e4e24d9152867b0654a76965b26690c6ea7682548543145c18f40cf819e0a82157c3571fd90a863668bbd091e2f620acc159067a0a841ae88f48353124c24c89d082b34bb4674833d1a1a1edc0ac8b1f135a2c9c46c8b7d19ca2b8a0acc7b703522c8438c856311ae26a419e817307260abcb2e8b0311b2431c56f85510242347c422884f24be4c6c3bd831b276a2c3433184f709da056429280991c3d06a63db885d067a06a468688d883530cf424e81a910d221ac0b983932cba26747cd886f134d06a624e87190a962df4b41880525e206a4461817307262b6431e8ce70e521bac56e485d8f6e238c0b983932cba2c2457284931f36339c58d47b799d221743db8c0513f605ccb2e939e8f6f33a419e8d0d10ba1edc4a48acd13f227840b9965d218e2b6ca104acd99ca31042578bd1168d25264a4887f02e60e4a4a4c1730e320cf4507811f063d1ede42e89fd12c6300c0b9965d0726431c5b287b717b921be90c8acd2df12176674886f12920cf45018173055e27fc24e8ce528f2217499993f119ce27d2437c33d1a1a33a462c81a9129205cc4374a05959a4862437c33d05420e341a0942110ba4ccc42b92f110de21ee076814290df21bc1c98ac727e227cc68f808487270a8419e855d141e0e4cb1095392d1214ec29a853f2ede2812437c86f125621ea502d34b1409316619e8d0d03522524c0a8a01137e12747cd8ce713ed281662c92f9245e62424a4ca0519ca0a8419e8173071a339c1a08949095e487498b8b5c92932dac4a48bfe940b)) (q (ReplayFast.packedGroup 6 0xa240db8183031205d420887af0f6e04a43c047b79182254447b47af860e0dac7cf429f853e05da1b3c59f01aa061c01084110f5e048c3db88fb06ce36aa3dbc16d11c203540c495c28f5f23840db891d01aa06243d788fb06d637d23d7c0d50306062409481750f0348647f0948e8657167c06a81b7030e06241a0832b0f02247447d8df5068a2384c0e88888f03061c0c4859f01aa0d0419581b70f0223941a88353118a223c4384781830e062406a834106560d341a5834710da223c460471d90f21c722cdc59b0b3f25844ae81b7121e603c46a459b81aa0ba22c6c183031219c21bdce89191a03b437842e9830e060cb4494a902ed093612694ab02ed06de17481b706fe0e1c0ac8187030a0dec455827e86f70ba40db838702b205dc0c3818319b106de0db815902ee061c0c18774836f0044174815902ee16842ce81830042003c00e858f03120dec0db858d11ba0aa432c88d90c7e463c8df82c7212516361748385030a062450b42e982b205dc0c381890b1a16740c1858f0f020ba42cd859f191e415411592a12c3d1e060ac8177030e060c8658187030605640bb94ab0b1e16743a186588b1b05640bb859d030e060c2c78781295619643a1858c8f030e042c6c15902ee061c0c1818920fe45f487d82c7044624fa174c58d030e0624195815902ee060c0c282a5112e062c838902305d2621c460458d830e0624195815902ee060c86d90550b1a062c15288968b3f166c0c381890656060c1848f9e8b37061c0c1818921b640cc16390e08b1b060c0c494c68adf03fc382922f023512a6a4481768747155c06a816d29890e86008818728dd0e7ea7988be83af356485881d7205105be00880d50742050c075924082ab0cec0bb411fac16047c430402382b205dc0118387070a1eda0a8c34b2c45008e0ac817702de220a00fc275117d00661c28e26802316341d181590022055494e839f1a9e05442b4859b0b3e0064378856f003e2f5c8508821266e12a408b401f82b205dc008859b0046007c2c680190e86196442e8339070e24622b7c58d0b3e0e7c6a786f102b2004494e81510ad2166c08e811b283242843888743266e12a642e83390e4e217a213c54f0dd626321d1c58d0b3e0e7c6a781550de212a40a885692b8e0044011801f0032109c490888b12de238c4ab83490dd60e8c06a9000884f16342cf839f1a9e055437884a902a215a4ae380110046007c00c842701aa155c1d094e51176326494e971d053e5d0443988c7095e239a213c4270f0215bc43995b1118d1e060088023003e0064b0188df28ca254a2b7d06d301e234a213c8d7129a109c48843a38022008c00f80191242238c4ab962312c50e8606a93fe82ab05a40b9815482df0e243e8415582a215a4ae3839f02ea353c0aa816f2b1d05562c6859f073e353c37881510ad2571c01182c104fa0dac2d181510ad204dc09f815482df05442b495c702ea0e7c6a787af07460e840b787470cfe5ab4864809908ea1e0446b894d12c6109e173895e82df05d42c6859f073e353c37881510ad2571c3d780230582004400f801902de19fca1890c913be5c7423a809919b60cecb19878110d505be0a885692b8e0e7c2cd858d0cae05bc21388cb10ee02144a09465126d05be0a885692b8e11d425e816f0add1ebe2c6859f073e353c37881510ad2571c01182c10746166c2ae95dd088e128c32c87af027609240b247af82ea15740a883a3073e111c25187470051168e8b891cb0596464a2b7c56f069e200c98d87af0b4621ca3d7c34f101e1f0c4018c5b02a20e8c1d087af118e238c3c096470132549a2b7c87f11ae24444b18313243a15ba3d7d23912421ebc44f485d82ee06c442e883a931349f438948bf9d8e094612881769133410482782d11e1d21ae46b89631536257a3c0c34f1006497c98d85a304f25d2447145a38022008c00f801910d6580cafc888a8adf1eec401834f11ae5bdc44c451f8dd61112254c0110046168c411866486f33f747f482cb20010d3e62d857485633eb47d582c71f1d094e7dc93e31f9106c6129950302ef0ac41bc84a9067205cc3c0856f02ee147c2ad80ed266223a49c2976d2a560dfc4528a8f15020d3c4cd417786f212a4158817706721e040d8850f0dd64f74547456f86f212a40bb817303625234967979b0a3d0de645f8781150206c44c4851f05620db419f9221101e1f0c37f898f06f20c14b51856e931f58cc15886ff06da5a8c19f4989a6621b9c4c488bf06da0ac40d88177067e152cb8086611006497c6a780ed0ab61e040d88a8102024b3cc0f86ff01de266cbbe898f1582594caf94989917e1e040d8850f0a26147c26080ed1a9e2a0455581010dfe5c4cb728119156e15bc96683fd09260c1466948bf83620bfc45f84e90a1e147c99886e701da0db415881b102ee0cfc2a58129131a26240b4951a931b0d24c0c49898f02266a45fc1b130360bfc3c081772e02203c3e1837306824e744cd48b981da22e245ec0df15a10ac63c081b10562048c0bb854b02d2262490c88050a3e4bc437592e5157d22ce17f88ea899b152c51442b18f0206c44cd8989100a203c2fd92f10f860ac455b8549116605cc25488bd0a3e143c45f84cd074e2aac8e6882b01be606c54096e5154513360d8850f099e133416b9194917f06c428f850f0f02) (q (ReplayFast.packedGroup 6 0xe2419693370c5a0dfc0bb85a10fa91bce3798f228b432a342d045978efa308a196c32d02b205dc2cb837d07121f4a2cbc15924fe0df41c4821d0aba0ce4c51832d0b2e05dc65093c91f82104679284110b810cb60ac927f043a18b49e6862d02b2157419c87270e2213f4281832c8b23164473982cf1ca9164616382d51cc10df6008859702b249fc10e8177001e0df49e697ef0c4e18a431685910ee90df619c87e30b2e0df41ca813b0cf50df610e81590aba1f8c2cb927f02ee0df43ba895b11a205123f1c59702b2087441485c70cb218a4315815902ee235cacf855d0a8604dc3f18fd891af00ac65d8225186d165e0ac8597054a53ca2cbc15924fe165cbf783871d1219ec19c969490e342541148e9c8b2f056410e855910e2138426d8659248a18b42cb4871843a15641c3815902ee3284438888891a35a547444889ae662f9c32c862d129121c6650895b0b2f0e1c1c2828902b205dc7008fa70452165a3bec22518d51d2e81a8c1e8cd7434c8268b23058e0b24171441185ae0b4420845c1a12e15922d0d857204e09fa095c6c120dd040e08183150255115e67b877d039632421e6c4231b162a746458c3919e60904123803319520f3465e44378022428c9b943678022166400797ef01e223121a1cc2718ce08bc64b42e39e1a08946e6421d82e60d0c10e845702b205dc1b3833910d6222415a88710e9608741a182e302e610dc1ca83410b42081418583610f6a37f422c45a182b205dc75a88d1044e08b477b421d86ce05640bb8173043a034222cc4590b410876008833902e621c400781590cd623742e08589043a4a740068f1e8b8321c40ac8339043e002c94e85c111ba05dc1b3866b1d6e0dfc945888906860b8c92280d52f9a235a46ec15902ee0d9c43883390cd63adc1bf928b11120d0c1718173248a0354bfa88d700ee576246bc0cf097a3bb41198e871cd60b7c72d48d5a8a23f1a469c2d11fe90d0e43888d3067205641a148d382e605640bb80d106cd232e46588d1059223fc79148d19e4e38aa465d087044e08b41648e4085c705cc438836706720564a5294a3248a172c005815902ee2314171436782e610dc80c833902b221c4922843702ee0e1c1b385cb294a528c3a7800b118a087c463ceb5118e0b2444f48c58b324abc378489d913a23148b582d123790d9e0b984371fe20d9c0b9843711960b5c78348cb82e659fa462c89d05ae0b248c64367870e0ce4438843702b205dc84188c506ce231c165915d1d2e089488248c7a22a397c11290dc86cf21c40ac921b0672420c3b3837f070e10dc06a926f043e021c46382852c7e3c4c799833f1b5a0d9c05b8eec918f162c2c387270d0a15a452b84fd0fed23160b984371fe1223e4478f8a918305640bb822d0466515c86b48ab8592397a44fd0871e6122767c48f5705963d8a44bc5c12fea4a747c5936b111f0b248c7488ba0b644541178e5e91132364320863f160d22169578c552e9921fe66982d3188921e6a61961490ef5694617459b8b3608d48ae822f0b3521ce3fb8c83184521c621b8022803305640bb801919b121b6848822d1c3521aeb128b490c7e2d2a430cc7b18fa150a42fcf1d0466585242ec54309fa2a1428e480b98d2320461045a193fe19044f2459f8b3e08bc11a915d059e44522cfc59b28260b3c1188e408b373a5c1188e508b1b3bcc4828fd31ece39cc1678e0a8827416484482cb20c91046a80910a86f74344869436782b205dc21b83391de2371411982351da63afc1a1c2a50cd50cfe1a1833f08fa121c5ec43438912125424e8bc8867f2fa42498bca8657233494641b7906652cc82740219e5a08ac78d401d81a2402a007c1b7001e245c00e84130656152c010887117aa2472010d39d25aa0d0406f80ed123a2f7c485401d8dce1bac998890a801f0074007859b06cd007600780df0b3e0cac00e80210e36600c076841111a1008620888c0803b0d9c00781b7067e167c1bd832b003a03b447682e711f5007617f80df0e360d0cc0192e901da2184042400f8b3e0084007801d002e16342d083411016603c208939d2c09093e127817690174e7444445a18656167c0c181890b42202c287885d12a9202e40592dc90bb163455e88888b43152c0c18185031215cca22880f05121f0c1b9830502ca3234373870b25ba07ec44e458d8b420d341a4858c8b4306240c1832b0b3e1684982880b8dce05922d0c80b05fe16322cfc32b10ba167c55e885e8b3f0d9c2cf88f70b370cec0bb837b0b42163c09d80ed0de2061c0c18e2718ba1b042cd47d19c4e31743608fc31f4e08a4700459f86ce06dc183833f06f60cac2cf888511b6218449d87d125d121860c381830ca60a8c127485f8b42060c2c781890de205921b3c5a10306163c0c4836701da1bc466d42918a96054c14884e92889202e2a58021001e007400b8373264e1ef4405895725e2148c962437b836e0cac2b687470b42060c2c7818906f52176442896d0d3e0d341b987d185fe2ab23dbd48311b11e060b2813b1f29167e1a2842b1559166e0c181891f4e3f9c167901a8b1b10444704367830606242c6432b836e1e042cd859f06560d9c53e87b716dd16362c696b48f6f06dc0948917036e03540ba84132432508448588570dd6153caf247af8d8606c23c0c59b0b3e0cac1b3899301aa) (ReplayFast.packedGroup 6 0x5da411c2212e95204e11092928fcb08849e44767844260da3a7c221251d1d1611088cc8ce70884946465f8442615a0cbc221032d197611097fa8cb358e40bb4655ae0605da329d65102ed194611094a28c9b08849e6464bb06a05da30ed82702ed1836b7681768ab35dbc0bb44f584425a62269c2212c3913461109598894b0884ac9445b98a605da229c22129fd109e11094f2884b0884a5243df844249ca1d1c22124dd0e46110874e871b088495643618c9a05da124c24902ed09161228176831f063c0bb435f84424a72123c24702ed090e1218176848309040bb423f847e05da11ec23d02ed08de11b8176847708ec0bb4215842a05da109c21302ed064e1108192833308840cc435b8c9605da156c2ad02ed0a8e151817686af194c0bb43538442197a10fc221043d095612a817686a319540bb4191832205da125c65102ed05ae125817682c7088432c4147828e4d7a04fcc0102c6236404f948d17ea1bac2a7816b16c20d7c4fc8c0306a6048408090532d6505ae04f8339013e058c46c835702e6008c1c841639802027c0ac835102c627e40b9953901da2fd42a786eb0d562d840948a0f17b22b2c1ad416386a2027c0ac817712b2048c0b5836102c6204cb408a0f00862f6432e8acb189a025470b43519802027c19c8b61302a0d421adcc01109a300a1a8d30113f1027e04f8c028677208c1ef409f8e8e027c014411fadce05da04fc35102ee2e6419d8b610e8e0d1c08f8cef19da4e744fc933b11b204048bb86ff26d2156c6a782fb27be03bc927809e823f25641ad811f0cca2fd44a68abc86b72e641a8817706762d844fc836b27d260c437f936725e50d461a8835b2f5627e21adcb9918060d341c6835106b6250c1d183630e8e46a21d1d3e916c10d6e1a8810118061bfc8c1835b2b650e36601835117320c1453286ff2f560404b5195b313f20d6e4988b6086a30e341ad89f917324e74332835104ca0a3c89d438d99aa0d6c91389f886b723645cc8349051e0dd43dd921d1805047e08f8b9918065eac46c82e71801047e601845b06b6047c5b0438186c659b21aec0230e8e051e011835101aa155c9d3817512de11d41ae8ba1173e2e4c375854f0702236427a83552842211c094885710b6051c2fd87e501be134c2688fbb09ca2dd49aa84a517022e2c2129674870305d42ab80d507010d760ba896f0aae03541ae88d907031bfc53b92cf127a05221bfc54f0dd60d3438c861c86bb0bfc07c835d0ce6301a1aec2ff01f2603c2138bfc8047008c0b9811701fe05cc08e8143001e0874196855d028a14fc5a288fa804705cc3a2815902ee03ac076800f00460dfc1c0835906ba2364997838d29465a643b39275248a295c64d8cb50c1a23ec507886b097a033c8ba438d82b232e41c6927f2fdd0e360ac883b02ed008e0b9874502b20e3453f821d065a15741d1832d00450e3607280eb02e60ce40949681029205cc19c838d001e149c294852d262253844ae89330432603416089210df6069a1d1d74b0ece491452b860d2f4d0d461a8939d06c21d1c4c983518746272c1a892ed13f10d461d189cb13fe152c0b98a010e3215642ae845313e653a498e9713137623644ec8351195d114e38c81730dd6600cbcf80df108a4b3ca5b931b11b2114ca10455993fe15b40b9815902ee220410e89e3158e116432e91dd29ee12f4427895726664fc44f944c38ab24d0495486e7162227621d1c4c306da28044b486650e8e0e8c07580e51045130e1b687471326258c4b789f30aae03541b684c329ca4f924b7c0d510f5130e4b784c313fd25be4b192cf13fe037c3a9496d860a062c147822120865d2cbda811892c70db40ba8746902b24fc38845f1a15a583c40a82251e52132c87743998be249e41cc4961871237aa4afc15902ee21e47904011802225c24aec0111349255e0088a048ef300443bc49558022593a051c0110145078600881e0876b00441da48678022219a216c01108590f7e00883de880b0044202495380224b9a099c0110265253600893509293004491b4941802245ba491c0111245215600888548c930044324493f80224d2a49dc0111da924de008937292430044c4841078022041a48ec0112e792466008972e8bff00442ff491780225dea488c01127c124360088a0a877700441dd40f1802203c2420c011108118be008862e92170044a0f490580224be247fc011250d23ee008924091ef004492448f58022492a2d2c0110b49009600880248e672434bd2822b0e6523b62c7972491cf13fc08d48e5839a380a471cc7511c607640ed8d9091c74d34837459b8b3653f2470d2170cf5237e06a8746842308440bb46d58daa41d246ec3dd0c2d21a619d8e2702ed041619680d50e8e04121e6d75f16e62e242408b98820b3234376925d255e55ac2ad800f11ba0cecbb692790dfe041438983cd10d24ac21e6c011098245bc2ec85db0a660f3246ec88902ed23463a38c8c90d3337c64582d3189517c643488d105a617c2468cff505b23e5a1ccc8d107322c72468ceff1e020b1c77c486991ea3c223f1c5c326051c9e3938cde8fab1d1c74447d38fa631c466e82cf197d1f4e3e98c6d19091f4e16382d5198d13566e984d52fdd1df666f8c8b058e332a393cc8b05aa33d22d0d08b05aa483a1becff710d23e9a196c15906fa)))) (q (q (ReplayFast.packedGroup 6 0xc1488f40c7860e3352011c1d30046055408086ff247e0db406a81570e8e246c063812b14ae064a095cb2314723c42063c91b0046055406380d5060a29a4533812b069a1c6416a88a282570c14011815503a6031c37f810101aa29a4533812b06fe298426080ed1a9e156c47493df01de30fc0d3d2cd034d04ae38c834d0046074c16b812b0bca0dd20abc02302aa074c08086ff14e248fc9ae93690b7a253428e898d02ae037c16992cf02323234645813f03de5cc4077876482af074c0119183018e035401181d302aa040437f8a7126d225340ab82f7013e4d745348a670c7e0dfc53080ed020a3e2a17bd35d26d216f428e81010dfe29c447e82f7001e0354a1992ef14d2299c5278719116e29840768d4f0ab6145c0778c4b12a64ec24c6d06f21d608a473a4157860a5d8a063c1d30046031c095c28902aa040437f923f146e04ec08c8a330cd62c8c18a836f02ad031e011815503a604041b686b70dfe263491f80c71472298c09d8119309e3c44538830503d604ac5364a71afe20be2531d39b309e389a51cc6c10d7a4da2095c155061a28e4182818b02563c4251cc63114b5031e01181d306da263437f8101247e1adc0aa8a37061a04ec08c8a33209a2c8c66c8315060a1dd435382832a3202640638a5a946f1bfc9cd8c5d146700fc52b835e931b055408080d50dfe1d1c9ae96a306c611840cb91772ca603b4b89833f097254a248dc1d32306008a0e9c15303a6008c06a8b1f02aa2c84b64871902a60a44451c5e52e2d0a4606a86e70dd64cc458a41d3804605540a98291164e0d340e944c3a4424c8cc23429185220d340118153025205543188b09061a130ca8e8a5e8987054c148834d004605543188b090aba0c3409492f727850a462a5802302a604a40aa800f052223640e986312ba618645848b130a1e0eec58d41d38d3e5c5a011c1d302a60db466a802316d62b942a5810109862d7c99880ed0ab64c740778137114628e419e8305052a13bc48d87c116d24ccc151873f209a180c5a648a3a6621b9c6a780ed03765b94bdd93b10a26026c33087171341130e0118b6b03a6054c57286ff020220c437593c324421c5c06f8803101e4b3c3e1813f026e5df45ab84ef14725eecad9844508be4c845a6402386da33540e98153069a261c34f830506ea130c451906d260a2b7451986e70dfe0a6c38886110045228e0a981d306da33544c3830509860d3434f837505122b8c51b8b5d02021bfc45a95b316ce18442279813153d130e1a6869f06ea4cc40768d4f0ab61b9c9828ae3146e0404b72964b053603bc9d88b550caa130a40fca37278628ca0e9c15301aa2b7c5b18b6503a64b3c98e80df06fe2d620e9c15301aa2b7c5b1836d2d721bfc5b2966503a63354080814f001e04fc09d81190bca0dcc1ba830505120a6c51a809f2dca56cc0d586112f4207ec227823d14ae1b7c93c9813218a006c23d82810caa02ba2f2c7bb0f7a497c98d92f12596228a0e9c0d503a5148e95985c506a5074e37386eb0bc9054e0a9815505fe035429181d3130e603c5b1452382a6055406a852316ca4c04602452382a6055417f80f906924af499392bf16d62d7c28c963b1319054e0a98349051e4fd43dd925f2e9202643e09333227e148c28c869f01f20bfca418a63103e29c45528bc5180e48f4a4b96c494e32ecc5f98631106229c45e74aa5abfe4f1439f8baa82a72a9407c834901aa054cc07809f051e4fd489f87bb0f7a148492f87d92e92026404e8bed278a57fc5ee8d3717812a9e86981b705a20b3c7874aa588aa03546024aa3ab364e6a54bc5c9285214749664917801e245c66a46fd8b0e1bf2506c34514192a3e151800f04825e0c4234a8d8a9e4ae2462c8c5043d2a261d1844c950f4efc32f8714950b404cbf380b11c952a062e5870b040200fc1af4a7f8b8e272a49dc01512760af234cce3d22ba08b4728468b8d162a5c34b869894f724fc92c4a778c221b422f5c5eb0b4929ce89091250d5e35a2532ce631bc60b4474e4a299e92446c1689162942f084c0474a0bae660d4a503cb8d0dd62e1a4ffd0371c26089482449f9874a27ce97095a08633048c5074147a4421bacb6d40238046051c04f40238986008cbd589f2804727e40b98023063127e65fd856d17261d1cbec935c898715b4a46874701da353c08084c3173e4da49678169023227fca8a83ff061a2f0c4fc8b66898715b4a46874726621b9c076948d1a9e04049b492cf02d20464a8a87192f3e130c3ac830d27c928161d187f694034cbc0d0935c829b199405080a7120a05324fcc499123d08861108efa93bf088475b48978442225a4e5c221183523b6110903c886f08844764177886e05da1cfc221073d0cae110832a9113088444443c1878205da18dc31b02ed1de63bc8176866f0cdc0bb49bb982205da4d2c221285905660ac817692d725ac0bb499b84425cb24cac2211aa9263e110959692e3088493f48e9844223a2104c2210411085e10b81768837088420d496fa7ce05da3b8c77102ed25264a48176928325040bb4969844249524b1c2211e9d2576803817692b30884bfa49578442420a4a6c221204d250e1108f32926f088484e49318442407a466c22130f5220611093368b5708842d5486b844261a242dc2212d15137e11084de909b08849b14847926e) (ReplayFast.packedGroup 6 0x54c0f7800702c211d431d800f06b60d5c12589e50352051c92883cf010a51fc53d80fb12a9054e249815901aa125404f847d03de18ec1028beb02a62fb42a897ed108a214498d87c32bf22c349f584ef14b9081610281ef000e058423a863b001e03549289441079e48ec052853713f627f42a897ed108a4c6c4a4860f23824e1c20495f9008221044d4420583de001c06a8493091e11f44eb8b17175907be06a8159040a07bc13dc4932b6d07be102815901aa05840f78475001e124c307847d17124944a2083cf2476029429b89c902aa2cc44a491c1270e10245ce8041108212bc577420582b203540b081ef06ae11d431d800f17062dfc2a585ef090e2dec9289441247602ac052840d138605540a38b2b010a5e5448e84e309d507be0d18b39040a07bca78849d170107be0f78a6a840b027c5bf94f103dd05860b0867f02b2081446f868308ea0924007827b082a25042ae844705f65eb4003830b06220514091836d893a12644ec43118aba1054022942f01d225541e083d708d90c2e0ac81610cfe091c00786831282157426288df026e04ec99086e30dba29940608a2885f713142ae800f247a0ecc05588fb26421b8c36e8e8884f719fca9680d511be11d442480ce840b08140ac816104f60bde58b80f684f705640b080d50cfe055446f86830cc618ec007894104f62e6c5ce8b312d9a0bdc4e496b9095e1cec577885725e21cac49586e71722232426c92b518390bdea3b8b3884f719fc46f8b17000e198c06a89fb137227f4b3283470e76215c978892b096a27c2102c1610cfe03540d1c493092a027a0b0c6630c7605640d1815502c2124c3ef848709262f345e78b430a961c6413d416182aa068c1028663048e18ec06a8159013e1a94353816108fa2e245f58b5117da1544b32827b868e4b6a0b0c47501aa03dc5ee8b4716fe0d1c0b0949f0cc9081631386872cf61a120d1c35701aa0564331863b0346027c0aa81d32cd2152c39788452636121c5c58b532f5e2fc20d1c62706ae1a1406a81590e8e0904102827b0bc6178400781a302465f0424684c1009210b2148c0d51302001c5214205893a05649ce818083df12742448b8883a7121c5f741a3893a0606244815282e303541e6800702e2027c4ec847f13d505c606a817102a612044eb4171892e12144e9415381aa27a40038b8881ef03544f0800716fd03d618e8930811f43dc0038458804743948da822d1cd9001e07a8007004604841a2815301ee05c4011830706da054c04780f526621bb4377976d01da33540038345029e003c15190c506d62c9c48f898708ea0c145548a2b049229da0b8c0f5011e054c00380231632151c9348b2681ef23cc46c40f580460c1c1b681570202023c00380d501ea4c7408b80f7140205c43a340f78046040407a811701d6039409c931d02ae1bfc0478007234e5e8c17c81e104d609dcbe080f682e3037c37f830705660684c18844f272a4ff4900856281eb008c183836d02ae1bfc080813f027603d40c097a302e21dac7f7844e8303008c183836d19aa023c00383450566117cc1895d317e619549c38be12ffe2f1c9748bff0ac60b5c222417186da008c1838cd501ea0a8c09d86ff0202023c003800f234e5e8c17c816504d606cc1278357108e1bb407bcc5b24d24edc76d40f5827604fc0ab8cd5020203543a3935d26d23fbc64680f501ed04ae16b910c81e723547f8408f800e008c09083450e36152ca71400782a6001c06a808f26622c5458f854f0522008c0b88b20811f001c011815301aa023c04f93c11641023e003802302420d141838153029e0db406a8b2106d6023c095813b023203cc95f983127d20b2469380bd1bb104ae04780d502a6001c5909761023a2c5406f837f163d023e1b6800700460c1c66a802301aa054c590872106da053c183836b0dce04841a2800f163e4fa4c188a0d176e13c4144829514de0b2442287b306fe1cac1888b150c76081437686ef049e079c8674007804604841a2830706da035437f810102ae001c159808f0dce0684967813f02561c4cc188cd50e8e301438d96b3061e15443da8bdd25861954ad7849e82570db407a8cd501ef49e4006801510423fbc2de81a10dbe003c981946d020a54541278603042a242a07ac5bd03421b7c0fb8b4f07fe51b2047c6ff06da0354387874706da04ac37f870f0e22020c0ab8fef000e008c159834501aa184441786c7049e081418587b30f7a60c41b9830514d1020e35c88de800f04ac0ab81010dfe0db406a82f904d6097c003870f0e223fbc1bd824f0d721d1a003c15702560db40808023060e1bfcad982f904d6016412f827703a6003c06a86e70ed6001c09d813901da2414be09617011e14c420681a319aa093c31d808307f2299a041c023086a13e4395400782560db408080230dfe56cc0ab876b0dce0be412f81b304d604841a2800f01aa19ac826824f265219d431d83570e36211c37684351aba1cc401b884524be1ec43dc92eb03020c441ce8625010603dc07a800683a7003c26385370a76023c48289ef0cd605946e9824e82af0404551412b80460c1c8d3845f02021bfc17d8345035604ac9ae936914025cc408c855b01de33bc3b2412b82560db446f412b82021bfc17d81ab06da008c1838cd5234e0acc1518023068a0354c188a69052a)) (q (ReplayFast.packedGroup 6 0xfc0cb88c7111e2a04136849705923d0c69580b71d41125e6c09115016e3b62247c8ab1bbd11fe23f80f30ca200fc0058197084a2bec0bc84b50402125c24744b5884a1944079826f032e07a40bc803f1bd2172c0c186e709da06ac10d85a50dda18ec06a833913121d1c3688475023a4b54be384b509b2136c5798aef133e19141868ae889b7035400389a7135241b44d644d995ea001c4d744b58672035417f84b5173a2e8c4e78645061a2e1225ac0d50df212d45c889c7172a19a4a2644b581aa127c5468b9b139a151c91c449f908a213c90e9333244227220bcc17919a911fe31d80f3084a172c46584250dbe37a423f44978e16230473182c91bc5123e3288197007e080431d8de901aa109408e8169027e184430a97a7011d12362d48fa888ff4abcc08446f9c7e089c74c40f388de125c1c480f282f319440058de9084a172c19c88c481e705e4079446f8ca205e475a8877091e11bc0cb81bb007e37a406a8425092e33543a386870c224abc100847f04de09b421180f3027e26ac99f848d224e363405e8e6e892f05e428d448f985a32b466b448d9bd2123489082331cd11236322842f1a5a0a3c22c447f94e611fc1198d031cd21abc736447f9b1a46ac35791b482f311bc0cb81bb0ca200fc0058de9084a374c240868706ce1f9423f86dd11da1afc35c84232642046453980fd02f227421b3cde90ca2002c00485cb06cd122613a84be890b404c5f24481952225c426d97ee86cf15741b3835288df37a4297853f01b611bc4ad87e511da25c422386bf122511fe3f286db2866065a237c13701e511662128dd108b21b7c72082c91c8511663f2855b302111063738ef705ae255c6e8442188421e0466d4435886a0b541638cc8886b321c1658c6e867f164419f440d99b6059409d8421081a108466d816502763e92210ccdb02ca04ec16a82c71fc910361658f9487f3336c0b2813b04090f5e63c8cc1058e33421e8caa91ebd0f36b9b876b02310e766d7949131250e665228ff686ff0dfc1cc9127222a0b247a1439987320e741648f450d123d021ced1250d1244a21ccd1170d12444a1bfc37f0d1a1a5c7c29189059246da1bfd66b06fe0b247c186911f0d0dfe8c3869123150dee8bf8f79059246a21bac5cb17ad0db608489348623421418891fa867f38241658e1a862343042f98e8a861702ec05a8cfe85ef02e454242efafce030c5d442cd8a4e1432124c89904923cdc1678f4684930b3486a4241a07e3cd416c9108840b3fd44378fda830303ac482922f124103663709694813f04e4120406581b201941ab809f049205640aa813b03023f340d08204830301941ab815501b20d8404f824902b210e446f8181040a3a220c0c8df1ba606843be8180840b04e422f96950dc6237c393810504090366032835702b2237c06c4241824a04dc1cc4105888249b206cc06506a2092406c843f0882041433d81778dbe51b2082c439088210fc0a996a51ba651b436e8543026e3c2a06cc09f049254a2055c31506d5019608280ab0496003c032824126061b7c0bb8847218a252435c80d903425db42ad81b307a25ffa06cc0ab020a09040bb86bf001e092c4a486df218a211c981809f04920c543b88a8f0bd2485c16080d924b2091e43f8c7c84830414055809f04920bdc35f86a705f6035c12082c3242e0c54547424180ca090412380ab05ee1a9c124809f0d7e0bec08281592b46055417742fb85f63c6c84482d720c90bee17d8f7f05aa3d8217dc2d305b246c2177d589001e035c01e82ef00490bde03281050156027c1208249048e003c33d8727040a035c01e86a92b1200940aa969505df1b8c262932f0fee022414182ef0501019608280ab013e092403286bb0d7205dc102c5a1236505de00786df02ed019608280ab04960924123800f0406081435f86a712921c446e993030dbe211c03281a12eda49e495781b3001a0f449d840658156003c4238105062a1dc4547944900ca06d490b82c108120364ba685272d610816055800f12921c4a082c0ab0492041435f8c8d0156041435f86bb049603b45eb41ef84fa34d20b0ccc3058e334a055c0ab03de041604f824902c23f32055c2f7310618ac102966303de092406a84b91e2602ac052800f120a041217bc205048e090417b82830142056446f815926d20bea17bd66303de092417b810485f705541b5410582ca0414bf742f7801e035407280eb12aa12e20a9c71d20be054c8c8420583de09240ac952d0b8603543ea41ef82aa09240ac88df2cc65a5433d85c3020a4c0a050c169001e199405380a101fa241408b41d3a2d2419416791b08303323474496790fed058609d953482bf422c90782d91f01054e16c8f5a820f3f3c6fb80b31d61027e06a815903de054c0af809f01ee2f6c0aa8b4705ee2f2419f848306b62e9c33280a701421084083808512562114bd5931b17ba57e458141078ad6048c00784c128fe24746c581070dba268c423409f82be07bc003816101aa05641ab809f093606a40c094f113ad06a6007855d0299057e0a981ef02be18ec24e848703520d5c5d781d3028e5c4c5f141a9890e126412482470c762e940aa8bcd16861c6cbdf885120ae1f0c2778a5482bf058423a81a9015a11bc238853f0a1205a40af41a983de001c0b081a906da53c456341a98ad2) (q (ReplayFast.packedGroup 6 0x3b46a79761286e50e402094532885042637f81010a8e143c91088050bf6568454a84ce815304240b480a9259e04b448243a19bd2090a1c6c02b18620894658438383e61c4a157c15915220aa4157838306720564316835312c6171c1d188ed0e3e0fe43e98165086a51d43fb4383855e18b40ac88ed15220d4c2e385c328221c7465b42af87060f0c397816b0742056421296b7055e38bc86d8745059243821c1c3c30e5e05ac1d08159084a5adc15783831cae375c1648e64855f05641c882af07190e0e1e181590e5e05ac1d0842502865adc112913b07063fb41c890a48743056439783c307421cbc1e18159215a05ac3b3941b0be2021404a8e6505ae375a1e1c72f02b20ce447683c30b8e328405b835f001a0b0c208c4111e4a170426a822522320b2489544d58822167473943c382b21cbc1e181b70b2e135428b82d90de5145e0ac87711e1913563978159027631721e1c1590e5e0d0c4768517078604e426a459782b21e04112859711da0ce439781b70f1a434cb4a82c31e1e003416b89948f1b1cbc0ac8781044a0acc553813b30cd1e062cb81590e5e0d0c476833918421e040a081392d2a4acc28b833e8f031cbc703815907863734419877185ae2c8a2cbc15911da0ce439782290446165c1e188af05b239422cbcc290686050409c96952566434c28b82cf1ca10d0e1a185970452088c61543c382b223b4bf7855b0a2e170c19c821d0e5e51b43b893830cd6514c161800d07851dc62ad833902b2628c33547459e52089479d459d882215941648e608b2316741a9433f867e1644705473b9912322c2a1440d996e035c66d4205881a0812398d0f1125244c2397c15905522a42393c3870dc205aa38ed85519b51b8637087018e860cb2370c38702b225841264697909e4ccca734673996a2412337d80d120913fe8cd822d1cc9138e2718710871703ac0a14387854a0e2c1c3815909fe19bc27f838b070e19cc27f82a902b21a5c36dc62d02c51a5e1c583870f1a056227fc69709fd1abe8cd81cd21751a5e152838b070e056441181428d1b010c0a144ff87160e1c905815886ff13fc27d84c706fd00860108f7c8d07050c507803d11f519d64538dc08cdf19bc0a146738b864d5a278c55d09e119be2e38043033119763d7816a8c8718b42e383528c7f36fc68180b91cd518967c88193001a36a2301c7cf127d17fe1cf816a8be71b2435d825488f311e49c545e98c1e15a41e784a725ea259c0888a7a8bc31bbc99845d1869a48743dd96f687ab18f430d8643105a19ba1dac9670982594c1ea8701076a17fc92d45a18a926102047c21d011d166600788148ac715a44c543818ba205aa085c10b0701006600c81b082df05d40b7432b865601922a9c74500c90cd63718334842f0d6c10b43c193be08f2052c0a5078114f666c824e8a37193403245178ce6019227cc65d02b105aea54816a89e323ec0a444ed83121b7c2d244eb801e20fa271c5031245095641d8254891f0a8c0d5848f219e211c0c8824c890312040b544b58a5a436224bca0d176e60c44228c60891f164c2c382a727a11216a5484818d8206c223fc12907750eae03893ed00490e8645f84f529510dfe033802486cf345468180b51b110cd61949474861727447218ecf016a448a177c553278d041e02a83a08177041c05d8db701823aa205dc0bb2fa1012e177804b092e0c2c68942f785de351c18584851a250bbe17b82ee862f3f247cc8df085bf16ec1a942778756478a0bcce671b0e02fc8d1417790b608fa079c6230102083a05bc4250b9619440cb8de9007e11fc28e80b7312a604436e827702f203cc6958c0902ee138a0bcc1bb1e86120447686870c22108c19a40f3884a065c6f4847f312a604cc08827706ce16640798651007e123c32688c702f20c5c7bb928b05be2364278820104de0dfa247d8953022604c23f80f3084a123c21184ec891f065c308868704ee11fc0dd8de9084a123c7bd86af1f05123e0cb86110d0e09dcc4a98110dba02dc2e5851d037637a4212848f0d5e310c6ed822502ee3caa247c277312a604436e80b70b96147421284b5188e05da1b3c1bb1eae3d4424088ed0d0e184421186af1ea909dec4a98110b32604c23f80f3032e37a421282c904ee0d9c275864d091d13c6385889689d710940cb8de908fe6254c09981101e60b2413b836709d613b6476848f817a123a275c19701e618446f4989530260b2413b81bb09d50d9e0dd9115221e120447686870c22108c357911284ef6254c098651007e359c05b85cb0a3a11fc328803f302660446c08c131a021b741128d5f02ef256c1b38542816f03cc0cb81bb0ca200fc0138de9084a172c29581770fca02dc24088ed0c22108c21c820104ee0b242758d291ace35fc6bd8d01111a08946c1826f1abd13ae16484230d0e13ac88986af221d13ae3438423017a39743578e5884ef065c328803f084a37a405b84810c22080429587e511da10e42118687037609dc369826f066a12d427186af1e5608946ed44e39a42089467c44b59e5e08946ee43359e82348c3578f3c84ef37a4328803f032e02dc29587e511da10e421284810c2208042e581770a7e14f43a18cd509c60cd413b84b489c709b425ac4971ba23cfc05f8d22892f1214809804a816f14ac2e584251bd205dc23f80f30ca2) (ReplayFast.packedGroup 6 0x3d413d825704c6097c02c81b30266108c04a874b1c2a373446182d71c360cac0018e16826704fc09b8111309e003c51c93690dfe113c8d38999115238c436586e70dbe33540988133170a2e0c39a80f70cc2144c2878b6d010a01d4442413388925f041d593ed026650a213dc6ff14e233520e6c8e51c2903d600e811104c2099482e401d854e0aa41518019004203d400e81cd0602062c06a827b0d9629f40ab899f15de0ac438893bf018e0b8607980c915d10ac6285959b283109ee4c48713027650620e6c6c1084e238a00ec0f50552006406a82a7039a007436086c304f604ec4c4427b94864b4c9a28a3a839b0a9c154801900420a8c12c8257039a269415841cd854e0aa400c80d5148604ec53e89770192078c170401d854e0aa400c801d0cc619fc53e827a803b0aa400c82a701aa290c1518687039a03445808dfb202a188c2b086cb067e00741308487005a3eba0e6c2a70552006406a813b027e0734365836705c3290c52382e104550d9e521848703c64e2451f42e18dce1bac5098a40839b0a9c1518a870e6503d601082a900320a8c15386c70d7a1b2440982e1039a0d9c07a833f04b20ac6158831d19a90ac617982b1114a0b9450e40f58e6603545218a7d027625dc06481e32a62055c07a436784ae1cca19fc01d01a22c0405c8eb285c30b8415182a70d921af40ab818b1026562c07f959b018d0b8615382a310261b1c22b402194fa008213dc0d5148625dc22e8a3e81e702542498e12804309ec07980210552006406a82a3054e0b840c5833f1722271c5ca906f0d82031c0648085012a124c3228e90867f008400c80d505460aa41b38b9b173a0e8436084d5093e0cfc57743a180320aa415182a7004203ccbb182e086cf0a8c15482a70032008407982e1031641bc15182a90032008413d86c106462e8c4e6946515e60cfe4998f108647143c2a38573100a4bc42fd86eb028e135432295a127b62e12170c0d514862924520850f148e1bac366427b854603cc13d818b0d96008483742dba11a40ac0e78d4c84f7006415482a7148209ec3758a4684f70aa400c82a701aa290c23a822a81e70a9c15482a30032008407986c90d964cc437786c319aa1c4c0078f11043624fa079c0d501e64cc4373827b0456290a13dc18b20c908ae524877b148d03ce66a8129045603cc6a7422b801e035413d8221077617bc07b422195065f52079c0d5075e078c0c580f283c71dbc52140f38ab64fcc1d78cd5025213040078f9718e617a429183231e2100be8c782d11f15008e4e784d5138d008615182a70326162c213865f00320aa4011825904b6095ca2d82f301aa137c0178a41148628745248977263e291a00cc02100320c14151818b01e641ba0e6c25b0e6503ce151801900420c140c586cb0d82382c8328f1104b602d475d40c79c4e37947ce825b016a3a92010c2a70546623c1ef865f0042006400384df14fa13bc3e093332e22488439f89d52ef2021201cc00713ee5d1c277402f8cbe623c54386cb19d60d9c05f863e804329f406a800713fa0aa41518cd5000e035453e8019060a0a8c0c5828913f62a6c27789a90f7a0d8c3d492f109aa27c499886e705b60acc8d3401980320a9c1548a7d0521006600c8265273a00641328261000e0a9c144802f000e020440787c3233a419c4b94019800e0a8c1538289007219940408805101e4bc43e1919d2c5625cc0ab8a391266613c3998e270d6a1b2c09d89830032008416b979e81031cfc910971112f625fcb89897880731994003802f854e261200cc2a7000e121c249866512f651844be4005839a078c69d4003800633140d88005070a0342002c003198a08ac01180191c06098c45480050362187c1308db901023354183820f0f461ffc7278e1304421cca00cc005003208ac66281b10baa07342d4802f1b7209949848e0f0d0e0b9494a87990ffa160a017c5d5039a187c0174005807208ac66281eb1c0617540dd861f0b52160c3ca88171b721e4494880c7314e4a5400282dd05c2083c32d8f4a818f0154007886d067e0b5c6e6803d01ae009403d92910f224a5410782dd060e4cba01cc22b198a07ac70185d5037606c430f8689003222a41348db9005f020493087932546031c1074003844e187c0bf85a9004600bcc2784591bd2623c4a18ef71c921a640dd8e21073611042ea8307062a391c17292950f261e6495187c90b0a1ff410786e90b06000c32083ac805f556c45f40239e22008c75a802f00722c3cc278e65045a438201cc02f07423ad478884ff007208b484c826101623b2201cce231c5a07940cb882303263e447398dd50b160034168803904c239543e382631b7e0b0c9488e71060e03ca27fc02f0eba0e8675a8f1109fe08b487183a121c113fe75a8f111cd238b41d084fe805f3ad478890e71cde05fc8cd984f07422c3c8d583e50b5a18cc8de93bf084a07947b190af009e1f143c9937f0f9203840174633a3360e848d585ad0dce18cc41181931f223d8c44e858b001a00e416186250f8e0c1c16e879125223edc857826104c63b7c07991ba8c670f940dd81e5215e17542fb88190f9202549a345f184ba06c22e0cab315d5167633896b48b2f07dc38945179fde1c4a26ac6eb1519133e29d922f11f510d608083b522910fe631986ce8787087c335412d82e6))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc0aa845f06da1d1c2ed850d0c22183c0cd889b0012059c1ed41b7810625640db424981fa5d3a118c615252d089e1208f388447088c82641d3844e15920afc6b90659042e06a84bd019e074a06dc59505ae0b2c7a9402f85124044017846f1d0a02dc74e80db06be162ca2d8e63059639d2017c289046608948f89107016e4854085804326d600ba085c23323e20a2405b9215044a441c1af858b28b6463c16591be81b7010c9b58a64818f4e741a085470a1e4d0ca668b34811f003c0128daf0dfe042a01bc08f006e057c06380db0276088e111966710ca416c11982c92c29088e11782311cde0b1c44540db8446057c01b808f01aa036c36f8239043a3364935831d0746258c2ae844b0de20cd44d094de818f023c01b815f0492031c11cccd5063a3362063c2490446057c01b808f043a0e2436f80db19b204ec09f83390472257c15382d318d6031a124c15f011e04ec82642238446057c01b808f1de6336409d8248844704ec0af8037011e088c66c824982be0c748188cd48447166c2cf905b05a2217a0afc037011e088c10e815f0491090612082d705924462120cf4705963cda0afcde9016e04ec1208eb502be1a6416b90871e4509260478037044609241c4846f1ca50926111821d1bd200dc12042278492089c730424985ae0b4472a4241867204fc5444223811e02dc01b8cd5027606dc18e822301aa1d1c5324227859239ca111c08f19aa04ec01b81b7044608cc18e80d50e8e114a111ccd5011e00dc09d80b7036e0c7444e41b7816e088c34c8227036e227c16b9126836f02dc1118699045a06dc7914227816e088c34c81b71ba1088e05b815f0446421c11381b71d2d088e05b815f1c7a373c0dbc2d71d69057e1128233062900de047832d006e04fc41485c719aa04a406a874711ae567c4b440379522108c0478cd5025204ec09f815f04820a8c0db802b109a25a42d385c509c209241908105006e088c3b88f0e84470b644574037827600dc117822305b2373a01bc13b006e023c4ff80c11b9a384470a84cb07c20ea434d87cd1726207414585f8849306dc12490d3059e0b4417142a399aa04ec0478129027e057c18e81648483335406a83430e8e0c74b52415f95220a9c2e1851b12d218b41a1408f870a04ec09f808f067e0a8c0af85530a35057e1c2813f0276023c0b4833f05462a4466a812901aa1d1c0a9831d0642090443883670a6e10e420a896902be21240b843678a861cec16c8c488547335409485310a66563439d8c4b05460b6467a433f811e25c45488385027e3354094800f0b8e197c3f284e2811f05a4047838519aa04ec06a833f063a0062047cde92ab6197c09f813b01aa023a19fc7470e65023e04797c72f4d023e1c2813f027603541b3874701ee2a440478cd51f160df45c18147010a23a419f437d9522023c7c5800713c627940a38085142623a4373909305a61e0a1b3c367070a237a1b3ca91011e5b5219fd0930e660c742af4315a20a0c54798813b1bf50c5616b90e6810f021c29e42e1816e22fa154c80b10e509ee25e827a854f14dc28e8dd32f390a8e2e1897111121bc213dc0cf201d00ae0158a1904460894610425980164c22126c00f0dda1bbc53d83d90b4908ae87c82291d0505d60c18187049903662ab8175001e4d7c06a856729ca05244c9814302de14ec093856f03021bfc06c88bb04fa168a0f1ce27053d07360f3957e833b2554b2c802482670e2c278401981aa2342005c2a7054603d4213800b126604cc151801921bd04ce15382a301ea006409986cb0f120f7c22486870326065cc478f911046137c2c5819d001a43f40e682c3078d04ce07a801905460a9c005882306c65adc7f6411596f602744e140f58546006407a86c1022a1b0c742846523c5045612d951081eb00640d88933001729f400540219046623c08a400b804204cc2e382a70546078c2c48019055218947c88823001603d4b5b929e8267008400c813304ae06c42e1822a8267008400c82a30456170c0d8825d04b604ca115c0210032162c2068b5a833b47bc8eb8e83033a43e207ac21f01e9078e12c801905460aa415381e306d6189441184b51176052a0f1c4852a2103d61b580f4839b073405f8d94839b02fc2148d9f1a4a132c042418d84b606c2010c2a70546064c010801903620a9c15181930042006412e825b04ae04ce3108687038a1b2c36385b10b6602d47128e81031a39fa07ac27d124d031e1d187f08043031c0c3862d0d7a1b043e78020818f1b0400c82a3054e109ca884021927e1c4a00ec34b0692261200cc2a3003a613c001801903163e9c001801d309e0a8c36586c1018d006600c82a9054e0a2415180d50042007403480f5147a290c001984f19aa04cc36586c1018e0b54169822b105612645209713147504ce1cc952b06fa0c540769177292103d6521809501e7124c0794003803a01a4154801901aa0a8c15382890006290c53e89770192078c51e809501e7032c3b988090e7d000e15482a300420074c27801901aa062c18080030d9229f40798aef05c2267a079c2a3003a613c00186bd0d8e24cc39940038552006406a80210602000c57782a30316007415381110276613c53e899f01922ba404a80f318421d2c0e686cb11de55fa001c0210546062c00e82a9022204ecc27801914fa) (ReplayFast.packedGroup 6 0x2e440768116815303545ce8719089e1bfc0ab92cf263a037c5c89729116e13542738b73108a61f498d876b276a0d04b5c91a7247e1f8c005853c8147008c06380d5024605a49ce938506822e44375854f173a4ae4422931b28424fe45774023818e003c04180d50a96028c0118169273a4e141a08669020603e498780a92d9a088434b872c81f34e741a093850a9603e41238b7925f62b9a123c4992a4a111440285fb25e20adcbcf80df05b22e1207cc6690a9603e2081c6690a961b9c375844f01f32e5c5768b710e321be442940238146031c2a580d50e8e040c01193310dce03e44e089cf09325fe4a9240f98a96003c15e824715ea2de45c280f90d5620e459b847f171d091e38c82e30cc2144c57340238a9619a401182470dd62bb4a758b96848f5c0440292f10bf6200c15e86612f3e5b34bbe8b97170a05540948b8f2b4215741d289168207028c06380830202113c37f81570dce040c3348023059e198438c96cd172e2e140aa830d247e03440a340239382008c24c87e72a49040e076855b2ffe4c7406489c1139e144c36640a3818e003c04180d505a2028c081899f0202113c37f815700ea01dcb2d874705f603b42ad8d4f2e260ed444289451386292c1234103a70a028c063808301aa1d1c08182b5303e2bb457a978509a90ad60b4938527f62bb47cd8ad6820719949ce800f08ea124c243810319aa01943ad41038246607c5748aeb0aba2442051c2d1018e152c007808301aa1d1c185812302d24e7407e9385068261f415a8493090e0bac38c942110ae4bc439684d5140e021432a80a319aa039408142eb801e2e145c7855d0caa244466a42b5a73a0d040b482b510064c6ca108b971f36489c59b42b58a964fc42b88b97148213a42739421060221643d682eb056a4d0c597430b8a96273c17d93311a9e5c4c37383a513864ae42498845109e4c6c3ee936d274a05544d842fb938e008c375884f26661fcc9f895a1090e0e9492d89c485b305a49c842d1818e0b4416c82fb06164cc437382bd05c62e12185cb97010a124c0af42fb8dd6519415e8b8485b3031c980971311be0b6459b9465165d0b66256855d001e0554094891105b20b8c5cb81470c760c8a171c54b25720d543ac42d98dd6281cc008b9685a30b4416c884f266648841718ae92e262bb2171c0c70a96213c999857501060404227815700ea01dcb2d82e3093a0d72171c6ff0a96213c999857508ea15cc27388452636020c24382e319aa5b34032800b0a7a1b4413a86630ac61cdc5c742e382aa48fc12c8cd906863174064832a85b30b44063854b01060b64080844f0dfe055c373807500ee5e7c972872b2cb618ec59b8155247e096466c42d9818e2ba4b898aed09aa2bd2168c0c70a960b3c39f880525e20b4432281550c0e2bd2168c72b028e1b9cbc842cf818e020c22786e7057b152c249873f100a4bc4a6b979f25ca055459b40c7810603545cd80c7139a0af43a38ba305a22ddc16c8af3259e0b3c06481551706329459a42d9a8ca057c5ca84932e262e0a167c0d51736113c96781572dca1dac0648a4704b20b3a168cba301aa2e6c24c952302be200c5798bb70202113c9678157166a54643b580c902aa000c52382cf9706062c14680951c0d0af606a80ed172a037c0638083174627345cd946510562bcc154c6e7089d031e0b480c705524b3a063d385172a19940b480d517362bcc5d186f9015a031c2438b8c8553003c0a0814c85433f6c4698f0084830c741e0412b8256405a0e9cd75000e05e6ab2897482cb03f41e6415fa472146415040db8ad655bc1b583d6813f09f41b583d081071c2c06a815f0e8e184404f8083027603ac0cd82048107020c06a815f0e8e1b1406d8155013e059496a8fef02ae09f41b5817881b7027c0af82bd055203543a386c50c22066c021824103a6030406d42bd8106027c121870b0553089c0b242318382363a085c0d51a125e9c08580cf08420b1c209422782760812085c0d52f4e042a041c09f0106197c05b895903a610441138233113a1ae4414408382be020c118428b825215744a9423182be035414582a882bf027c0ac838702be08c40af83870712056404f80b712b222740e9823304823f1a154c09f04631c2c2c6409f8e16027c0ac8339070e057c11883c105470e8c22f859b05465a5437187f705520b5443b42a38546219416b885f1e1d08c604f815f070e0e24bb48158836f045c080893481771574bb2844c815708c40ca409f81aa0a2c04180d5013e0c740aa87470c0a18440c9853c813f027c0db82bd0156335404180bb049d0af604f80830a7a027c06a87470d5a09fc2fe861105065cd405dcfef02ad027e06a87470d8a027c66a800f265e04ec109890502ae015405d409f836e0f0406a8747066a1c2c38486110d8a183c04f82cf05f6284c22f82bd02ae4b3ca14813f307618dc23b85432aaa0b44003830512f50b3e22f82bd259e055c09f82ce857b0af449a8b3285a30c2c13682711e2e5aac13e42cf8ad20bec2a2846906160b3c16882d71b9a02d474f42d19c3602d476142cf85aa0b4c6f080b51d45027e1e0809e85470b6443c41b782460a8c0db831d059e0354384836d0ad6117c2ed850d0e8e183c1ed8167265e4b52167c00f001224ea151c0d505171b1c3a341b7810614f4384856b01aa)) (q (ReplayFast.packedGroup 6 0x3b433980c702360ac462890a128662a641e2800301aa1a8428d944704f5031e07b800f027619cc07680e50272050400180d500ee031ca1987130e1e50a428b860b0a3a4c0c35086f10a361b7429e94471a120234067854302c22182063c6fb0dfe0b0437d850309fa01dc001800f018e03e42a1808d083e180c29e40c7b022031a07cc6fb001e03e430893fd0e0e242c314810a81f31bec00187152fde1dfc10c853c81ef04ec07681390282000c07c984f03ee165c27e850301ee1f3c08185432d2e0c94434410381da03e400181f7001e04ec33980f70f9e613c04681e281f3003c09d867301ca000c0ab811b05623144850943315320e0c6d780eb01da0f1409d9415196a050400780d50d421bc428d86dd288e246410e96af02e212cc7e640f780062f5a068d39d0006031c2e580b702761094076815904862f5c0fa81ee816f000c7b9939d016e090c32f955b1311031e001870f0e2a07d415840b7816e056413e800306f502a62dd862e814744d48f2869123d9024e1c381590006094c0018159070e020418b82af0aba0524a72812702ed02067ff8fc9046637c2024c6b90d4e5afc324403980720124157800302e6283a024c1590e4e150429a853b0a5e0c9c4664039870e0954001c00302b20e1c040832d00721b84024809301ae0c7493c82a28127000c01c8389040a000c19c8049000600e43708081065a08741c381590aba0e8c153844d1956135c3bf80928073000c1c3815901020cb41c480388127056419c8a04807302dcbb48241007102063a180028093000c380800307120e1c0ac8883016e012412080d10101020e3768a12810304ac7df40498542012478482c91fc9012616582d71dfd00e601c8049046623546f682cb1bfd01267f1901705963fc201ccfc51fad008e27d84c50bd500166a481d90009006e3aa8522800f14ac2ae8f128007008c06a874700060284041801b0072037c00380d50102113c373882b13f6275c2888c0f13f900e6264800701aa0204080844f0dfe055c96786e7285204fc01c809313f6276cb88880f0f8613bc02489828127132400380d509aa41b442887c309de2604024c00b2a662a7a01cc4c9000e003c06a89fd140600e4024850f028e26149ee863b2f4201cc4df944702620092040c00701aa02044fe8a0313ba136428797110dd60bfc9ee880f137e1f0cb1581548103132400380d501020b9c26d408193f605444d6404993fa280c4ee851f13cd006e00180a10036001c06a804902aa0a3c0408a0313f6143c2a384c3288a260c1a596e513590206264800701aa02044fe80390c6226144f3807728462aba040c00701aa41b417384d513522144b7287c309de0a42024c00701aa01244fd89fd13721bac2a782e7068e26a4b8696e5052a0a42024c0070a1e4884401880f26361f0c27780490dd64f7483689be8093280c4c196e528f1006e00380030142020c06a80df0036012428785470ae620ac9e188030dce280c98d844f28f101264fd89fd13720d1c3a9401b81d604ec00380030142020c06a81550036012431d809320ae3e4c4c081471305012600184c902aa04ec0a0800f0106006c0248823110501266858673095a4a2200dc6cb156a0962001c0d50e8e001c06a8003014227d44fd8a0309824cc4076855b1a9e1c141d2801b135a04040ab92cf01de01a409b8049060a260cb7295f313b65c4424c8513100e4dbc1f483c9079651ec4d089ec809301a400380d513f601249c392cd07fa27b42438cd280930e9400380d513f657cc4ed97110932144c403880f26de1f0c1f4962b06e60f2c0aa8655068e2d5200dc00701aa27ec17f834b25924ba43e089e526665c4cb8889da80070284041800319aa01940248101089e1bfc0ab801b0682469cb55800b08be1b7c93c81a10356003454592cf2cb6074c9c3813f049e31fc10a826f28ea25bca5c401b889e1b9c00380d500364c744fb92dd13e1006e22786e702ae1bfc0808065000e003c06a813f0276020438c92dd13e226e46a785e10dda03bc00d8291052a13bcb8687bb0a3215443d880f7061e1014159964108c5006e00782ad2f465b94bd092792be6006c32a80af03562a7c862823d0501020600380d513fa26fc2a593dd2e1a144c14a89dd00ee2612024c007293a0dac02493310dce5db4040980f128e26fa040c00701aa26a496e84d88007020c0aa828f014604fc09d8003009213049988d4f11d2002c826831d0101000e09d8155051e040422786ff02ae48fc53886e71466000c2608d4f010207ac12c4081825205548268cd906860c843aa832a800704040aa800701aa27dc4f8979f109e000cadf933312da0202051c1550146040437f8157247e28cc3e840a382525474024c00713ee603c4d34023818e008c02480d50dce1bac2e74049804603545ce874701462724063800f010602a409f80f915de040422786ff02ae01244228bb71662000cadf8155247e29c41b1876b068606cc15c8cd90c920caa024c0d5139203e457781010e321cb439584d50a2a154431d8b9101ee5e24b898049171208845b9809d27aa1fa4b7f8785286a2cc207cc719063e487462b40a9818e008c06a8b9d01462724054810115de4d6c257885716624bc409484d52a3a2e42054c02301aa2e743a380a31392031c04180a915de4d6c42b92f109aa) (q (ReplayFast.packedGroup 6 0x317c03f8e7e81ef00647ff801901ee3b9c08b8e7f016a47740058117023a04fc07b802b007e060c331812b01b201c43ab412b803223ec0b78113000e052a08ec01901ee3b9c09c8d9a822f006407b81059dce44d40598e7e81ef006407b8d9b022e44d408288be822f006407b8d9b04c242ec0e5919a822304fc12c40f78056045c13080191cfe00ac07b8117037604fc12c823721ea01fc8ee803f00aa01e41ee8ce119c6555c3cf87cb0d5e47941ff91d3006a10a41d485b71ffe47bc0888764822f006489a88bf04da42ec0e4811681ef00640dd802b007e015403c840123ca047489a88bf039203da08ec261003200ac0dd8055007e01e420086af23c901f600c85d700f9023e1f285f680fb098485d406d84b600f600c81b0806755843cb875f0c46013c0368483093600b2015c019006644d40c6802a806700641448254805700647738e7f025604dc00c825500661b240d8840103ee2a2c015813f094a084449982c51ec900ce00c81b104aa41e48f2803303860472019c0191cfe04dc00c81b104aa095c00c812d23a60e6c83c8e7f006601f40d8817b21760144aa887930e9a03348cd95ed05a645e47b89279007a0864047413f803204ee1c391f0827302c473f412d803239fc09681378162366a098c3dd2eb504b600c919b20f20ff416995ed2eb63dc2095c0191dce39fc05a91dc823b095c85d41179fde4792087c5bd09d9042e00c8ffe820b00640e380f6820700fc0e681e70b0e066207cc01923e103de13690ba81eb0064a8240dd803240ba045c1a1064e0ca40824049803210940b5862d0b860d4c2ae864d205e1afc4138c7705d21c14045821901ba012432440dd803204a436e86df065e21f206ac00f0b49012602480f12fdd01260da8048804713f401140d18e8634c43a08ca70e8609f40688a0316d610ac59340d181a226f43f789ac81a31d0c06e80d501a10376287854724d253ac57140d580320dac13e898705fe2b8c076983105923da2068cb19095e2d72067c01901ea0952063c6111026006412a86c7038900a600c8028817700640174005800a352405d8d511a7d02ee0ed8886816f0f74971409fa2622f4c89b408b843e59e41d1808a8043002c010874101aa40ba01bc6df112900863a092ed01aa106c49b809f1026109c0cb870d0a16008401b8639073e09d40e8409f8e82106c044408d87f222fa044c61117ae172ca18403784b2197c1ba8036810f4bb406c40658b861b6a017c02f2275000e65b80030cf500de0f987148057162c2c9861680330064001802b2e6204049b486ff018e027c0ab8d4f07fe01045a7964114e100ae063809f00325db419c815504b236bc006965b063a000c3ba40198032002c01b8003018e027c01581650b960f340c9876b0202055413e836b187500ae0018c8d006e000c00c90a3018e003c09d80eb028204e401582b102362484389850518a233ec04380890656154c35d890d2e0900ae01b8019005602dc06380ed02aa1dfc032824f021e039409c814101d604ec343809f001e000c42e8537011a1d9419d9369154209f41b583108057043c07680eb0056043c0768139028203ac01b8003018e027c66a8325016e217429b876517ae1f3c3df40b780061df201bc019018e027c001815902e60ce409681970d421dfc01b8395017603ac0a08139016e043c01584f907465f4c42e850325dd00ae063809f032e000c015853d0686170c3b28bd6816f0ce40b98159001e02dc48c82af074614f205dc037018e027c0018019025a1a840ac8197067205cc08e8dcb0c1e5f4c1e140378016006605d801902b200dc063821d016f046c28288e72832047400783390aba5d840c0877f0832246200cc0bb00060ac40ab8713016e000c00c813b073102de063809f02ca204c484815506d602da05dc0bb02b2031c04f876b019e04ec00c40cf818e027c3b58003073102ee04f80030176096443584528177087419680370aba003c06781170176051402b804111f5033e063855d054e027c007800301aa043c01e80ed019e2f5c2e497a7288e19ba067c76527fa2402063c0c702b2027c001871510261c3c37d935d11c20564001871510263a22063c0c7019e0554001935d01a2039406e9217063a627407b89710d7a1dd207bc0030e65037611380d181a2033c0aa8003013e0c7412c8774819f000c9ae8f73019e031c068c00302a5033e063800314023a22063c0030e1e1c547f782b0813f000c063809f0e2a428408c81f50cf5027e063809f023a000c1589433006e05540ab811901f636bc0b9824901a2006204fc0c725aa000c06a8077013e14142818569022e50cc25d817302e233c204fc003013e031c06e80cf001600da06ec003013e24dc06380dd286600dc967839d19190376063943702e61bec001809f126e50ec007807311f601dc47c8cd501ba5fbc11c822281bb21548a4409f818e4b54001815902aa027c7f7936906d6034204fc15900ee031c96a800301aa027c07b80dd0a0615a4a1984bb02e254a207bc0c700061b7c646409f82aa056406392d5000607dc9b4976d013d037603280c72876003c03988fb01ee03744ae802481ef055403280c72876003c03988fb00ee000c47c81b7057e0b0c09f86ff26d25cc4127847b0962242c31a89a0819f60946e540c7801e000c09d814101d6) (ReplayFast.packedGroup 6 0x289c9c2906d144902962c78590813f14fc0a5409381d6039405289552cb2241201cc5892fb500be04f802f02b200e4099809f06b2024a017c02f013f0e1c01440198032027a22fc0190d61117600c88ce88b3006432e4037803200da040c0190101023600c808c88af006436c4453803219d2226c019176105d600c8174889700644134441803251c221cc0190f1110ae00c8730871b00641c6442980322642084c019021109de00c82768457006411544258032327a210c01910f5107e00c87aa883700643414413803217ca208c0190c41103600c945c880b0064245440180321a321fcc019091d0fa600c85fe87bf006424243db803212021ecc019243d0f5e00c96208797006464e43c7803216c21bcc01906f10f0e00c88b88023006400843b180320ec21e0c0190da90ba600c82e88777006453a43b58032149218dc01906350eae00c8c98866f006419b43a9803226ea1d0c01912d50e7e00c880c873b00643c740e38032038a0e8c01903a10e6600c8762872f00642bb43958032219a1c7c0192c1d094600c8250871700643eb4389803253921c2c0191e050e0600c838087070064647437d8032324a1bdc01916490dd600c899686e70064866436f8032622a1b6c01924450d9e00c95ac86bf006454e4355803215621a9c0192e710d0e00c859c867f0064b79433b803231da19cc019141d0cce00c955886630064aeb432f8032544a196c0192a1d0cae00c940486530064a704327803223fa192c01911e90c8e00c8e2486430064811431f803230ca18ec01918610c6600c8e7c862f006485c431580323a0a188c019238d0c3e00c90b4861700648eb4303803239e2180c0191dc10bee00c919485d700648e142e780323652171c01921dd0b7e00c912e85b300648b942d1803242da167c019239d0b2600c8ee2858b00648ea42bf8032477a15ec0191b390ade00c91e6856b006474042b1803242f2157c01920a90ab600c907a854f006481942a580323832151c01920e50a8600c8d40852300646eb427b80323ca212ac0191ed5094e00c8e56849f006479d424780323492121c0191ff1090600c8d78847b00647b642398032305a11bc0191999089e00c8cce8447006460c4149803205220a5c0190295050e00c814284430064198421f8032364a10ec01923b5082e00c8d98840f00648994205803247a20f7c019233107ae00c8d9e83d3006483e41e78032427a0f1c0192089077e00c913083b3006473d41d3803234120e6c0191be1072600c8f6e838f006476241c58032354a0e1c0191f9106de00c9196836b006472241b1803235aa0ccc0191dc9065e00c8dc083270064199418d8032426a0bec01921e505ee00c8e2e82f300646b141738032345a0b8c019223905be00c8e6482d700646c241658032464a0b0c0191d09055e00c91e282ab00646d04153803245f20a8c0192005051600c8ee88283006489d409380320e3a017c01902b204cc0948141012600ba0a0c01902b20abc27a8a9c827f006465940398072012409c413382e604cc09dc0191f6104ce1528132812705cc049413980320952099c019026504de0f483de8267024c1cb412d803239f41199132809300642ce804919b504ae20c96ba823b35d4aa6817881f703ec012411780323ff2088c01902d5042e00c87f4820b0064a8840f9824e5f0207bc019026502ce00c90750032252a051d1a704be118a04bc0190631023e2d781c31af901f600c9775153900c600c90cb0c5a0b7c00c902f06ad007e00c8e25045a426a000c019006200048f6801f00320414018c0190276006400091ed00fa00640478e7f006242ec00091ed016a02c48ee8d9b012e08dc0f8830323ca099c3578019000247b418191e50baa43d401f8051034a1e4c9518207060e587c2c0965b1ee247bc16b919a812f006400085f123d9023e00c800123da09640478d9b03e217c2047c0191cfe00048f680b100fb09a477340318032000413191ec8057006445f4001803200ac89a800123ba030473f402b803200ac6cd800123ba02fc73f402b8062023c0154031803200048ee80f7005639fc01880c1226a08dc03e826521ea466c8e4862300fe082c130879f21761d44aae4031803239fc00091dd016a3b9a000c019000244d40188d9b017a39fa018c019000222fc00c8097006242ea04bc0191cfe000489a80b304da3b9a018c0191cfe000489a803101663b9a018c019000200ac01880970f221e9489a919b007e03dc331805504e247241b7829d014607d4ac84097803244d42eb919b01ee5cecaa891c904e23b9a018c019005600fc000913509a247942e9803103ce466c85d80971dce03e48f781df102e1e44b9d924281f300ac01f8650812f0064015879d0f321ff40ef865123dd00c6c47802a800300640158001046e00c46cd808f83e20442018c019000239fc12d811c8003006407b802b21ea00040f881f303ca366c8f290bb012e045cab087990ffa00c48e985ad011d00c66f4802a8003006409f862304b239fc03f820b0f3e1e843a892830256366c00092ab0032042c09f80f90256366c311802b04b239fc03f820b0f3e206c2bc80f72a7a3a3c0be91d307ba47942d68cfc8003006407b8001006200d4aa58f7123a642ec1fe98708257006412c8e7f022e42ec130811d81623b9a08bc01901ee)))) (q (q (ReplayFast.packedGroup 6 0xbc5cd433b805e2e0a19ac02f12ed0c460178a46861f00bc517430d805e2b5a17cc02f16550b860178b30859700bc3a342bb805e2e8a154c02f13910a5e017899e84a300bc4e34249805e26c2121c02f139908de01789ce844f00bc1b541fb805e2e720b6c02f166d05660178b34819f00bc5774049809214bc29d85350a82002c0678de9022204a446641539bd204e2024cde9019e0564360815307be0cd402441599bd207ea067cde9019d054e19d813908961d52018c6b9006105460058a908293102c010414780ee008206cc41528820082030c5550af90086017816d02a62f1c0a98061029200845a0871b099a20c43739331177501860a989dd02a600845a093851776151c2878573100a4bc44958bc680430364010812900c2054c287833f177503660a980d9244e277206cc1510292008403080d90252054cc0d8aff00160d8c1cf8147061a0a3c0e14147804203640ac806102a62eac3228001028e2eec2ad8a0a82a305440a98bc4804305440a98bc5004203620acc153178d036601780d9029201840ac812902a627745e3833f1776143c418981b0e2e047c57f415982a2054c0a4939d06820d945e28aff305a018417f9385264e2eea0a8c02f02da054c0a88aff029205640768bbb05fe22d44758341273a27720acc1530292054457f92d5116627720a8c68702a62f1c0a88bab0c7a0aec0178687010e1d1c0a98159168204a44978149044e0a5c5298363023e0e7c9b487231215089e0178153178e05445d5808700c216844048837092218f434387470d4617b49b44151805e1a1c043874700c2054c0ac8b4102a20c34113415982a62f1c0a98159044f5eac4ee4159805e05240ac816d81b201820acc34502421c6c458933924be1ec433b92ea82a705640a9816c82b305643f6816d805e0364017816d0e8e05640a8416d801e05640b692cf0dfe0404072813b0c22113c93c95b282db05240ac816d273a5274121416d805e09241b5925325fa029c482814282b305a411b816d02a601840ac89d520da276a0b6c227029224b40b6829b13b108de11b808700c2054c0a4830505fe0d34128854b0eb25e7c83692691675094659f983105662bf48c28a50846f0524043898700c1089e043822702a7054c0a4422782d200bc0a480d900c21adc017814901b201844d9834702b22754287854728890566017814913660d1c06c806126624c944ed4149805e2ddc017808700c205242ad8b7102b24f0c06f92d4829305640b48159024605220acc02f16ee00bc4e08b79010e018411397ad02be2b9c5ba81590252152c38c96830e8e20141b192f1073e0ec45b684bd0c7a4e3c39498830551089e113802f02b204a44e0808700c20c3419c4227805e2de45bb8719005e021c03085ef16da05640948227067e2dc2113c08700c21cfc40292f10016152c0ac86eb0e52535c31d821104a1056601789c1010e01845948b7924d2152c5bb40938126052a0a9c06102a641b403081532442200c98d925f244e089c57e815905c1054e0a99385303e08dc5dc415382520cfc5dc8153046f603c57b4153805e27541a68bb900c205643a3823725ba5cc4165815285c300bc030874705c2118457e42e185c2489c4ed42e1825248744019221067e2ee20acc061303e0b844ed8159060a0be20acc159052a0be68c18a5085c3607c37f8719106208dc18282e1260a1b9c99887110c222932170c129067e275211bc129067e1c64418898713a9089eafc8a1113b501860178b7300c22cf4170922713ad01865e0802f16e6089c4eb933b30622be4159918500c1089e3909385176a089c422892b177d089e0178b7326364c64bd58af880c300bc08086ff16e60d1c5278295060a08dc1b882270a1a1eec5db89d70cca05a496a80612af24e6a170cbc105c22be41a68363230648b40b242e1b01e2efa0aac57902a90aee548800084ef113c23182bb24f109be01b821107b5066e005835702710226017827d06d60c4418782eb043e16b43a440378016022401b819b084e02ea0cdc1fb006d036e0a080bd02c100de00780db129200dc389410f8426044201bc0db006e1aec13b40db8112002c128821101b6033c0cd8909001a0eea06dc00b006e094424486ce806f00dc06d871500163fbc09c40db811200dc005876b027100de0078949006e1aec389403781b600dc3529368806f0d6c00789490112002c369860f0bfa3fbc423935d0202043c01b987105f1036e1ad800f1292002c13786d30bfa3fbc42381110422084c01784c51fde17f4007870f021e00dc06d8113030109be00789490d4a1c4a0fdc00b01b902261bb867d0c22002c007943106b20b843bc808903f609bc29e42e1a8621844005837905c224dc137820086f3285429e435980160d621bbc61100161b3c1acc8f90f9e1844007841d28662f5c37d8d4f0c9254fa192c129064902364a4808d127d09e6108833682b30d3434f8376826728ac017813301b2289a099c02f143a05644b98a2d069a04ca0acc8db026728b40178a1d0a96056409987b682b31d642a58a1b25ca49a4373897325aa05a49978378826700bc0948719143a152c4488893026625cc96095d30d3e148451197170caa288439f84931006201498d964704f21f6433f873901321bdc37a933f07aa287c19f8431074e2892099d82d145a) (q (ReplayFast.packedGroup 6 0x7c01a807f0646006c1818259037607cc18c87c507ca17542d68db0803f020401a807f003e014432f801b01020514247801b010201ac048813501c206640f7817d04d2099424886232ac21e4c951820f060e10a427a839103920b5c10241358036020404883e50f8a04d418082fb0f260b8c1348265254612441758623041e0c1c18482d909ea0e4412a82d70615051612c81bb012a051416881c7062e16b4134934705621f342e99718828b09640dd804f028a066413482b72ac21e5c3af8efd09ea07220a2c04f04b206ec04a87c5182a1e5c3af8efd09ea0952028c0b10069007e01a807f003601440408001003e117c0968155009b051412c825d04b6058415a819706320c8c344804d039d058612d80e101621d740e341558036014400f807f006a020412d81e701c202c404a8301182a071a0a2c303026b02c412d830081c302c412d819880a3197c040401f8102197c00d800101c201fc00f80350eba0142070c303045a0b8a03fc08103ca0962028c17d045a0c6201ac1d3026a05e403f840508ae006c173808104b202540dd81f303ca082c0e2816b0baa00d40b9826904ca0af410f862305ca4a543c992a30f92083c1838145079500d60408135080a09640f9820b03ca07142ea801b05ce16b40dd81d3012a05e403f817f08ae0e6c01a926100a21e4c3e4874d075a13d4070414589ea0e44123879b03d504d60e982230472020409a825b0c5a05cc0a2874f04b202d40f98d47054205ac16a82d3058e07ac123808b048105160408259026a020400d845f0d86095c41481fe81c30384123413583a6006c040800104ae071409a820b028a06ec12e825b043212340b9414584b2020209ac081046a197c150401b8102006c09a814508ae096c1cb80db02aa00ca0a2c1350102006c0a28225036207640b08579039908960a281350102079e12d839701b600cc2bc8160828b02fc05881e7026a020412d8397006615e40a241e7817e006c000822d026a37ec21c8579005104d600d81351bd200f20d8c00104b200f40f2801f03e611d401c80bf04d20c6415a836d08cd04d6040800b0102096400d800104ae097412d80db006604d40d880b1009a0ad419181cf0d120c640f983fb054a103416982d505225d6c18a41cf8c3606ec6dd84510976185416041b1803637a42084135803600040e982351bd20a8206dc03903a602d40b94039817202fc0cb40339a8e042c1644027856a08d4156401b825a2a4421f83990b8a058c3148027077a110c21b808104b2130424085671086006c47d8135035a13746f4870b03fd009e09685c501b64a5c1e283bf004e011421f844308761b6c0108081066210141f385ab1396107c01c844d0ec211040dd81b1006606360c68229064500ce01982d304f506c615380330641036e09680db087e2a42082cf13072e15e4082410b817202c40ec40db8b8a04b406d844302a21b6c08541518a7214cc2a08968821704b406d802901020544231810a82a30ecc0938125086e35945828258821737a40858754825b002c04040db82a2020205ec407004102060d880db0362073c04081b5053a0b2c23a8579109602f40e64081836a079c0408579025a0b2a0e7c1b5044a073c04080bb0af20b2a096c02b025a07420f3c0db0361073e0e88225005604b60d880db04da079c00081b1036a1b1410381cf0259089654881b1036a1afc06d41b1836a06c40e98233045e089400082a102f2190c414829d887e1aec35f829c858b12b4010429d895a0f6401042198d120af4158875d0589081e10c86bf00021acc3658687005604e416f81e7053a0d2c3b482068697013c05e82c1a8b20c6214ec1d10d0e06c410582bd0b52175430d82c1008e0e041d083dd2aa609c440b87fd043e1e443fd87a7252a19b41a5829c8703186c2d4868708460e0432342c1857a16a40d882c10703209440d881085bf086435f86cb00021acc1c0802105be08ce0d8823303a50b7e36586bf000204b41f282df017a054c18142df82a60b7a1c0c001025a16a434383dd02a6079c2ea85f5102e20643c887f90f8a0b060d882e703a6249415e41e7838a079c05e83228433002c0dac2190582077c05f81b48583030c05e81d8843306c46a380c103a5060609d82c102860e0417483890a4e14a410c81808583050c07286ff0df60b041c242fd85fa09f2200c6bf05950e061c0840102211296385800280c7210403141b785f606dc1f081ee893f077c10383e105bd124615e82c507ca0ada247c1c505a20f9418b445f8816117c010448b9fde242408c4489827259f40884485848a1122241c0df2dca0082240c2cb005111fe0248654879f0f3c01042f380920d5a0a6c27504d20442044c13901120654484807c811300ac09c86870aba09b430e827104ea25bc0ca807d008616042da814d10c60bcc044414d85d20532017c02f2b710456017811488f700bc2e0427d805e09f208ec02f02390c4e017831288ef00bca5e446f805e5b32234c02f2d711196017959488c700bcac64461805e241a225c02f148510c6017890e84b300bc12c4427805e2bca20ec02f17090f7e0178a3c87b700bc4e143d5805e2ba21ddc02f16fd0ec60178902870f00bc5c74379805e2cb21bbc02f13890dc60178aea86d700bc5cb4365805e2cba1adc02f15d90d660178b90868f) (ReplayFast.packedGroup 6 0x15b406280eb019604644ce81a915b10466080939b26ea4f7c0b480df227226da065c56d018a001c0a780eb0196059c08c933101da1b9c9ba8ae304fa4b7457241678ada031400380eb02b22b8c5b5939b069a026c45a8655016105662b680c501d641b49e18ae501be4dd208cc0c50ada059c04d86550901032e2b680c501d62d3456c8b4b020241b49ef808481934f0c56e40c582b2032406293df02325e6c1b240c983860924080830d01920be4249815f02d903260e081c301920922062c1c30492070408980c51a9e156c92b85e101920be4392803b0926014c0a3833c818b0d940ac86eb0382070c12480c501920be2062c9f3074a48844078777100a4bc42a381c300d209242498445028e0c3c062842f08de1ca2062c0cb018a0a641bc8141816203c40a041c1884207020e1d38502d207061b29221100a17ec0a188bd02b106fe343848083630f3c23881a58cfe02c20d1c3570161068612480eb1339059e04380eb27362b720b2c0b50a19046e294853b029503ae075938501d6000c99886e701fa26f42a592ff137d03f61a482dd044e0bfc0b240eb85fe000c07580fd136e261c5af40fd85ba000c13e932681d705a49ce8341264e4ba404b80848147002c058400385c22d9407e8a35052a2d8c0018adf1eba2542001c0030016059a001c00316a22d943b68b6305c203f451a82950162046c3338b47035226e2001c1010dfe15a400180eb05964da438785bd02ce028c0d081190a020dec286416781fa0b841c58a3481d710542ae84a308fe111a001c10102ce00340758119007e0d0c93c800282cf0b8407e8a35052a2d8c5b2876d168e046c478843516b20b8407e8a35052a2d940b381a4828305ac1e781708237154437f80b10596068c31e93690e1e17b437386a32df61ca207ecb65028226e49c28b5901fa05a447881b10fd6046c96a8cb5028e037c07b84f683634e741a0931b06d22b7ca108b62834b0b845b1963509a905060a08b650eda2d8c23482e1051e5c5c54d85e515be1b9c37f871126ba1844165414196c60b845b2980f15be0a7c01c80b105960a6c0a04167869a059c4dc41998982006a0cbc3cf0041063e178989a831b0f3c236408986ae02220bfc535099d0546296815082571574095417d8a9211e203cc3dd00f105ee1ee84ba82f30f741df417387ba0f12010c409004105c6201802082df0edc010416b894e00820b0c3fb004105561fe8020828b0ebc010413587660082097c3f7004104b61fa802082170fcc010410587e20082081c613004103c6307802081c30ee401040d18c020082066c609004102e61ff802080e301c4010407580ea008205ac3d3004102ce1f4833681630d74014409182260c9a027c04f1b65023e16d869503b612da045c615004102060eb80811a96072c8354081837e08c203fce8b2f8a3bba03dc07b1a0e02d468c407b817202fc6e140779dd63a1c0588da280d714d40a54053816608f200fc40b0042014c035801f1ae101ae1f083e71add014e2058021229635cc1f1914680a310fcbae404fa40e0f948ff404d842a044201ac0370e82184400585e700720344094833f0dfa0134027861d0422063c0c8820d064a604c01a87110b325f344a48679042e4b62027c0071bd2040c147803f038605c432897bd05fe0e3c58c404d8c22002c1378203051e070c0b881e302260b4c12740398c22002c080844f23061bfc0d59349153e56cc13b803f00ee604c0d0925d06be452201ac711089e524a016c81f1469009e414813e803f45141f2914a803749940784007800e006c316812d003e020412c8257110207fa00dc027006a006c00f80b108a5006e0138007006a006c00f808104b609840a68265089a0e7412c8095037600b4114818d05c655843c987c908820b5448a822b058e13243f1832e805b06ec048901d14120a8c15383210736188c02785d72ac21e4c951874d041e03341838309055e00b42c286d7058500b62db927903d1009e0408039032e09840408039032e006c181801f054a00d419181c1005a0c641f28269056a009cab0402d806a007c15283230382013c00380810072065c12d817b00360c0c18e831f025a16ec0a682b50bae188c0d28793254609940b782d505a60b1c18a829104a606841838329041e01ec016832d152225a42408707025e12840ea402d838215fc23e8495005900e600d8303003e0a94003812d006a020404c810b007200841f283190ec205bc2dd831d063e0b5416982c7001e0c54148825303421b7ca488363009a0a1c31385d90b49013604595c48073020412c83dd0c2a020412c81bb006a006c181801f054a16e418c80390f8e1f343c8881d0f8a0c8c1318cfd056900e60038081006a006c00f812d06060a9418c8039062a170c0858099268e108cb4d97dd041218ac082403985aa05ba013c7990ffa023a003c035003e020401e8007078e096c01c4007803e00d40408007007a02c412d8410800f013400d801f0002014409680350102021c00383dd054a00f40008259037607b412e825b0646009c208804f039e014cab04007825a021c00f803d00360204684825d04b6001a026c01f007a020403581e70036007c01a8001007a04b4026808080d7007c01a801b0002014401e806b0101013612b804c80d7095c0b04051860608d4151401f8102))) (q (ReplayFast.packedGroup 6 0x240dd8567002a00ec0b9932d00c215ec26088dd0e16176c0869352802b042c010804d005e014400481bb001e24fc2b380d10b4a1314286892d016202e40888213042210b4031884101024094113827d0d2635b2004c02f0012005436980aa802b0084026802f00a2007402b8c9504fe002404f8023050a024c1ab80ad008a590c4568015020e081a056c021009a24fc035926500b601041034093819a02c202ec0210685016e45683268013002401780b903690026010813900b6007402b865304fe084c142802f00a201740bc93fd00120d5c2ee80b111ba126c0fc8d4704fa36f489e405d805e014400e8057050a09fc109805b0042194c026855b01da01ac509814b0a7e0174057846b0a12141c2ee84ed05fa0f4202ec05d049900260bc8173275e0024057405ba73a015e00e80570042013404980210222061c017805100824ff44568173041a027c011812d06ae016c2b393ad127e05fc286810d0295016e16580e480af024c020855b0042043c02682e9002a009402d8057005e0144174833f0a6a29ea049c02f0042044413882f6803b008401780a701260072053c04100ef044413682f6803b00740c2802f00a20084456811104da01dc193805905ed01de010810f030a01dc0d6890480ef0084088826d005e06040898076812709ac088401d86824e7404981b3035e00740994093830a00bc0288021011a06ac13e8211022102361a0811d11ee12a2028c5c50b7e027a017c087000b024c0b0810502aa00840178187042a084c00280a70752031413680e10b8a0144b2180b7023600240358125015a056c25c850d0d7e0232092c0af02d6195a070c021014e04e2062c021014e0ea40028093018a014409c40c582aa038409c84bf0d7e1222053c005005e024c082800b04b6097405380e1026a04c40a440a7805e097412d82570016084c0c38093020a05541bf80a70972019cb0c88fa80cf0ce41af810d00ce2412053c56908e6049429583b500f6052a002c093028a001425c8021005e084c0b7814f030e156c0928142800b024c0b7802f000a05840aa802100161a1c1098211029e061c2ad8139002a1afc01284bf2cee029c138811d0189053e12e84810d5204e20a1d331107a052a098c53f0a5652840a5402f8042050c017804d0a7a17146e38028805f002c240401d803a00ba002c09302aa04c40b080210009052623984b88263053c049810504ae098c130800b0262052425c806f08e5053e010809302aa058407141498042050e21f803c8263024c0b0815500420014049816102aa0084071804504ae00f40768050823707f40c040b78982528408d40938126050c0a4814f0ab604c401081390c1a171405b414f804205e41258138826304c499841258a7e04940ce41318ab605240a1809300421724098803b02960c6c392841308b2048c35f84bf04e209b461d880103fa04720a4c00b0125050e049802100160ea2049c087004205ec3c38415087e10f41d4803d030e096c12e9767283a024c47d80450082508a081c021027103a609c85c50911033606680190d361a4c15b40e5a8c602ae34780b0802b00540748326808f05749ce4021808e17340c188ad0156050c1ab802111f60c9c19f80e502e60b142754021830606540a1811901561734023802102e603b4a1d4021858a040c01041438b9a011c4568143032902ae2e68047115a06540558143a83603b40c181428157173402388ad032a060c055817301da050ea1d83268157051404385cd01560b2c5eb413d82d602c209dc0d10b4904be388810b0a1903fe1f584e507dd03ae2e2816281ab060c21b803c819b006410e8691057d032e007813d0952084413c872307f20caa027c04f029103260c4818706a60e0c00140c59d1642148fe94d123f502fe72980bf1aed01ee08989050f1601ea05ec6e5089e033406a40b5a84602f2052c211000501ee07f816480ef01ec03b404f8936013a010c0b50041027e34580798da202c2035c52700d501ce07880b080df14ac04f403f8306061c052803c801b10540c64003801a021c001402da65a02c2009c14704010036006856d018a03ac571856d018a03ac00981a1005a2b7499886e7260a2b92016c56d018a03ac8368ae4802715b406280eb270a05a4571814301be0322006d7ab005a1bfc080806900de00340048013002a016403881e10a265c4424c880726de24e493c82c3245e113c2c585930ad217b47f788dd26c2002c6318a30801b00b40378073007e124c03786ff0202003c08d83750ed6014c1a19279001a01e4193812f059901ce089813a807f01cc01f833f010a2d348368b4a807f1bfc080800f00d214ec29a8125127a23ec2868075007e0f2428997110932201c9b783ed0bda0d0c93c844e80e71bfc080800f00d215b42ae80f70226052c193811b072a14d403a804108ea1434289971100fa0f24403936f07da17b4200936880df003c034806f028e01cc47d80cb067e04640628085136a00e423b88b501610466039806f0aba024604880f681975c44403936f0932032c08c833f16b9046619f803916be259405840cb8a2611141d386e707de17b4227402d819604649ba80df02024f7c062856d037e02c401c800b071600b208cc56d018a03ac571856d018a03ac2a4873f100a4bc40ac8add26621b9c95c8ae48197) (q (ReplayFast.packedGroup 6 0x20400c400d805200342ae800b0e164cc49fe8015817a11740898338801b0054014800d003a002c00b80db0065005e005803b0062010c2ae82690082018401185bb27ae014405e8ad52642005a020c047012d0056006825903ee001a006c015001a002ca42400d801a005400e800b05d20104025902100aa106c089839480970a6c14c849d01860304349844b1a1e3a6c0fa814c8083002c8a9849b004e02fa012c00b08650056012800d803a00342dd8015016203d408e800b02220a0409b8a92804b0074018800d002a02c41c680248063159c0364025801a00742dd8015028604742ae800b01d204ac091802501b2126c02b4025815e01540034015801a16ec2ae800b00760ba449f80150222008461293d700a22b54223845d06724c842988113004a012a00ac041001615740188447002a09d417b4041801615740188447074a003431d801d0bda01a405c849b01fe4dbc41a869d0cc60022018c00d0b760ba4005803b127e14dc2988419082a0ed4037811300160bdc012c04703a90036005804d001a002c01580ad10e9007600680a30082028c01880a30016052401281a327ae04bc09f400d80b20034005805b00b2003400e807d018d007603880dd003a02ea02cc00d0145010e00581f304b20162018c00b0176016a012c0310345007627a835e801b00742ec80a70116010c24d800b004a15a420a800d0d020f3ca4d8269016e0344038835501a50096045801d0bb2002c01d8080803b029c04580430936039c00e80710016157401193d715aa1124028844701ca01dc01285310222099412f807a817b002c29f8446814f0294045c043011602c424d800b089205149fe80068117035405385bb020a042c045838d084a04ea045c49b01160962053c03d0cbe00aa021c00b00860a4c05381de816316ec09840a78162002c12c81f3014e03d41e340b184b207cc054c00b066101d60058156808702c4021823b0aba038403880a900ea047c90b80b10aba01c402180e501ae08ec07080e700ee099412f800b088e0a7c298805101f216ec2c980bd00f5035e2dd8361127e08ec03a843b01ae164c36f80d308ca1c3a06bc9410bb2008a054c00b15aa02ac00780a90045010e058814f004b157407080710016060c11f82450042010c223805115aa4f5c298807700ea3fbc06b804b004a063c932414f814a0442058c00b08920084052803c80b7016c05840578d0e015a020c041016103f618380fc817b1a1c46e4003817a000a0a5c92d0161035634380d48197000c06580b081d71a1c075414985e602c201cc039016100d601a80b082871a1c0a8413b8516000a024c049016104d6001826f016100de01b80b0818f031c0584031806202c2032c68700c904c634386da825f0c1c0bb412987f202c2093c68714fd047e08f8002824b02c410b8002823b1a1c4e5411b8786000a008c0110005043e15c8002816702cc001410d873e000a085c6871335041e183811c820b1a1c4b84103a306000a07dd0c5016103d6343888081e31a1c2d540e98d0e2132073c659000503961b3800281c3183400140d3921a000a068c353000503162548002816f0ca400140ad860e0e8a055c7230005029e10d8002813f1b1c05840938d7e02c2048c6a70161022630880b081031a1c342407d8d7202c203bc221000501d60c9800280e304a4001406d8d0e0b2a031c3630005018603681388017021c005402f8832049c50b4017815e075400b893e804f15740388075001e0242005c481006e009c017835700fa0dbc2ae944700160ba448281130d8a59cc04481d0804f157401383390296044c003402780c2009c09c802b0aba14fc093812903ba134a013c08700c2018c200802701b9018e03082e90d7e193c06e80070232263a030c0612ab6001a030c063001610dc0304063807a061c030c2590232001a02dc35700990166010848480af03d4414842a80a314a429b8446809b040c224404582a61122020c6b930760124081403b8aba0d8420b4023810e006e014801b0011007632580028037002c1654009805e0084004801500360104053880080370054004802118fe008400a80090fb600bc01180510012008401d8593036604440dd801b00b25ac40c2801c807700bc02880090376008c010804d030a24fc01d80590b4a06e4262850d021e210201dc50909f6069a011c02f002a002401080771001007622d80d300b5006e01084c708b6044200ac01d005e0144010804d05d2005426084c502e604ea00ac021001200bc028801d004600ec02281bd0e16303402682e9127e0444109801502e6284c00d82f6802b00bc028801d004600840228009002a00ec0de80f105950116017805100120074011803b00420134174893f0222084c0dd80b927fa130402285a518c648bc07d85da808b164c0cd88dc8077008402682e90222084c01785df04da169417b805927fa009407386ed09b9008e00e802f00a20024010804d2a2a083401d84c101a2008c0c2893f0b4a1bb40c281bb0042302c097810f00c5008e00e802f00a20834a8a8009004230340de87090e16003c509810f03320bda00ec009005e00840208045014e12940de4015801200bc0288021009a005409c81110422007409a892d0cad007600e80e905de05e200ec1bb265a15ec46e870b0b260eaa00ac02f00a2) (ReplayFast.packedGroup 6 0x4381bf0142003400580010006004c00389e709261cfc318880f0f8613bc4c28089000a27dc37593c313e6111406f83a50021001e001801320da603c00080a3071600dc05187190006003c00a84c11a9e4cc407685e101061084373870501f64b7433080090666144c003812d0a8900564d3803912fd004e00580010006279439f880f0f8613bc01a89828023051c05a40018016000c00880130002005c5ff8be10a1e4884c0d880f164e1f0c00a810909de1b9c1d38a6d090620aa00bc0030022004c000869f130e1adc27782ff051e003c001801f006a04ca000c001069a592c34f92dd301e41b4b8b84ef0dce00540998b0b026a022409281910b310006005800f002e0d3c40787c309de00643188001003e2c6c52f82ff25d100060058017069e203c3e184ef0032200c007850f10621bacc0d977d13e611141d2814100022c4a00cc00b010a296c287810330362c2200bc00b092612642438085179e050437589f88027046c008c003068a574c0098d4f266203b407e86e7099a004434f9831129e0acc02e401180162fcc5f08b27002200642a485130c31004e005800318b629e476d82ff060a004c5368039164d004e0058c5b1db60bfc53c84cd0dd61b9c00a8b1a801b00343738013002b04049ae844f0112027c03e848b0271004e00186e72662004c0a580150dd6301422a8b1e802b2fdc58a980f17f1004e0a589f10dd627ea006c0030296003400980a300720e2c4c04013801a004c0a58003014600e41c58a668027000c009834d001a1c642f284ef2e2e002c0078003029600e400f8a590aa2125a009c00d0296000c0518039071629a2006c00b0296000c00d80170016004c0a58313001a2c7c58185510e32125c6278014801b12bc08d800c8037002c4fd89e113fa30f44d440138016052c009801797ba30145908551258d004e005814b0626353c0068b1f16062c542a892b909564b7c422814109e61f84b6e8b0c801b002c0a585d1301e0bfc90e8ca317b6299c5fb82ed0fd60a24044854d033e004a001c14b001a0aa41a381fb00060c4c067942110ae4bc400b84d506b1005e005814b03f60d1c1dd8d4f26621b9c257963d002b008409a40038016040437f80030ab603b49ef80ef00d62212001c14b001a0aa4001814b06b207ec1a38bb71a79000e005814b06b20d1c21883bb00031bac0388101003e018c04a86450e06043408795cd00025fbc00140058296353c07680050042014a008c13d002d0036005800d07b600441218237002a008c402401580161cfc1ed4011801a090c005800d002a353c12883db09264fc440292f11256002c00683db092600546a7825127e2200c98d823700220d0403182972842090a008c00b001a00546a7825107b6090c00886eb088a0502008c00b018a1c5c05280b7001a08dc03883db01460ddc17a8663002209fa00ac00b07b6124c2a4814b0032006c1bb8663081e0aaca8f82370e6e1cf438b872106820312008c28300be02bc1eb80cb06f90036012873f1006003400880a50146009c90e802900e6007401b8387013a0052014c2bb0e7e200c3f0940b070e00646a7851f06d5009e0068011001e007c012873f10061f84213802728160dc400c8d4f0a3e0d6a013c00d0022003c00f80250e7e02940518073006e007423d8371002b0054049802a804b002c00680110762107419d8027003f02940518063003e02dc05940118022002c012926908390046090800d0a921cfc9348803100a497c3f092f115e20aec1c380191a9e24ac1b5400d8016003420e800d09260aec04a873f100a1f64322943d25e25efa006c025014649a400884930e7e02540af8805101e1ddc011842702060c441468ae101e601cc034800d01c5008e978871900450046005802524d20cec008802787aa34bc0af8099022a11d424c81b08023002c038803f0146040408183df051a1bfc0088a570316078a012c00b0a96152419d40238c8a5efa00fc063014a047c0558128803b050400cc14b034a006a00bc101079e15a40398141032e1bfc2279259152d005640287d910061f8445093a90cc60f2403c81710c760e940be400d82020f34227400b810e007400c8017001600540108023029a003412e82f71d26009c0128392801b007400a801f0192005c0d4802300420534017800d007a04441a8829f04c600a403f808f011a041c2f1807100cd00a600e8019004e126c03a401f802e008c010826704e6044200ac01d0aba0064006800b002a013a00ec06d0033005c00580a300b5005e00c801704b2051c0034019802e096400c81f1000d006600b80a30936002c1988017001600641d280a30936003412e836d036e01941e04019802e028c24d80a9002e0974051800d00160b3c1b6862d01d5005e00b8049001a002c00c849f0016005c024800d0032009c00f4019802e00b4005828f0032060c0c38175086203741b980910932121c06c84608033005c024800d0016117c013801d051e0a34005801700924f5c00c8029023212640058665066a026c08b4029802e0a3c146802d0232112a00cc055003202ba00ec00b002e01242ae933c803305a4332805501ed005e006800b0032005c08881270199005e00580190216157431680f1082a005a00cc00b0089005e149800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37969 : (runProg 6 (evenMask 217) (s37969,get4 s37969 0) p37969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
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
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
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
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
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
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h64 h70 h76 h78 h87 h90 h92 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37969 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R (R Z7368 u16 16) u30 30),(R u1 Z3 1)⟩,⟨(R Z1040 u92 92),(R Z5309 u127 127),(R Z7829 u64 64),(R Z1040 u92 92)⟩,⟨Z1882,(R Z5864 u126 126),Z1882,Z1882⟩,⟨(R u124 Z2662 124),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z206 1),Z4238,Z7463,(R u1 Z206 1)⟩,⟨(R u87 Z1197 87),(R Z5453 u127 127),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2055,Z6334,Z2055,Z2055⟩,⟨(R u87 Z2829 87),(R (R Z7006 u30 30) u70 70),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4556,Z7619,(R u107 (R u76 Z548 76) 107)⟩,⟨(R u26 Z1415 26),Z5681,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2235 107),(R Z6720 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3041 107),(R (R Z7178 u16 16) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5203,Z7719,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1660,Z5764,Z1660,Z1660⟩,⟨(R u49 Z2490 49),Z6835,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3464,(R Z7282 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3810,(R Z7401 u92 92),(R u65 Z31 65)⟩,⟨Z1095,Z5355,Z1095,Z1095⟩,⟨Z1939,(R Z6042 u70 70),Z1939,Z1939⟩,⟨(R u49 Z2692 49),(R Z6947 u70 70),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u87 Z340 87),Z4322,Z7504,(R u87 Z340 87)⟩,⟨(R u87 Z1229 87),Z5473,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2077,Z6422,Z2077,Z2077⟩,⟨(R Z2865 u64 64),Z7049,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4588 u127 127),(R Z7645 u92 92),(R u45 Z634 45)⟩,⟨Z1499,(R Z5701 u127 127),Z1499,Z1499⟩,⟨(R u45 Z2310 45),Z6751,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3121 45),(R Z7201 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z957 u23 23),Z5249,(R (R (R Z7740 u30 30) u64 64) u92 92),(R Z957 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5785 u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6855 u30 30) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3524,(R Z7303 u16 16),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z7423,(R u65 Z65 65)⟩,⟨Z1130,Z5376,Z1130,Z1130⟩,⟨Z1983,Z6182,Z1983,Z1983⟩,⟨Z2750,(R Z6971 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z369 8),Z4470,(R Z7545 u64 64),(R u8 Z369 8)⟩,⟨(R Z1304 u90 90),(R Z5493 u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6504,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2881,Z7078,Z2881,Z2881⟩⟩,⟨⟨(R u78 Z716 78),(R Z4648 u127 127),Z7663,(R u78 Z716 78)⟩,⟨Z1572,(R Z5724 u127 127),Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R Z6784 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3307 124),Z7233,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z992,Z5268,(R (R Z7768 u64 64) u92 92),Z992⟩,⟨Z1779,(R Z5810 u127 127),Z1779,Z1779⟩,⟨(R u113 Z2552 113),(R (R Z6892 u30 30) u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3618,(R Z7330 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3954,(R (R Z7444 u30 30) u92 92),(R u65 Z127 65)⟩,⟨(R u87 Z1180 87),Z5403,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2025,(R Z6288 u16 16),Z2025,Z2025⟩,⟨(R Z2786 u126 126),(R Z6990 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4510 u127 127),(R (R Z7588 u30 30) u92 92),(R u26 Z469 26)⟩,⟨Z1362,Z5659,Z1362,Z1362⟩,⟨Z2206,(R Z6586 u30 30),Z2206,Z2206⟩,⟨(R u113 Z2934 113),(R Z7138 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z773,(R Z4706 u127 127),(R Z7686 u64 64),Z773⟩,⟨(R u87 Z1606 87),Z5743,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6808 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3359,(R Z7251 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z1008,Z5287,(R Z7785 u30 30),Z1008⟩,⟨Z1849,(R (R Z5837 u126 126) u127 127),Z1849,Z1849⟩,⟨(R u113 Z2612 113),(R Z6915 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3680,(R Z7347 u16 16),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R Z7379 u16 16),(R u65 Z19 65)⟩,⟨(R Z1064 u23 23),Z5317,Z7837,(R Z1064 u23 23)⟩,⟨(R Z1888 u108 108),Z5964,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u124 Z2668 124),(R Z6935 u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4250 u127 127),Z7477,(R u65 Z233 65)⟩,⟨Z1201,Z5459,Z1201,Z1201⟩,⟨(R u8 Z2059 8),(R Z6346 u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2841,(R Z7012 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z557 107),Z4564,(R Z7632 u64 64),(R u107 Z557 107)⟩,⟨Z1477,(R Z5686 u127 127),Z1477,Z1477⟩,⟨(R u107 Z2239 107),(R Z6724 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3083 124),(R Z7186 u16 16),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5211,Z7724,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1667,Z5769,Z1667,Z1667⟩,⟨(R u113 Z2507 113),(R Z6842 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,Z7288,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,Z7408,(R u1 Z36 1)⟩,⟨Z1101,Z5359,Z1101,Z1101⟩,⟨Z1956,(R Z6054 u70 70),Z1956,Z1956⟩,⟨(R u113 Z2712 113),(R Z6959 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z344,Z4337,(R (R Z7522 u30 30) u92 92),Z344⟩,⟨(R u87 Z1236 87),(R Z5479 u126 126),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2083,(R Z6448 u64 64),Z2083,Z2083⟩,⟨Z2869,(R Z7056 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4608,(R Z7649 u92 92),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1510,Z5708,Z1510,Z1510⟩,⟨(R u109 Z2314 109),Z6758,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3179 u64 64),(R Z7218 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z962 u23 23),Z5253,(R (R Z7747 u64 64) u92 92),(R Z962 u23 23)⟩,⟨Z1754,Z5792,Z1754,Z1754⟩,⟨(R u49 Z2523 49),Z6863,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3564,(R Z7307 u16 16),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3875,Z7428,(R Z87 u70 70)⟩,⟨Z1139,(R Z5381 u127 127),Z1139,Z1139⟩,⟨(R Z1992 u70 70),(R Z6230 u64 64),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2763,(R Z6975 u70 70),Z2763,Z2763⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4480,(R Z7569 u30 30),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1310 26),(R Z5498 u127 127),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2155,Z6528,Z2155,Z2155⟩,⟨Z2885,(R Z7097 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R Z4668 u126 126),Z7669,(R u78 (R Z721 u70 70) 78)⟩,⟨Z1578,Z5728,Z1578,Z1578⟩,⟨(R u45 Z2331 45),Z6788,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3317,(R Z7237 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z996,Z5272,(R Z7772 u30 30),Z996⟩,⟨Z1784,Z5818,Z1784,Z1784⟩,⟨(R u113 Z2556 113),(R (R Z6900 u64 64) u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3633,(R (R Z7334 u16 16) u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z4206,(R Z7449 u92 92),Z141⟩,⟨(R u87 Z1184 87),(R Z5411 u127 127),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2035,Z6302,Z2035,Z2035⟩,⟨Z2795,(R (R Z6994 u70 70) u92 92),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z492 78),Z4520,(R Z7595 u92 92),(R u78 Z492 78)⟩,⟨Z1371,Z5664,Z1371,Z1371⟩,⟨(R u43 Z2214 43),(R (R Z6599 u30 30) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2956 26),(R (R Z7144 u30 30) u64 64),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),(R Z4718 u127 127),(R Z7691 u92 92),(R u78 (R u76 Z804 76) 78)⟩,⟨(R u87 Z1615 87),(R Z5749 u127 127),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6819 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3380,(R Z7257 u30 30),Z3380,Z3380⟩⟩,⟨⟨Z1019,Z5293,(R Z7789 u30 30),Z1019⟩,⟨Z1859,Z5843,Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R (R Z6919 u16 16) u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3688,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R Z7388 u16 16),(R u65 Z23 65)⟩,⟨(R u87 Z1070 87),Z5321,Z7843,(R u87 Z1070 87)⟩,⟨(R u45 Z1905 45),Z5984,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u124 Z2672 124),(R Z6939 u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u8 Z250 8),Z4265,Z7484,(R u8 Z250 8)⟩,⟨Z1216,Z5464,Z1216,Z1216⟩,⟨Z2063,Z6356,Z2063,Z2063⟩,⟨Z2847,(R Z7023 u70 70),Z2847,Z2847⟩⟩,⟨⟨(R u76 Z596 76),Z4572,Z7637,(R u76 Z596 76)⟩,⟨(R Z1490 u30 30),(R Z5691 u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2244 43),(R Z6732 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z7191,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z922,Z5215,(R Z7732 u64 64),Z922⟩,⟨(R Z1674 u92 92),Z5774,(R Z1674 u92 92),(R Z1674 u92 92)⟩,⟨(R u113 Z2511 113),(R (R Z6847 u64 64) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,(R Z7294 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R Z7413 u92 92),(R u1 Z40 1)⟩,⟨Z1108,Z5366,Z1108,Z1108⟩,⟨Z1964,(R (R Z6066 u30 30) u70 70),Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R Z6963 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4348,(R Z7528 u92 92),(R u8 Z354 8)⟩,⟨(R Z1253 u72 72),Z5483,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2092,(R Z6458 u30 30),Z2092,Z2092⟩,⟨Z2873,(R Z7062 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u109 Z663 109),(R Z4620 u127 127),(R Z7654 u30 30),(R u109 Z663 109)⟩,⟨Z1516,Z5712,Z1516,Z1516⟩,⟨(R u109 Z2319 109),(R (R Z6769 u16 16) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3183 u30 30),Z7223,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u87 Z979 87),Z5258,(R Z7757 u92 92),(R u87 Z979 87)⟩,⟨Z1769,(R Z5800 u126 126),Z1769,Z1769⟩,⟨(R u49 Z2527 49),Z6872,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3589,(R Z7317 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R Z7433 u64 64),(R u1 Z100 1)⟩,⟨(R Z1145 u70 70),(R Z5388 u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1996,(R Z6246 u16 16),Z1996,Z1996⟩,⟨Z2773,(R Z6980 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z414 1),Z4490,Z7574,(R u1 Z414 1)⟩,⟨(R u26 Z1317 26),(R Z5504 u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2178,(R Z6540 u92 92),Z2178,Z2178⟩,⟨Z2889,(R Z7109 u30 30),Z2889,Z2889⟩⟩,⟨⟨(R Z746 u16 16),(R Z4686 u126 126),Z7676,(R Z746 u16 16)⟩,⟨Z1585,Z5733,Z1585,Z1585⟩,⟨(R u45 Z2337 45),(R Z6796 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3322,Z7241,Z3322,Z3322⟩⟩,⟨⟨Z1000,Z5277,(R Z7777 u30 30),Z1000⟩,⟨(R u107 Z1818 107),Z5823,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,(R Z6905 u70 70),Z2575,Z2575⟩,⟨Z3652,(R Z7338 u16 16),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4214,(R Z7453 u30 30),(R u76 Z176 76)⟩,⟨(R u87 Z1188 87),Z5444,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2047,(R Z6310 u92 92),Z2047,Z2047⟩,⟨(R Z2811 u23 23),(R (R Z6998 u70 70) u92 92),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u78 Z503 78),Z4534,(R Z7599 u30 30),(R u78 Z503 78)⟩,⟨Z1399,Z5668,Z1399,Z1399⟩,⟨(R u43 Z2221 43),(R Z6672 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7159,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u76 Z810 76),Z5193,(R Z7697 u30 30),(R u76 Z810 76)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5755,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2457 u16 16),Z6823,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3392,(R Z7261 u30 30),Z3392,Z3392⟩⟩,⟨⟨Z1027,Z5298,(R (R Z7793 u30 30) u64 64),Z1027⟩,⟨Z1864,(R Z5849 u127 127),Z1864,Z1864⟩,⟨(R Z2649 u60 60),(R (R (R Z6923 u16 16) u30 30) u70 70),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3712,(R (R Z7358 u16 16) u92 92),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R (R Z7394 u16 16) u64 64),(R u65 Z27 65)⟩,⟨(R u87 Z1082 87),(R Z5326 u127 127),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1925 109),(R Z5996 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,(R Z6943 u70 70),Z2681,Z2681⟩⟩,⟨⟨Z300,Z4296,(R Z7491 u92 92),Z300⟩,⟨(R u8 Z1220 8),Z5468,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2067 8),Z6406,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2856,(R (R Z7033 u64 64) u70 70),Z2856,Z2856⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4584 u126 126),Z7641,(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1495,(R Z5696 u126 126),Z1495,Z1495⟩,⟨(R u45 Z2301 45),Z6740,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3108 45),Z7195,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z932,(R Z5220 u126 126),(R (R Z7736 u30 30) u92 92),Z932⟩,⟨Z1678,Z5779,Z1678,Z1678⟩,⟨(R u113 Z2515 113),(R Z6851 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,(R (R Z7298 u16 16) u30 30),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7419,(R u1 Z44 1)⟩,⟨Z1123,(R Z5372 u127 127),Z1123,Z1123⟩,⟨Z1972,(R (R Z6100 u64 64) u70 70),Z1972,Z1972⟩,⟨Z2731,(R Z6967 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z360 8),(R Z4362 u126 126),(R Z7534 u30 30),(R u8 Z360 8)⟩,⟨Z1293,Z5488,Z1293,Z1293⟩,⟨(R Z2099 u72 72),Z6478,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2877,Z7070,Z2877,Z2877⟩⟩,⟨⟨(R u78 Z703 78),Z4636,(R Z7658 u30 30),(R u78 Z703 78)⟩,⟨(R u78 Z1548 78),Z5718,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2323 109),(R Z6775 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3234 u64 64),(R Z7228 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z986,Z5263,(R (R Z7762 u64 64) u92 92),Z986⟩,⟨Z1773,(R Z5805 u126 126),Z1773,Z1773⟩,⟨(R u49 Z2532 49),(R Z6886 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,(R (R Z7323 u16 16) u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,Z7438,(R u65 Z117 65)⟩,⟨(R u87 Z1176 87),Z5392,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2020,(R Z6262 u16 16),Z2020,Z2020⟩,⟨(R Z2782 u126 126),(R Z6985 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4498,(R Z7578 u92 92),(R u65 Z446 65)⟩,⟨(R u26 Z1327 26),Z5655,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2202 u108 108),(R Z6556 u92 92),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u49 Z2902 49),Z7124,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z750,Z4694,(R Z7681 u64 64),Z750⟩,⟨(R u87 Z1600 87),Z5738,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2360 109),Z6803,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,Z7246,Z3337,Z3337⟩⟩,⟨⟨Z1004,Z5281,(R (R Z7781 u30 30) u64 64),Z1004⟩,⟨(R u107 Z1830 107),Z5828,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),(R Z6909 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3672,(R (R Z7342 u16 16) u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4228,(R Z7457 u30 30),(R Z190 u72 72)⟩,⟨(R u87 Z1193 87),Z5448,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2051,Z6320,Z2051,Z2051⟩,⟨(R u87 Z2817 87),(R (R Z7002 u30 30) u70 70),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4548 u126 126),(R Z7603 u30 30),(R u43 Z531 43)⟩,⟨(R Z1410 u92 92),Z5675,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2225 43),(R Z6714 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3018 43),(R Z7173 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u76 Z822 76),Z5199,(R Z7701 u30 30),(R u76 Z822 76)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5760 u127 127),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2481,(R Z6830 u30 30),Z2481,Z2481⟩,⟨Z3412,(R Z7271 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z1036 u92 92),Z5303,(R Z7807 u64 64),(R Z1036 u92 92)⟩,⟨Z1873,(R Z5856 u127 127),Z1873,Z1873⟩,⟨(R Z2653 u60 60),(R (R Z6927 u16 16) u70 70),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3721,(R (R Z7362 u16 16) u30 30),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R (R (R Z7369 u16 16) u30 30) u64 64),(R u1 Z4 1)⟩,⟨(R Z1041 u92 92),(R (R Z5312 u126 126) u127 127),Z7833,(R Z1041 u92 92)⟩,⟨(R Z1884 u108 108),(R Z5865 u127 127),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u124 Z2663 124),(R Z6932 u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z213 1),Z4240,Z7464,(R u1 Z213 1)⟩,⟨(R u87 Z1198 87),Z5454,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u8 Z2056 8),Z6336,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u87 Z2832 87),(R (R Z7007 u30 30) u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z551 107),Z4558,Z7627,(R u107 Z551 107)⟩,⟨Z1418,Z5682,Z1418,Z1418⟩,⟨(R u107 Z2236 107),(R (R Z6721 u70 70) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3045 107),(R (R Z7179 u16 16) u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5206 u126 126),Z7720,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1661,(R Z5766 u126 126),Z1661,Z1661⟩,⟨(R u49 Z2495 49),Z6836,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3465,Z7283,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,(R Z7402 u30 30),(R u65 Z32 65)⟩,⟨Z1096,Z5356,Z1096,Z1096⟩,⟨Z1943,(R Z6044 u70 70),Z1943,Z1943⟩,⟨(R u49 Z2694 49),(R (R Z6949 u70 70) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z341,Z4324,Z7506,Z341⟩,⟨(R u87 Z1231 87),Z5474,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2078,Z6430,Z2078,Z2078⟩,⟨(R Z2866 u64 64),Z7051,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4592,(R Z7646 u92 92),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1500,(R Z5703 u126 126),Z1500,Z1500⟩,⟨(R u45 Z2311 45),Z6752,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3150 109),Z7215,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z958 u23 23),Z5250,(R Z7742 u92 92),(R Z958 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5788 u126 126) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),Z6857,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3525,(R Z7304 u16 16),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R Z7424 u92 92),(R u65 Z69 65)⟩,⟨Z1132,Z5377,Z1132,Z1132⟩,⟨Z1986,Z6208,Z1986,Z1986⟩,⟨Z2751,(R (R Z6972 u70 70) u92 92),Z2751,Z2751⟩⟩,⟨⟨(R u8 Z372 8),Z4472,(R Z7560 u64 64),(R u8 Z372 8)⟩,⟨(R Z1305 u90 90),Z5494,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6512,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2882,Z7080,Z2882,Z2882⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z4650,(R Z7666 u64 64),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1573,Z5725,Z1573,Z1573⟩,⟨(R u109 Z2328 109),Z6785,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3308 124),Z7234,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z993,Z5269,(R Z7769 u30 30),Z993⟩,⟨Z1780,(R Z5812 u126 126),Z1780,Z1780⟩,⟨(R u113 Z2553 113),(R Z6893 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3619,(R (R Z7331 u16 16) u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3966 u126 126),(R Z7445 u92 92),(R u65 Z128 65)⟩,⟨(R u87 Z1181 87),(R Z5407 u127 127),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2026,Z6296,Z2026,Z2026⟩,⟨Z2787,(R (R Z6991 u64 64) u70 70),Z2787,Z2787⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4512 u127 127),(R Z7590 u92 92),(R (R Z481 u12 12) u14 14)⟩,⟨Z1363,(R Z5661 u126 126),Z1363,Z1363⟩,⟨(R u43 Z2210 43),(R Z6588 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2937 113),(R Z7139 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z774,(R Z4708 u127 127),(R Z7687 u64 64),Z774⟩,⟨(R u87 Z1609 87),(R Z5745 u126 126),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6809 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3372,(R Z7253 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z1009,Z5288,(R (R Z7786 u30 30) u64 64),Z1009⟩,⟨Z1850,Z5839,Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R (R Z6916 u64 64) u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3682,(R Z7349 u16 16),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R Z7384 u16 16),(R u65 Z20 65)⟩,⟨(R Z1065 u23 23),Z5318,(R Z7839 u64 64),(R Z1065 u23 23)⟩,⟨(R Z1889 u108 108),Z5972,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u124 Z2669 124),(R (R Z6936 u70 70) u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4252 u127 127),(R Z7478 u64 64),(R u65 Z237 65)⟩,⟨Z1212,Z5460,Z1212,Z1212⟩,⟨Z2060,(R Z6348 u64 64),Z2060,Z2060⟩,⟨Z2843,(R (R Z7015 u64 64) u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z558 107),Z4566,(R Z7633 u92 92),(R u107 Z558 107)⟩,⟨(R Z1487 u30 30),Z5687,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2240 107),(R Z6725 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3089 124),(R (R Z7187 u16 16) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u26 Z894 26),Z5212,Z7727,(R u26 Z894 26)⟩,⟨Z1671,Z5770,Z1671,Z1671⟩,⟨(R u113 Z2508 113),(R Z6843 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,(R Z7289 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R Z7410 u64 64),(R u1 Z37 1)⟩,⟨Z1102,(R Z5361 u126 126),Z1102,Z1102⟩,⟨Z1957,(R Z6056 u70 70),Z1957,Z1957⟩,⟨(R u113 Z2713 113),(R Z6960 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z345 87),Z4338,(R Z7525 u92 92),(R u87 Z345 87)⟩,⟨Z1238,(R Z5480 u127 127),Z1238,Z1238⟩,⟨Z2086,Z6452,Z2086,Z2086⟩,⟨Z2870,(R Z7057 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u109 Z657 109),(R Z4614 u126 126),(R Z7650 u92 92),(R u109 Z657 109)⟩,⟨Z1513,Z5709,Z1513,Z1513⟩,⟨(R u109 Z2315 109),Z6760,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7220,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u87 Z967 87),Z5254,(R Z7750 u92 92),(R u87 Z967 87)⟩,⟨Z1755,(R Z5795 u127 127),Z1755,Z1755⟩,⟨(R u49 Z2524 49),Z6869,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3574,(R Z7309 u16 16),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z7429,Z88⟩,⟨(R Z1142 u70 70),Z5382,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R Z1993 u70 70),(R Z6232 u64 64),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2764,(R Z6976 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4484,Z7570,(R (R u8 Z379 8) u16 16)⟩,⟨(R u26 Z1311 26),Z5499,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2175,(R Z6532 u64 64),Z2175,Z2175⟩,⟨Z2886,(R Z7098 u30 30),Z2886,Z2886⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4672 u127 127),Z7673,(R u78 (R Z722 u70 70) 78)⟩,⟨Z1579,(R Z5730 u126 126),Z1579,Z1579⟩,⟨(R u45 Z2332 45),Z6790,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3318,(R Z7238 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z997,Z5273,(R Z7774 u30 30),Z997⟩,⟨(R u43 Z1789 43),Z5819,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),(R (R Z6901 u16 16) u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3635,(R Z7335 u16 16),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4208,(R Z7450 u92 92),(R u8 Z160 8)⟩,⟨(R u87 Z1185 87),(R Z5414 u127 127),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2043,Z6304,Z2043,Z2043⟩,⟨Z2804,(R (R Z6995 u70 70) u92 92),Z2804,Z2804⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4524,(R (R Z7596 u64 64) u92 92),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1383,Z5665,Z1383,Z1383⟩,⟨(R u43 Z2216 43),(R (R Z6600 u30 30) u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u26 Z2965 26),Z7146,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4720 u127 127),(R Z7693 u92 92),(R u78 Z806 78)⟩,⟨(R Z1621 u127 127),(R (R Z5752 u126 126) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6820 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3384,(R Z7258 u30 30),Z3384,Z3384⟩⟩,⟨⟨Z1021,Z5294,(R (R Z7790 u30 30) u64 64),Z1021⟩,⟨Z1860,(R Z5845 u126 126),Z1860,Z1860⟩,⟨Z2626,(R (R Z6920 u16 16) u70 70),Z2626,Z2626⟩,⟨Z3707,(R (R Z7354 u16 16) u92 92),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R Z7389 u16 16),(R u65 Z24 65)⟩,⟨(R u87 Z1071 87),Z5322,(R Z7847 u64 64),(R u87 Z1071 87)⟩,⟨Z1913,Z5988,Z1913,Z1913⟩,⟨Z2673,(R Z6940 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u8 Z251 8),Z4267,(R Z7485 u64 64),(R u8 Z251 8)⟩,⟨(R u8 Z1217 8),Z5465,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2064 8),(R Z6364 u92 92),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2850,(R (R Z7026 u64 64) u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u76 Z602 76),Z4574,Z7638,(R u76 Z602 76)⟩,⟨Z1492,(R Z5692 u127 127),Z1492,Z1492⟩,⟨(R u43 Z2247 43),Z6736,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z7192 u92 92),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z925,Z5216,(R (R Z7733 u30 30) u92 92),Z925⟩,⟨Z1675,Z5775,Z1675,Z1675⟩,⟨(R u113 Z2512 113),(R Z6848 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,(R Z7295 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R Z7414 u30 30),(R u1 Z41 1)⟩,⟨Z1111,Z5367,Z1111,Z1111⟩,⟨Z1966,(R (R Z6068 u30 30) u70 70),Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R Z6964 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4350,(R (R Z7530 u64 64) u92 92),(R u8 Z356 8)⟩,⟨Z1254,Z5484,Z1254,Z1254⟩,⟨Z2096,(R Z6460 u30 30),Z2096,Z2096⟩,⟨Z2874,(R Z7064 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u109 Z664 109),Z4626,(R Z7655 u30 30),(R u109 Z664 109)⟩,⟨Z1517,Z5713,Z1517,Z1517⟩,⟨(R u109 Z2320 109),(R (R Z6770 u16 16) u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7225,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u87 Z980 87),Z5259,(R (R Z7758 u64 64) u92 92),(R u87 Z980 87)⟩,⟨Z1770,(R Z5801 u127 127),Z1770,Z1770⟩,⟨(R u49 Z2528 49),(R Z6873 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3591,(R (R Z7319 u16 16) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3880,(R Z7434 u92 92),(R u1 Z102 1)⟩,⟨(R Z1146 u70 70),(R Z5389 u127 127),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2006,(R Z6248 u16 16),Z2006,Z2006⟩,⟨Z2776,(R (R Z6981 u64 64) u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),Z4492,Z7575,(R u65 Z434 65)⟩,⟨(R u26 Z1321 26),(R Z5505 u127 127),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2180,(R Z6548 u92 92),Z2180,Z2180⟩,⟨Z2891,Z7112,Z2891,Z2891⟩⟩,⟨⟨(R Z747 u16 16),(R Z4688 u126 126),(R Z7677 u64 64),(R Z747 u16 16)⟩,⟨Z1588,Z5734,Z1588,Z1588⟩,⟨(R u109 Z2356 109),(R Z6797 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3325,Z7242,Z3325,Z3325⟩⟩,⟨⟨Z1001,Z5278,(R Z7778 u30 30),Z1001⟩,⟨(R u107 Z1819 107),Z5824,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),(R Z6906 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3654,(R Z7339 u16 16),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4216,(R Z7454 u30 30),(R u76 Z181 76)⟩,⟨(R u87 Z1189 87),Z5445,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2048,(R Z6312 u92 92),Z2048,Z2048⟩,⟨(R Z2812 u23 23),(R (R Z6999 u70 70) u92 92),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z512,Z4536,(R Z7600 u30 30),Z512⟩,⟨(R Z1407 u92 92),(R Z5670 u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2222 43),(R Z6708 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,Z7160,Z2999,Z2999⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),Z5196,(R Z7698 u30 30),(R u78 (R u76 Z815 76) 78)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5756,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6824,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3395,(R Z7263 u30 30),Z3395,Z3395⟩⟩,⟨⟨Z1028,Z5299,(R (R Z7795 u30 30) u64 64),Z1028⟩,⟨Z1866,(R (R Z5852 u126 126) u127 127),Z1866,Z1866⟩,⟨(R Z2650 u60 60),(R (R Z6924 u16 16) u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3713,(R (R Z7359 u16 16) u92 92),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,(R (R Z7397 u16 16) u64 64),(R u65 Z28 65)⟩,⟨(R u87 Z1083 87),Z5352,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1930 109),Z6006,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R Z6944 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4308 u126 126),(R Z7492 u30 30),(R u8 Z302 8)⟩,⟨(R u8 Z1221 8),Z5469,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2068 8),(R Z6410 u92 92),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2859,(R (R Z7035 u64 64) u70 70),Z2859,Z2859⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z4585 u127 127),(R Z7642 u64 64),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z1496,(R Z5697 u127 127),Z1496,Z1496⟩,⟨(R u45 Z2307 45),Z6742,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3115 45),Z7196,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z933 u90 90),(R Z5221 u127 127),(R (R Z7737 u30 30) u92 92),(R Z933 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5781 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6852 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3517,(R Z7299 u16 16),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,Z7420,(R u1 Z45 1)⟩,⟨Z1125,Z5373,Z1125,Z1125⟩,⟨Z1975,(R Z6105 u16 16),Z1975,Z1975⟩,⟨Z2734,(R Z6968 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z363 8),(R Z4364 u126 126),(R Z7535 u30 30),(R u8 Z363 8)⟩,⟨Z1296,Z5489,Z1296,Z1296⟩,⟨(R Z2100 u72 72),(R Z6490 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2878,(R Z7072 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z709 78),(R Z4642 u126 126),(R (R Z7659 u30 30) u64 64),(R u78 Z709 78)⟩,⟨(R u78 Z1553 78),Z5719,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2324 109),Z6779,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3235 u64 64),(R Z7229 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z989,Z5264,(R Z7763 u92 92),Z989⟩,⟨Z1774,(R Z5806 u127 127),Z1774,Z1774⟩,⟨(R u113 Z2549 113),(R Z6888 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,(R Z7325 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,Z7440,(R u65 Z118 65)⟩,⟨(R u87 Z1177 87),(R Z5396 u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2021,(R Z6264 u16 16),Z2021,Z2021⟩,⟨Z2783,(R Z6986 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z449 65),Z4500,(R Z7579 u30 30),(R u65 Z449 65)⟩,⟨(R (R u26 Z1329 26) u30 30),Z5656,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R Z2203 u108 108),(R Z6560 u92 92),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u113 Z2921 113),(R Z7129 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z755,Z4696,Z7682,Z755⟩,⟨Z1601,Z5739,Z1601,Z1601⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6805 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3351,(R Z7247 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z1005,(R Z5283 u126 126),(R Z7782 u30 30),Z1005⟩,⟨Z1833,(R Z5830 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R Z6910 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3675,(R (R Z7343 u16 16) u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z194,Z4232,(R Z7458 u30 30),Z194⟩,⟨(R u87 Z1194 87),Z5449,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2052,Z6326,Z2052,Z2052⟩,⟨Z2819,(R (R Z7003 u30 30) u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4550 u127 127),(R (R Z7604 u30 30) u64 64),(R u107 (R u76 Z542 76) 107)⟩,⟨(R Z1411 u92 92),Z5676,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2232 107),(R (R Z6715 u16 16) u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7175 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5200,(R Z7703 u30 30),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1653,Z5761,Z1653,Z1653⟩,⟨(R Z2482 u108 108),Z6832,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3460,Z7274,Z3460,Z3460⟩⟩,⟨⟨(R Z1037 u92 92),(R Z5305 u126 126),(R Z7811 u64 64),(R Z1037 u92 92)⟩,⟨Z1875,(R Z5858 u126 126),Z1875,Z1875⟩,⟨(R Z2654 u60 60),(R (R Z6928 u16 16) u70 70),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3733,(R (R Z7363 u16 16) u30 30),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R Z7373 u16 16),(R u1 Z8 1)⟩,⟨Z1042,Z5315,Z7834,Z1042⟩,⟨(R Z1885 u108 108),(R (R Z5868 u126 126) u127 127),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u124 Z2665 124),(R Z6933 u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4246 u126 126),(R Z7467 u64 64),(R u65 Z231 65)⟩,⟨(R u87 Z1199 87),Z5457,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2057,Z6342,Z2057,Z2057⟩,⟨(R Z2834 u127 127),(R (R (R Z7008 u30 30) u64 64) u70 70),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u107 Z554 107),Z4560,Z7628,(R u107 Z554 107)⟩,⟨(R u26 Z1424 26),Z5683,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2237 107),(R (R Z6722 u30 30) u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3079 124),(R Z7180 u16 16),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5207 u127 127),Z7721,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1665,(R Z5767 u127 127),Z1665,Z1665⟩,⟨(R u49 Z2505 49),(R (R Z6839 u30 30) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3467,Z7284,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,Z7405,(R u65 Z34 65)⟩,⟨Z1098,Z5357,Z1098,Z1098⟩,⟨Z1949,(R Z6050 u70 70),Z1949,Z1949⟩,⟨(R u49 Z2700 49),(R (R Z6950 u30 30) u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u87 Z342 87),Z4334,Z7507,(R u87 Z342 87)⟩,⟨(R u87 Z1232 87),Z5475,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2080,Z6436,Z2080,Z2080⟩,⟨Z2867,(R Z7053 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4598,(R Z7647 u92 92),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1501,(R Z5704 u127 127),Z1501,Z1501⟩,⟨(R u45 Z2312 45),(R Z6755 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3151 109),Z7216,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z959 u23 23),Z5251,(R Z7744 u92 92),(R Z959 u23 23)⟩,⟨Z1731,Z5789,Z1731,Z1731⟩,⟨(R u113 Z2521 113),Z6858,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3545,(R Z7305 u16 16),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R Z7425 u30 30),(R u65 Z70 65)⟩,⟨Z1134,Z5378,Z1134,Z1134⟩,⟨Z1990,Z6212,Z1990,Z1990⟩,⟨Z2754,(R (R Z6973 u30 30) u70 70),Z2754,Z2754⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4474,Z7567,(R (R u8 Z375 8) u16 16)⟩,⟨Z1306,Z5495,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6520,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2883,(R Z7086 u30 30),Z2883,Z2883⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4652,Z7667,(R u78 (R Z719 u70 70) 78)⟩,⟨Z1575,Z5726,Z1575,Z1575⟩,⟨Z2329,Z6786,Z2329,Z2329⟩,⟨(R u124 Z3309 124),Z7235,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z994,Z5270,(R Z7770 u30 30),Z994⟩,⟨Z1781,(R Z5813 u127 127),Z1781,Z1781⟩,⟨(R u113 Z2554 113),(R Z6895 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3620,(R Z7332 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4192,(R Z7447 u92 92),(R u65 Z130 65)⟩,⟨(R u87 Z1182 87),Z5408,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2029,Z6298,Z2029,Z2029⟩,⟨Z2789,(R (R (R Z6992 u30 30) u70 70) u92 92),Z2789,Z2789⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4514,(R Z7592 u92 92),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1365,(R Z5662 u127 127),Z1365,Z1365⟩,⟨(R u43 Z2212 43),(R (R Z6597 u30 30) u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,(R Z7140 u30 30),Z2942,Z2942⟩⟩,⟨⟨Z775,(R Z4714 u126 126),(R (R Z7688 u30 30) u92 92),Z775⟩,⟨Z1610,(R Z5746 u127 127),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6812,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3375,(R Z7255 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z1016,(R Z5290 u126 126),(R Z7787 u30 30),Z1016⟩,⟨Z1853,(R Z5841 u126 126),Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R (R Z6917 u16 16) u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3684,(R Z7351 u16 16),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z7385 u16 16),(R u65 Z21 65)⟩,⟨Z1067,Z5319,(R Z7841 u64 64),Z1067⟩,⟨Z1890,Z5976,Z1890,Z1890⟩,⟨Z2670,(R (R Z6937 u30 30) u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z239 65),Z4254,(R Z7482 u64 64),(R u65 Z239 65)⟩,⟨(R u8 Z1213 8),(R Z5462 u126 126),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2061,Z6350,Z2061,Z2061⟩,⟨Z2844,(R Z7018 u70 70),Z2844,Z2844⟩⟩,⟨⟨(R u76 Z592 76),Z4568,(R Z7634 u30 30),(R u76 Z592 76)⟩,⟨(R Z1488 u30 30),Z5688,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z6727 u70 70),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7189,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z906,Z5213,Z7728,Z906⟩,⟨(R Z1672 u92 92),(R Z5772 u126 126),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2509 113),(R Z6844 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,(R Z7292 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,Z7411,(R u1 Z38 1)⟩,⟨Z1105,(R Z5362 u127 127),Z1105,Z1105⟩,⟨Z1959,(R (R Z6062 u70 70) u92 92),Z1959,Z1959⟩,⟨(R u113 Z2714 113),(R (R Z6961 u70 70) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4340,(R Z7526 u92 92),(R u87 Z346 87)⟩,⟨Z1240,Z5481,Z1240,Z1240⟩,⟨Z2087,(R Z6454 u92 92),Z2087,Z2087⟩,⟨Z2871,(R (R Z7058 u16 16) u92 92),Z2871,Z2871⟩⟩,⟨⟨(R u109 Z659 109),(R Z4616 u126 126),(R (R Z7651 u64 64) u92 92),(R u109 Z659 109)⟩,⟨Z1514,Z5710,Z1514,Z1514⟩,⟨(R u109 Z2316 109),(R Z6766 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7221,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u87 Z968 87),(R Z5256 u126 126),(R Z7754 u92 92),(R u87 Z968 87)⟩,⟨Z1756,Z5797,Z1756,Z1756⟩,⟨(R u49 Z2525 49),Z6870,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3575,(R (R Z7310 u16 16) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3877,Z7430,(R u1 Z89 1)⟩,⟨Z1143,Z5384,Z1143,Z1143⟩,⟨(R Z1994 u70 70),(R Z6236 u16 16),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2770,(R Z6978 u70 70),Z2770,Z2770⟩⟩,⟨⟨Z406,Z4486,Z7571,Z406⟩,⟨(R u26 Z1315 26),(R Z5501 u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2176,(R (R Z6534 u30 30) u92 92),Z2176,Z2176⟩,⟨Z2887,Z7103,Z2887,Z2887⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z4676,Z7674,(R u78 (R Z723 u70 70) 78)⟩,⟨Z1582,(R Z5731 u127 127),Z1582,Z1582⟩,⟨(R u45 Z2334 45),(R Z6792 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3319,(R Z7239 u30 30),Z3319,Z3319⟩⟩,⟨⟨Z998,(R Z5275 u126 126),(R (R Z7775 u30 30) u64 64),Z998⟩,⟨(R u43 Z1792 43),(R Z5821 u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2558 113),(R Z6902 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,(R Z7336 u16 16),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4210,(R Z7451 u92 92),(R Z165 u12 12)⟩,⟨(R u87 Z1186 87),(R (R Z5417 u126 126) u127 127),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2044,Z6306,Z2044,Z2044⟩,⟨(R Z2809 u23 23),(R (R Z6996 u70 70) u92 92),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4530,(R Z7597 u30 30),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1385,Z5666,Z1385,Z1385⟩,⟨(R u43 Z2217 43),(R Z6626 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z2975 124),Z7149,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z4730 u126 126) u127 127),(R Z7695 u92 92),(R u78 Z807 78)⟩,⟨Z1625,Z5753,Z1625,Z1625⟩,⟨Z2435,Z6821,Z2435,Z2435⟩,⟨Z3385,(R Z7259 u30 30),Z3385,Z3385⟩⟩,⟨⟨Z1022,(R Z5296 u126 126),(R Z7791 u30 30),Z1022⟩,⟨Z1862,(R Z5846 u127 127),Z1862,Z1862⟩,⟨Z2628,(R (R Z6921 u16 16) u70 70),Z2628,Z2628⟩,⟨Z3708,(R (R Z7356 u16 16) u92 92),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R Z7392 u16 16),(R u65 Z25 65)⟩,⟨(R u87 Z1072 87),Z5323,(R Z7851 u64 64),(R u87 Z1072 87)⟩,⟨(R u109 Z1918 109),(R Z5992 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2674 124),(R Z6941 u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u8 Z263 8),Z4268,(R Z7488 u64 64),(R u8 Z263 8)⟩,⟨(R u8 Z1218 8),Z5466,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2065 8),Z6402,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2852,(R Z7031 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4576,Z7639,(R (R u76 Z613 76) u108 108)⟩,⟨Z1493,Z5693,Z1493,Z1493⟩,⟨(R u45 Z2299 45),(R Z6738 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7193 u30 30),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z930 u90 90),Z5217,(R (R Z7734 u30 30) u92 92),(R Z930 u90 90)⟩,⟨(R Z1676 u92 92),(R Z5777 u126 126),(R Z1676 u92 92),(R Z1676 u92 92)⟩,⟨(R u113 Z2513 113),(R Z6849 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3501,(R Z7296 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,Z7415,(R u1 Z42 1)⟩,⟨Z1114,Z5368,Z1114,Z1114⟩,⟨Z1967,(R Z6088 u70 70),Z1967,Z1967⟩,⟨(R u113 Z2725 113),(R Z6965 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4352,(R Z7531 u30 30),(R u8 Z357 8)⟩,⟨(R u26 Z1255 26),(R Z5486 u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2097 u72 72),Z6462,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2875,(R Z7065 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z698 78),Z4628,(R Z7656 u30 30),(R u78 Z698 78)⟩,⟨Z1518,(R Z5715 u126 126),Z1518,Z1518⟩,⟨(R u109 Z2321 109),(R Z6771 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3226,(R Z7226 u64 64),Z3226,Z3226⟩⟩,⟨⟨(R u87 Z981 87),Z5260,(R Z7759 u92 92),(R u87 Z981 87)⟩,⟨Z1771,Z5802,Z1771,Z1771⟩,⟨(R u49 Z2529 49),(R Z6877 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3595,(R Z7320 u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R Z7435 u30 30),(R u65 Z115 65)⟩,⟨(R Z1147 u70 70),Z5390,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2017,(R (R Z6254 u16 16) u92 92),Z2017,Z2017⟩,⟨Z2779,(R (R Z6982 u70 70) u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z437 65),Z4494,Z7576,(R u65 Z437 65)⟩,⟨(R u26 Z1322 26),(R (R Z5508 u126 126) u127 127),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2200,(R Z6552 u92 92),Z2200,Z2200⟩,⟨Z2892,Z7114,Z2892,Z2892⟩⟩,⟨⟨(R Z748 u16 16),(R Z4690 u127 127),Z7678,(R Z748 u16 16)⟩,⟨Z1591,(R Z5736 u126 126),Z1591,Z1591⟩,⟨(R u109 Z2357 109),Z6800,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3326,Z7243,Z3326,Z3326⟩⟩,⟨⟨Z1002,Z5279,(R Z7779 u30 30),Z1002⟩,⟨(R u107 Z1827 107),(R Z5826 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R (R Z6907 u70 70) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3670,(R Z7340 u16 16),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4220,(R Z7455 u30 30),(R u76 Z182 76)⟩,⟨(R u87 Z1190 87),Z5446,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2049,(R Z6314 u30 30),Z2049,Z2049⟩,⟨(R Z2813 u23 23),(R (R (R Z7000 u64 64) u70 70) u92 92),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u43 Z525 43),Z4540,(R Z7601 u30 30),(R u43 Z525 43)⟩,⟨(R Z1408 u92 92),(R Z5671 u127 127),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2223 43),(R Z6712 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3011 43),(R Z7162 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),Z5197,(R Z7699 u30 30),(R u78 (R u76 Z816 76) 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5757,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6825,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3397,(R (R Z7264 u30 30) u64 64),Z3397,Z3397⟩⟩,⟨⟨Z1031,(R Z5301 u126 126),(R (R Z7796 u30 30) u64 64),Z1031⟩,⟨Z1867,Z5853,Z1867,Z1867⟩,⟨Z2651,(R (R Z6925 u16 16) u70 70),Z2651,Z2651⟩,⟨Z3716,(R (R Z7360 u16 16) u92 92),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3799,Z7398,(R u65 Z29 65)⟩,⟨(R u87 Z1084 87),Z5353,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u109 Z1931 109),Z6008,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2687 49),(R (R Z6945 u64 64) u70 70),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4310 u127 127),(R Z7502 u92 92),(R u8 Z309 8)⟩,⟨(R Z1223 u23 23),(R Z5471 u126 126),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u8 Z2069 8),(R Z6414 u30 30),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2861 u64 64),(R (R Z7036 u64 64) u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z4586 u127 127),(R (R Z7643 u30 30) u92 92),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1497,Z5698,Z1497,Z1497⟩,⟨(R u45 Z2308 45),Z6744,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3117 45),Z7198,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z934 u90 90),Z5247,(R (R Z7738 u30 30) u92 92),(R Z934 u90 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5782 u127 127),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6853 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3519,(R Z7301 u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,Z7421,(R u65 Z63 65)⟩,⟨Z1126,Z5374,Z1126,Z1126⟩,⟨Z1980,(R Z6108 u16 16),Z1980,Z1980⟩,⟨Z2748,(R Z6969 u70 70),Z2748,Z2748⟩⟩,⟨⟨(R u8 Z365 8),(R Z4366 u127 127),(R Z7536 u30 30),(R u8 Z365 8)⟩,⟨(R Z1301 u90 90),Z5490,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2101 u72 72),(R Z6492 u64 64),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2879,(R Z7073 u30 30),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z710 78),(R Z4644 u126 126),Z7661,(R u78 Z710 78)⟩,⟨(R u78 Z1559 78),Z5720,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2325 109),Z6781,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3236 u64 64),Z7231,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z990,(R Z5266 u126 126),(R Z7764 u92 92),Z990⟩,⟨Z1775,Z5807,Z1775,Z1775⟩,⟨(R u113 Z2550 113),(R Z6889 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,(R Z7327 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,Z7442,(R u65 Z125 65)⟩,⟨(R u87 Z1178 87),Z5398,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2022,(R Z6272 u16 16),Z2022,Z2022⟩,⟨(R Z2784 u126 126),(R Z6987 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z455,(R Z4506 u126 126),Z7584,Z455⟩,⟨Z1360,Z5657,Z1360,Z1360⟩,⟨(R Z2204 u108 108),(R Z6562 u92 92),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u113 Z2924 113),(R Z7131 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z758,(R Z4702 u126 126),Z7683,Z758⟩,⟨(R u87 Z1603 87),(R Z5741 u126 126),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6806,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3352,(R (R Z7248 u30 30) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z1006,(R Z5284 u127 127),(R Z7783 u30 30),Z1006⟩,⟨Z1837,(R Z5831 u127 127),Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z6912 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3677,(R (R Z7344 u16 16) u30 30),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4234,(R Z7459 u30 30),(R u1 Z195 1)⟩,⟨(R u87 Z1195 87),Z5450,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u8 Z2053 8),Z6328,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u87 Z2820 87),(R (R Z7004 u30 30) u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4552 u127 127),Z7608,(R u107 (R u76 Z545 76) 107)⟩,⟨Z1412,(R Z5678 u126 126),Z1412,Z1412⟩,⟨(R u107 Z2233 107),(R Z6718 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7176 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5201,(R (R Z7704 u30 30) u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1654,Z5762,Z1654,Z1654⟩,⟨(R Z2483 u108 108),Z6833,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3462,Z7279,Z3462,Z3462⟩⟩,⟨⟨Z1038,(R Z5306 u127 127),(R Z7816 u64 64),Z1038⟩,⟨Z1876,(R Z5859 u127 127),Z1876,Z1876⟩,⟨(R u124 Z2659 124),(R (R Z6929 u16 16) u70 70),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3735,(R (R Z7364 u16 16) u30 30),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R Z7374 u16 16),(R u1 Z18 1)⟩,⟨(R Z1063 u23 23),Z5316,(R Z7836 u64 64),(R Z1063 u23 23)⟩,⟨(R Z1887 u108 108),(R (R Z5871 u126 126) u127 127),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2666,(R Z6934 u70 70),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z232 65),(R Z4248 u126 126),Z7475,(R u65 Z232 65)⟩,⟨(R u87 Z1200 87),Z5458,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u8 Z2058 8),Z6344,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2840,(R Z7010 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z556 107),Z4562,(R Z7629 u64 64),(R u107 Z556 107)⟩,⟨Z1466,(R Z5685 u126 126),Z1466,Z1466⟩,⟨(R u107 Z2238 107),(R Z6723 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3080 124),(R Z7184 u16 16),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5210,Z7723,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1666,Z5768,Z1666,Z1666⟩,⟨(R u113 Z2506 113),(R Z6840 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,Z7287,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z7406,Z35⟩,⟨Z1099,Z5358,Z1099,Z1099⟩,⟨Z1955,(R Z6052 u70 70),Z1955,Z1955⟩,⟨(R u113 Z2708 113),(R Z6955 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4336,(R Z7511 u64 64),(R u87 Z343 87)⟩,⟨(R u87 Z1234 87),Z5477,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2081,Z6442,Z2081,Z2081⟩,⟨Z2868,(R Z7054 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4604,(R Z7648 u92 92),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1509,(R (R Z5707 u126 126) u127 127),Z1509,Z1509⟩,⟨(R u109 Z2313 109),Z6756,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7217 u92 92),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z960,Z5252,(R Z7746 u92 92),Z960⟩,⟨Z1742,Z5791,Z1742,Z1742⟩,⟨Z2522,(R Z6862 u64 64),Z2522,Z2522⟩,⟨Z3551,(R (R Z7306 u16 16) u64 64),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,Z7426,(R u65 Z71 65)⟩,⟨Z1136,(R Z5380 u126 126),Z1136,Z1136⟩,⟨(R Z1991 u70 70),Z6216,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2757,(R Z6974 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4476,(R Z7568 u92 92),(R (R u8 Z377 8) u16 16)⟩,⟨(R u26 Z1309 26),(R Z5497 u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6526,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2884,Z7087,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z720 78),Z4656,Z7668,(R u78 Z720 78)⟩,⟨Z1576,Z5727,Z1576,Z1576⟩,⟨(R u45 Z2330 45),Z6787,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7236,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z995,Z5271,(R Z7771 u30 30),Z995⟩,⟨Z1782,(R (R Z5816 u126 126) u127 127),Z1782,Z1782⟩,⟨(R u113 Z2555 113),(R Z6897 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3632,(R (R Z7333 u16 16) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z139,Z4196,(R Z7448 u92 92),Z139⟩,⟨(R u87 Z1183 87),(R Z5410 u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2032,Z6300,Z2032,Z2032⟩,⟨Z2792,(R (R Z6993 u70 70) u92 92),Z2792,Z2792⟩⟩,⟨⟨(R u76 Z489 76),Z4516,(R Z7593 u92 92),(R u76 Z489 76)⟩,⟨Z1366,Z5663,Z1366,Z1366⟩,⟨(R u43 Z2213 43),(R (R Z6598 u30 30) u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,(R Z7141 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z776,(R Z4716 u126 126),(R Z7689 u92 92),Z776⟩,⟨(R u87 Z1612 87),(R Z5748 u126 126),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6818,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3378,(R (R Z7256 u64 64) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z1018,(R Z5291 u127 127),(R Z7788 u30 30),Z1018⟩,⟨Z1856,(R Z5842 u127 127),Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R (R Z6918 u16 16) u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3686,(R (R Z7352 u16 16) u64 64),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R (R Z7387 u16 16) u64 64),(R u65 Z22 65)⟩,⟨(R Z1068 u23 23),Z5320,(R Z7842 u64 64),(R Z1068 u23 23)⟩,⟨(R u45 Z1892 45),Z5978,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2671 124),(R Z6938 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z244 u70 70),Z4256,Z7483,(R Z244 u70 70)⟩,⟨(R u8 Z1215 8),(R Z5463 u127 127),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2062 8),Z6354,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2846,(R (R Z7021 u64 64) u70 70),Z2846,Z2846⟩⟩,⟨⟨(R u76 Z593 76),Z4570,Z7636,(R u76 Z593 76)⟩,⟨(R Z1489 u30 30),Z5689,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2243 43),(R (R Z6730 u64 64) u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z7190,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z921,Z5214,(R Z7729 u64 64),Z921⟩,⟨(R Z1673 u92 92),(R Z5773 u127 127),(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u113 Z2510 113),(R Z6845 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3496,(R Z7293 u16 16),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,Z7412,(R u1 Z39 1)⟩,⟨Z1107,Z5363,Z1107,Z1107⟩,⟨Z1962,(R (R Z6064 u70 70) u92 92),Z1962,Z1962⟩,⟨(R u113 Z2718 113),(R (R Z6962 u30 30) u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z348 u72 72),Z4344,(R Z7527 u92 92),(R Z348 u72 72)⟩,⟨Z1242,Z5482,Z1242,Z1242⟩,⟨Z2089,(R Z6456 u92 92),Z2089,Z2089⟩,⟨Z2872,(R (R Z7059 u16 16) u30 30),Z2872,Z2872⟩⟩,⟨⟨(R u109 Z660 109),(R Z4618 u127 127),(R Z7653 u30 30),(R u109 Z660 109)⟩,⟨Z1515,Z5711,Z1515,Z1515⟩,⟨(R u109 Z2317 109),(R Z6767 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7222,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u87 Z969 87),(R Z5257 u127 127),(R Z7755 u92 92),(R u87 Z969 87)⟩,⟨Z1768,Z5798,Z1768,Z1768⟩,⟨(R u49 Z2526 49),Z6871,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3578,(R Z7316 u16 16),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,Z7432,(R u1 Z91 1)⟩,⟨(R Z1144 u70 70),Z5385,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z1995 u70 70),(R Z6242 u16 16),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2772,(R Z6979 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z408 1),Z4488,Z7572,(R u1 Z408 1)⟩,⟨(R u26 Z1316 26),(R Z5502 u127 127),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2177,(R (R Z6536 u30 30) u92 92),Z2177,Z2177⟩,⟨Z2888,(R Z7108 u92 92),Z2888,Z2888⟩⟩,⟨⟨Z724,Z4678,Z7675,Z724⟩,⟨Z1584,Z5732,Z1584,Z1584⟩,⟨(R u45 Z2335 45),Z6794,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3320,Z7240,Z3320,Z3320⟩⟩,⟨⟨Z999,(R Z5276 u127 127),(R Z7776 u30 30),Z999⟩,⟨(R u107 Z1815 107),(R Z5822 u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,(R Z6904 u70 70),Z2574,Z2574⟩,⟨Z3641,(R Z7337 u16 16),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4212,(R (R Z7452 u64 64) u92 92),(R u76 Z175 76)⟩,⟨(R u87 Z1187 87),Z5443,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2046,Z6308,Z2046,Z2046⟩,⟨(R Z2810 u23 23),(R (R Z6997 u70 70) u92 92),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u76 Z500 76),Z4532,(R Z7598 u30 30),(R u76 Z500 76)⟩,⟨Z1397,Z5667,Z1397,Z1397⟩,⟨(R u43 Z2218 43),(R Z6628 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z2986 124),(R Z7151 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u76 Z809 76),(R (R Z4732 u126 126) u127 127),(R (R Z7696 u64 64) u92 92),(R u76 Z809 76)⟩,⟨Z1630,Z5754,Z1630,Z1630⟩,⟨(R Z2456 u64 64),Z6822,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3388,(R Z7260 u30 30),Z3388,Z3388⟩⟩,⟨⟨Z1025,(R Z5297 u127 127),(R Z7792 u30 30),Z1025⟩,⟨Z1863,(R Z5848 u126 126),Z1863,Z1863⟩,⟨Z2647,(R (R (R Z6922 u16 16) u70 70) u92 92),Z2647,Z2647⟩,⟨Z3710,(R (R Z7357 u16 16) u92 92),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R Z7393 u16 16),(R u65 Z26 65)⟩,⟨Z1077,(R Z5325 u126 126),Z1077,Z1077⟩,⟨(R u109 Z1924 109),(R Z5994 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2677,(R Z6942 u70 70),Z2677,Z2677⟩⟩,⟨⟨(R Z272 u14 14),Z4270,Z7489,(R Z272 u14 14)⟩,⟨Z1219,Z5467,Z1219,Z1219⟩,⟨Z2066,Z6404,Z2066,Z2066⟩,⟨Z2853,(R Z7032 u70 70),Z2853,Z2853⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R Z4582 u126 126),Z7640,(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z1494,Z5694,Z1494,Z1494⟩,⟨(R u45 Z2300 45),(R Z6739 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,Z7194,Z3105,Z3105⟩⟩,⟨⟨(R Z931 u90 90),Z5218,(R (R Z7735 u30 30) u92 92),(R Z931 u90 90)⟩,⟨(R Z1677 u92 92),(R Z5778 u127 127),(R Z1677 u92 92),(R Z1677 u92 92)⟩,⟨(R u113 Z2514 113),(R Z6850 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,(R (R Z7297 u16 16) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,Z7417,(R u1 Z43 1)⟩,⟨Z1122,(R Z5371 u126 126),Z1122,Z1122⟩,⟨Z1969,(R (R Z6098 u64 64) u70 70),Z1969,Z1969⟩,⟨(R u113 Z2726 113),(R Z6966 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4356,(R Z7532 u30 30),(R u8 Z359 8)⟩,⟨Z1292,(R Z5487 u127 127),Z1292,Z1292⟩,⟨(R Z2098 u72 72),Z6476,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2876,(R (R Z7067 u16 16) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z700 78),Z4632,(R Z7657 u30 30),(R u78 Z700 78)⟩,⟨Z1547,(R Z5716 u127 127),Z1547,Z1547⟩,⟨(R u109 Z2322 109),(R Z6773 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3232 u64 64),Z7227,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z982,Z5262,(R Z7760 u92 92),Z982⟩,⟨Z1772,Z5803,Z1772,Z1772⟩,⟨(R u49 Z2530 49),(R (R Z6885 u16 16) u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3596,(R (R Z7322 u16 16) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,Z7436,(R u65 Z116 65)⟩,⟨(R u87 Z1175 87),Z5391,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2018,(R (R Z6256 u16 16) u92 92),Z2018,Z2018⟩,⟨(R Z2781 u126 126),(R (R Z6983 u30 30) u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4496,(R Z7577 u64 64),(R u65 Z440 65)⟩,⟨(R u26 Z1323 26),Z5653,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2201,(R Z6554 u92 92),Z2201,Z2201⟩,⟨Z2893,(R Z7117 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z749 u16 16),(R Z4692 u127 127),Z7679,(R Z749 u16 16)⟩,⟨Z1599,(R Z5737 u127 127),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6801,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3328,Z7244,Z3328,Z3328⟩⟩,⟨⟨Z1003,Z5280,(R Z7780 u30 30),Z1003⟩,⟨(R u107 Z1828 107),(R Z5827 u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R (R Z6908 u30 30) u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3671,(R Z7341 u16 16),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4224,(R Z7456 u30 30),(R u76 Z187 76)⟩,⟨(R u87 Z1191 87),Z5447,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2050,(R Z6316 u30 30),Z2050,Z2050⟩,⟨Z2816,(R (R Z7001 u30 30) u70 70),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z530 43),(R Z4546 u126 126),(R Z7602 u30 30),(R u43 Z530 43)⟩,⟨(R Z1409 u92 92),Z5674,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2224 43),(R Z6713 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3016 43),(R Z7171 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u78 Z819 78),Z5198,(R Z7700 u30 30),(R u78 Z819 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5759 u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6828 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3399,Z7268,Z3399,Z3399⟩⟩,⟨⟨Z1034,(R Z5302 u127 127),Z7805,Z1034⟩,⟨Z1870,(R Z5855 u126 126),Z1870,Z1870⟩,⟨(R Z2652 u60 60),(R (R Z6926 u16 16) u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3719,(R (R (R Z7361 u16 16) u64 64) u92 92),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3800,Z7399,(R u65 Z30 65)⟩,⟨Z1093,Z5354,Z1093,Z1093⟩,⟨(R u109 Z1936 109),(R Z6036 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2688 49),(R Z6946 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z326 u23 23),(R Z4312 u127 127),(R Z7503 u30 30),(R Z326 u23 23)⟩,⟨(R u87 Z1228 87),(R Z5472 u127 127),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2076,(R Z6416 u30 30),Z2076,Z2076⟩,⟨(R Z2864 u64 64),Z7038,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z618,(R Z4587 u127 127),(R Z7644 u92 92),Z618⟩,⟨Z1498,(R Z5700 u126 126),Z1498,Z1498⟩,⟨(R u45 Z2309 45),(R Z6747 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3119 45),Z7200,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z936,Z5248,(R (R Z7739 u30 30) u92 92),Z936⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5784 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6854 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3521,(R Z7302 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R Z7422 u64 64),(R u65 Z64 65)⟩,⟨Z1128,Z5375,Z1128,Z1128⟩,⟨Z1981,Z6176,Z1981,Z1981⟩,⟨Z2749,(R (R Z6970 u64 64) u70 70),Z2749,Z2749⟩⟩,⟨⟨(R u8 Z366 8),(R Z4368 u127 127),(R (R Z7538 u30 30) u64 64),(R u8 Z366 8)⟩,⟨(R Z1302 u90 90),(R Z5492 u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6494 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2880,Z7076,Z2880,Z2880⟩⟩,⟨⟨(R u78 Z713 78),(R Z4646 u127 127),Z7662,(R u78 Z713 78)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5723 u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2326 109),(R Z6783 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3237,Z7232,Z3237,Z3237⟩⟩,⟨⟨Z991,(R Z5267 u127 127),(R (R Z7765 u64 64) u92 92),Z991⟩,⟨Z1778,(R Z5809 u126 126),Z1778,Z1778⟩,⟨(R u113 Z2551 113),(R (R Z6891 u70 70) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3617,(R Z7328 u16 16),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R Z7443 u64 64),(R u65 Z126 65)⟩,⟨(R u87 Z1179 87),(R Z5402 u127 127),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2023,(R Z6276 u16 16),Z2023,Z2023⟩,⟨(R Z2785 u126 126),(R Z6988 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z459,(R Z4508 u126 126),Z7586,Z459⟩,⟨Z1361,Z5658,Z1361,Z1361⟩,⟨(R Z2205 u108 108),(R (R Z6568 u64 64) u92 92),(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u113 Z2928 113),(R Z7133 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z772,(R Z4704 u126 126),(R Z7684 u64 64),Z772⟩,⟨Z1604,(R Z5742 u127 127),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6807,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3357,(R Z7249 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z1007,Z5286,(R Z7784 u30 30),Z1007⟩,⟨Z1840,(R Z5834 u127 127),Z1840,Z1840⟩,⟨(R u113 Z2605 113),(R Z6913 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3679,(R Z7345 u16 16),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4236,(R (R Z7460 u30 30) u64 64),(R u1 Z200 1)⟩,⟨(R u87 Z1196 87),(R Z5452 u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2054,Z6332,Z2054,Z2054⟩,⟨(R u87 Z2823 87),(R (R Z7005 u30 30) u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4554,Z7614,(R u107 (R u76 Z547 76) 107)⟩,⟨(R u26 Z1414 26),(R Z5679 u127 127),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2234 107),(R Z6719 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7177 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5202,(R Z7711 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1655,Z5763,Z1655,Z1655⟩,⟨(R Z2484 u108 108),Z6834,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3463,Z7281,Z3463,Z3463⟩⟩,⟨⟨(R Z1039 u92 92),(R Z5308 u126 126),(R Z7822 u64 64),(R Z1039 u92 92)⟩,⟨Z1879,(R (R Z5862 u126 126) u127 127),Z1879,Z1879⟩,⟨Z2660,(R (R Z6930 u16 16) u70 70),Z2660,Z2660⟩,⟨Z3739,(R (R Z7366 u16 16) u30 30),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37969 ok37969)
